import PNP.PureSharpLinks
import PNP.PureSharpSensitivity

/-!
# Several outputs sharing an ordinary circuit

A saved wire costs the size of an ordinary program on the available
wires. It stays available at no further charge. In particular each
gate of a directed acyclic circuit can be saved individually. At the
end every requested output must be a wire or a free constant.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

inductive Bundle {X I : Type} (want : I → Prop) (f : I → X → Bool) :
    {V : Type} → (X → Input V) → Nat → Prop where
  | ready {V : Type} {e : X → Input V} {c : Nat}
      (all : ∀ i, want i → Run e (f i) 0) : Bundle want f e c
  | save {V : Type} {e : X → Input V} {v : X → Bool} {a b c : Nat}
      (wire : Run e v a) (next : Bundle want f (supply e v) b)
      (cost : b+a ≤ c) : Bundle want f e c

variable {X I W V : Type} {a b c : Nat}

theorem Bundle.list {want : I → Prop} {f : I → X → Bool} {e : X → Input V}
    {J : Type} (l : List J) (g : J → X → Bool)
    (each : ∀ i ∈ l, Run e (g i) a)
    (use : ∀ {U : Type} (e' : X → Input U), Keeps e e' →
      (∀ i ∈ l, Run e' (g i) 0) → Bundle want f e' b) :
    Bundle want f e (b + a*l.length) := by
  induction l generalizing V with
  | nil => exact use e (fun r => r) (fun _ h => nomatch h)
  | cons i l ih =>
    have tail : Bundle want f (supply e (g i)) (b+a*l.length) :=
      ih (fun j hj => (each j (.tail i hj)).lift _)
        (fun e' keep provided =>
          use e' (fun r => keep (r.lift _)) (fun j hj =>
            match hj with
            | .head _ => keep (Run.pin _ none)
            | .tail _ mem => provided j mem))
    exact .save (each i (.head _)) tail (Nat.le_of_eq (Nat.add_assoc b _ a))

def Affects (u : Input W → Bool) (i : W) :=
  ∃ x y, Only i x y ∧ u x ≠ u y

def Colored (e : Input W → Input V) (rep : V → W) (h : W → Bool) :=
  ∀ i j, Affects (fun x => e x i) j → h j = h (rep i)

def Monochrome (want : I → Prop) (f : I → Input W → Bool) (h : W → Bool) :=
  ∀ i, want i → ∀ j k, Affects (f i) j → Affects (f i) k → h j = h k

variable {e : Input W → Input V} {v : Input W → Bool} {rep : V → W}
  {h : W → Bool} {want : I → Prop} {f : I → Input W → Bool}

theorem wire_color {p : Program V} {l : List V} {r j : W}
    (one : Colored e rep h) (keep : Hostile.Determines p l)
    (all : ∀ i ∈ l, h (rep i) = h r) (read : ∀ x, output p (e x) = v x)
    (hit : Affects v j) : h j = h r := by
  obtain ⟨x,y,diff,bit⟩ := hit
  if eq : h j = h r then exact eq else
    have same : ∀ i ∈ l, e x i = e y i := by
      intro i mem
      if yes : e x i = e y i then exact yes else
        exact (eq ((one i j ⟨x,y,diff,yes⟩).trans (all _ mem))).elim
    exact (bit ((read x).symm.trans ((keep _ _ same).trans (read y)))).elim

theorem wire_links (root : W) (rep : V → W) (wire : Run e v a) :
    ∃ (r : W) (edges : List (W × W)), edges.length ≤ a ∧
      ∀ h, Linked edges h → Colored e rep h → ∀ j, Affects v j → h j = h r := by
  obtain ⟨p,cost,read⟩ := wire
  obtain ⟨l,bound,keep⟩ := Hostile.pin_bound p
  cases l with
  | nil =>
    exact ⟨root,[],Nat.zero_le _,fun _ _ old _ hit =>
      wire_color old keep (fun _ m => nomatch m) read hit⟩
  | cons i l =>
    let join := fun k => (rep k,rep i)
    have small := Nat.le_trans (Nat.le_of_succ_le_succ bound) cost
    refine ⟨rep i,l.map join,Nat.le_trans (Nat.le_of_eq (mapped_length _ _)) small,?_⟩
    intro h linked old j hit
    refine wire_color old keep ?_ read hit
    intro u mem
    cases mem with
    | head => rfl
    | tail _ yes => exact linked _ (mapped_mem join yes)

theorem ready_color (root : W) (rep : V → W) (all : ∀ i, want i → Run e (f i) 0)
    (old : Colored e rep h) : Monochrome want f h := by
  intro i need j k hitJ hitK
  obtain ⟨r,l,zero,read⟩ := wire_links root rep (all i need)
  cases l with
  | cons head tail => exact (Nat.not_succ_le_zero _ zero).elim
  | nil =>
    have same := read h (fun _ m => nomatch m) old
    exact (same _ hitJ).trans (same _ hitK).symm

theorem bundle_links (root : W) (rep : V → W) (build : Bundle want f e c) :
    ∃ edges : List (W × W), edges.length ≤ c ∧
      ∀ h, Linked edges h → Colored e rep h → Monochrome want f h := by
  induction build with
  | ready all => exact ⟨[],Nat.zero_le _,fun _ _ => ready_color root rep all⟩
  | @save V e v a b c wire tail cost ih =>
    obtain ⟨r,extra,small,color⟩ := wire_links root rep wire
    let next : Option V → W := fun | none => r | some i => rep i
    obtain ⟨l,bound,connected⟩ := ih next
    refine ⟨l ++ extra,?_,?_⟩
    · rw [append_size]
      exact Nat.le_trans (Nat.add_le_add bound small) cost
    · intro h links old
      apply connected h (fun _ m => links _ (List.mem_append_left _ m))
      intro i j hit
      cases i with
      | none => exact color h (fun _ m => links _ (List.mem_append_right _ m)) old j hit
      | some i => exact old i j hit

theorem input_links [DecidableEq W] (root : W) (build : Bundle want f (fun x => x) c) :
    ∃ edges : List (W × W), edges.length ≤ c ∧ ∀ h, Linked edges h → Monochrome want f h := by
  obtain ⟨l,bound,all⟩ := bundle_links root id build
  refine ⟨l,bound,?_⟩
  intro h linked
  apply all h linked
  intro i j hit
  if eq : i = j then exact congrArg h eq.symm else
    obtain ⟨x,y,same,diff⟩ := hit
    exact (diff (same _ eq)).elim

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Bundle.list
#print axioms PNP.Pure.Tape.TraceBound.Sharp.wire_color
#print axioms PNP.Pure.Tape.TraceBound.Sharp.wire_links
#print axioms PNP.Pure.Tape.TraceBound.Sharp.ready_color
#print axioms PNP.Pure.Tape.TraceBound.Sharp.bundle_links
#print axioms PNP.Pure.Tape.TraceBound.Sharp.input_links
