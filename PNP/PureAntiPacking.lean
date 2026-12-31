import PNP.PureAntiDiagonal
import PNP.PureTracePair
import PNP.PureArityInputs

/-!
# Incompatible snapshots of one run need different modes

At a fixed state and head, two configurations covered in one mode may be
mixed cell by cell. One accepting continuation after one replacement
suffices to separate them. The two snapshots can come from different
times in the very same deterministic run.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

open Universal Universal.TableauProof

variable {Q Γ A : Type} {L R n t : Nat} {x : Word n} {z : Data}

def belowList : Nat → List Nat
  | 0 => []
  | m+1 => m :: belowList m

theorem below_length (m : Nat) : (belowList m).length = m := by
  induction m with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem below_has {i m : Nat} (h : i < m) : i ∈ belowList m := by
  induction m with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lo | eq
    · exact .tail _ (ih lo)
    · subst i
      exact .head _

theorem disjoint_choices {D : A → Nat → Prop} {l : List A} (unique : l.Nodup)
    (pick : ∀ a, a ∈ l → ∃ i, i ≤ L ∧ D a i)
    (same : ∀ a, a ∈ l → ∀ b, b ∈ l → ∀ i, i ≤ L → D a i → D b i → a = b) :
    ∃ r : List Nat, r.Nodup ∧ r.length = l.length ∧
      ∀ i, i ∈ r → i ≤ L ∧ ∃ a, a ∈ l ∧ D a i := by
  induction l with
  | nil => exact ⟨[],.nil,rfl,fun _ h => nomatch h⟩
  | cons a l ih =>
    cases unique with
    | cons fresh dist =>
      obtain ⟨r,nd,len,inRange⟩ := ih dist
        (fun b hb => pick b (.tail a hb))
        (fun b hb c hc => same b (.tail a hb) c (.tail a hc))
      obtain ⟨i,le,ok⟩ := pick a (.head _)
      refine ⟨i::r,.cons ?_ nd,congrArg Nat.succ len,?_⟩
      · intro j hj eq
        subst j
        obtain ⟨_,b,hb,seen⟩ := inRange _ hj
        exact fresh b hb (same a (.head _) b (.tail a hb) _ le ok seen)
      · intro j hj
        cases hj with
        | head => exact ⟨le,a,.head _,ok⟩
        | tail _ mem =>
          obtain ⟨bound,b,hb,seen⟩ := inRange _ mem
          exact ⟨bound,b,.tail a hb,seen⟩

variable (M : Machine Q Γ)

theorem future_covered (sz : TableauProof.Fits M L R n)
    (p : ProgramAt z R (Index.describe M)) (ok : Closed z L R n)
    {c : Config Q Γ} (ht : t ≤ L) (here : Covered M z L t c) (u : Nat) :
    ∃ k, k ≤ L ∧ Covered M z L k (future M c u) := by
  induction u with
  | zero => exact ⟨t,ht,here⟩
  | succ _ ih =>
    obtain ⟨k,hk,cov⟩ := ih
    exact successor_covered M sz p ok _ hk cov

theorem covered_rejects (sz : TableauProof.Fits M L R n)
    (p : ProgramAt z R (Index.describe M)) (ok : Closed z L R n)
    {c : Config Q Γ} (ht : t ≤ L) (here : Covered M z L t c) (u : Nat)
    (halt : M.halted (future M c u).state = true) : M.accept (future M c u).state ≠ true := by
  obtain ⟨k,hk,cov⟩ := future_covered M sz p ok ht here u
  let d := future M c u
  have safe := (actual_link M sz p ok d hk cov).1
  rw [M.absorbing d.state halt (d.cells d.head)] at safe
  exact fun yes => safe rfl rfl rfl ((answer M p (state_le M sz.2.2.2.1 d.state)).mpr yes)

theorem mix {c d : Config Q Γ} (u : Covered M z L t c) (v : Covered M z L t d)
    (st : c.state = d.state) (hd : c.head = d.head) (i : Nat) :
    Covered M z L t (replaceCell c i (d.cells i)) := by
  refine ⟨u.1,?_⟩
  intro j
  unfold replaceCell
  dsimp only
  if eq : j = i then
    subst j
    rw [ite_eq_left rfl,st,hd]
    exact v.2 i
  else
    rw [ite_eq_right eq]
    exact u.2 j

def Clash (c d : Config Q Γ) :=
  c.state = d.state ∧ c.head = d.head ∧
  ∃ i u, let f := future M (replaceCell c i (d.cells i)) u
         M.halted f.state = true ∧ M.accept f.state = true

theorem incompatible (sz : TableauProof.Fits M L R n)
    (p : ProgramAt z R (Index.describe M)) (ok : Closed z L R n)
    {c d : Config Q Γ} (ht : t ≤ L)
    (u : Covered M z L t c) (v : Covered M z L t d) (bad : Clash M c d) : False := by
  obtain ⟨st,hd,i,time,halt,yes⟩ := bad
  exact covered_rejects M sz p ok ht (mix M u v st hd i) time halt yes

theorem packing (sz : TableauProof.Fits M L R n) (small : Brief M x R L)
    {l : List A} (unique : l.Nodup) (snapshot : A → Config Q Γ → Prop)
    (seen : ∀ a, a ∈ l → ∃ time, snapshot a (M.after x time))
    (sep : ∀ a b c d, snapshot a c → snapshot b d → a = b ∨ Clash M c d) :
    l.length ≤ L+1 := by
  obtain ⟨sheet,valid⟩ := small
  let z : Data := ⟨content (Index.describe M),Lift.stream x,sheet⟩
  have p : ProgramAt z R (Index.describe M) := fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have src : SourceAt z x := fun _ _ => rfl
  have ok := valid z p src (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
  let D (a : A) (t : Nat) := ∃ c, snapshot a c ∧ Covered M z L t c
  have pick : ∀ a, a ∈ l → ∃ i, i ≤ L ∧ D a i := by
    intro a ha
    obtain ⟨time,now⟩ := seen a ha
    obtain ⟨i,hi,cov⟩ := all_covered M sz p src ok time
    exact ⟨i,hi,_,now,cov⟩
  have same : ∀ a, a ∈ l → ∀ b, b ∈ l → ∀ i, i ≤ L → D a i → D b i → a = b := by
    rintro a _ b _ i hi ⟨c,first,u⟩ ⟨d,second,v⟩
    exact (sep a b c d first second).elim id (fun bad =>
      (incompatible M sz p ok hi u v bad).elim)
  obtain ⟨r,nd,len,inRange⟩ := disjoint_choices unique pick same
  have bound := Arity.distinct_bound nd (belowList (L+1))
    (fun i hi => below_has (Nat.lt_succ_of_le (inRange i hi).1))
  rw [below_length,len] at bound
  exact bound

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.below_length
#print axioms PNP.Pure.Tape.TraceBound.Anti.below_has
#print axioms PNP.Pure.Tape.TraceBound.Anti.disjoint_choices
#print axioms PNP.Pure.Tape.TraceBound.Anti.future_covered
#print axioms PNP.Pure.Tape.TraceBound.Anti.covered_rejects
#print axioms PNP.Pure.Tape.TraceBound.Anti.mix
#print axioms PNP.Pure.Tape.TraceBound.Anti.incompatible
#print axioms PNP.Pure.Tape.TraceBound.Anti.packing
