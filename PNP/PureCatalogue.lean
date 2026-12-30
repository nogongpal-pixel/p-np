import PNP.PureVerifier

/-!
# Finite coverage of the tests at any fixed cost

Keep both constants in the initial list. A paid gate adds one signal
available for later reuse, while a free constant need never be added
again. The proof uses the shared program semantics in both directions.
-/

namespace PNP.Pure.Catalogue

open Tape

variable {U V X W : Type}

theorem split_mem {x : U} {l r : List U} (mem : x ∈ l ++ r) :
    x ∈ l ∨ x ∈ r := by
  induction l with
  | nil => exact .inr mem
  | cons i l ih =>
    cases mem with
    | head => exact .inl (.head _)
    | tail _ prev => exact (ih prev).elim (fun h => .inl (.tail _ h)) Or.inr

def collect (g : U → List V) : List U → List V
  | [] => []
  | i :: l => g i ++ collect g l

theorem collect_mem (g : U → List V) {l : List U} {x : U} {y : V}
    (hx : x ∈ l) (hy : y ∈ g x) : y ∈ collect g l := by
  induction hx with
  | head => exact List.mem_append_left _ hy
  | tail _ _ ih => exact List.mem_append_right _ ih

theorem collect_back (g : U → List V) {l : List U} {y : V} (h : y ∈ collect g l) :
    ∃ x ∈ l, y ∈ g x := by
  induction l with
  | nil => exact nomatch h
  | cons i l ih =>
    exact (split_mem h).elim (fun here => ⟨i, .head _, here⟩) fun there =>
      (ih there).elim fun j pair => ⟨j, .tail _ pair.1, pair.2⟩

abbrev Signals (X : Type) := List (X → Bool)

def pair (u v : X → Bool) : Signals X :=
  [fun x => u x && v x, fun x => u x || v x]

def next (l : Signals X) : Signals X :=
  collect (fun u => collect (pair u) l) l

def gates : Nat → Signals X → Signals X
  | 0, l => l
  | k+1, l => l ++ collect (fun f => gates k (f :: l)) (next l)

theorem old {u : X → Bool} {l : Signals X} (k : Nat) (h : u ∈ l) : u ∈ gates k l :=
  match k with
  | 0 => h
  | _+1 => List.mem_append_left _ h

theorem enter {u v : X → Bool} {l : Signals X} (op : Bin) (hu : u ∈ l) (hv : v ∈ l) :
    (fun x => combine op (u x) (v x)) ∈ next l :=
  collect_mem _ hu <| collect_mem _ hv <|
    match op with
    | .both => .head _
    | .either => .tail _ (.head _)

variable {e : X → Input W} {l : Signals X} {u : X → Bool} {k : Nat}

def Ready (e : X → Input W) (l : Signals X) :=
  ∀ f ∈ l, Real e f 0

theorem build_one (h : Ready e l) (mem : u ∈ next l) : Real e u 1 := by
  obtain ⟨a, ha, ma⟩ := collect_back _ mem
  obtain ⟨b, hb, mb⟩ := collect_back _ ma
  cases mb with
  | head => exact Real.gate .both (h a ha) (h b hb)
  | tail _ t =>
    cases t with
    | head => exact Real.gate .either (h a ha) (h b hb)
    | tail _ bad => exact nomatch bad

theorem build (h : Ready e l) (mem : u ∈ gates k l) : Real e u k := by
  induction k generalizing W l with
  | zero => exact h u mem
  | succ k ih =>
    rcases split_mem mem with here | there
    · exact (h u here).weaken (Nat.zero_le _)
    · obtain ⟨g, hg, avail⟩ := collect_back _ there
      have more : Ready (supply e g) (g :: l) := by
        intro f hf
        cases hf with
        | head => exact Real.pin _ none
        | tail _ p => exact (h f p).lift _
      exact (build_one h hg).bind (ih more avail)

def Has (l : Signals X) (g : X → Bool) := ∃ f ∈ l, ∀ x, f x = g x

def Includes (l : Signals X) (e : X → Input W) :=
  (∀ b, Has l (fun _ => b)) ∧ ∀ i, Has l (fun x => e x i)

theorem enqueue {g : X → Bool} (h : Has l u) : Has (g :: l) u :=
  h.elim fun f p => ⟨f, .tail _ p.1, p.2⟩

theorem includes_const (h : Includes l e) (b : Bool) :
    Includes l (supply e (fun _ => b)) :=
  ⟨h.1, fun | none => h.1 b | some i => h.2 i⟩

theorem includes_gate (h : Includes l e) {v : X → Bool} (eq : ∀ x, v x = u x) :
    Includes (v :: l) (supply e u) :=
  ⟨fun b => enqueue (h.1 b),
   fun | none => ⟨v, .head _, eq⟩ | some i => enqueue (h.2 i)⟩

theorem covers (p : Program W) (mono : p.negs = 0) (cost : p.size ≤ k)
    (h : Includes l e) : Has (gates k l) (fun x => output p (e x)) := by
  induction p generalizing k l with
  | output i =>
    exact (h.2 i).elim fun g hg => ⟨g, old _ hg.1, hg.2⟩
  | const b _ ih => exact ih mono cost (includes_const h b)
  | inv _ _ _ => exact Nat.noConfusion mono
  | gate op i j p ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ cost)
    | succ k =>
      obtain ⟨a, ha, ea⟩ := h.2 i
      obtain ⟨b, hb, eb⟩ := h.2 j
      have eq : ∀ x, combine op (a x) (b x) = combine op (e x i) (e x j) :=
        fun x => congr (congrArg (combine op) (ea x)) (eb x)
      obtain ⟨g, hg, good⟩ := ih mono (Nat.le_of_succ_le_succ cost) (includes_gate h eq)
      exact ⟨g, List.mem_append_right _ (collect_mem _ (enter op ha hb) hg), good⟩

def initial (n : Nat) : Signals (Word n) :=
  (fun _ => false) :: (fun _ => true) ::
    (positions n).map (fun i x => x i)

def tests (n k : Nat) := gates k (initial n)

theorem pins (n : Nat) : Includes (initial n) (fun x => x) :=
  ⟨fun
    | false => ⟨_, .head _, fun _ => rfl⟩
    | true => ⟨_, .tail _ (.head _), fun _ => rfl⟩,
   fun i => ⟨_, .tail _ (.tail _ (mapped_mem
     (fun (j : Fin n) (x : Word n) => x j) (positions_all n i))), fun _ => rfl⟩⟩

theorem accessible (n : Nat) : Ready (fun x => x) (initial n) := by
  intro f mem
  cases mem with
  | head => exact Real.lit _ _
  | tail _ mem =>
    cases mem with
    | head => exact Real.lit _ _
    | tail _ p =>
      obtain ⟨i, _, eq⟩ := map_back _ _ p
      exact eq ▸ Real.pin _ i

theorem sound {n : Nat} {g : Word n → Bool} (h : g ∈ tests n k) : Fits k g :=
  (build (accessible n) h).fits

theorem complete {n : Nat} {g : Word n → Bool} (h : Fits k g) : Has (tests n k) g :=
  ((Test.exact_model g k).mp h).elim fun p hp =>
    (covers p hp.2.1 hp.1 (pins n)).elim fun u hu =>
      ⟨u, hu.1, fun x => (hu.2 x).trans (hp.2.2 x)⟩

end PNP.Pure.Catalogue

#print axioms PNP.Pure.Catalogue.build
#print axioms PNP.Pure.Catalogue.covers
#print axioms PNP.Pure.Catalogue.sound
#print axioms PNP.Pure.Catalogue.complete
