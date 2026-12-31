import PNP.PureSlicePositive
import PNP.PureSliceRefine

/-!
# A single pair against every member of a finite list

A prefix reader adds one observation to the list. On shorter words
it has already halted with the target label, and on longer words its
state still records the prefix. Thus the opposing words of a common
collision can both be long and agree on an arbitrarily long prefix.
-/

namespace PNP.Pure.Tape.Slice

open PNP.Pure.Tape.Window

variable {Q Γ : Type} {M : Machine Q Γ} {F : Family} {r : Frame} {q : Nat → Nat}
  {n m k i : Nat} {x : Word n} {y : Word m} {g : Lookup.Labels}

/-- Both inputs contain positions zero through k, with the same bits. -/
def Prefix (k : Nat) (x : Word n) (y : Word m) :=
  k < n ∧ k < m ∧ ∀ i, i ≤ k → Lift.stream x i = Lift.stream y i

def reader (g : Lookup.Labels) (k : Nat) : Uniform.Trial :=
  ⟨_,_,Lookup.machine g k,_,Poly.constant k⟩

theorem reader_short (same : Lookup.Respects g) (x : Word n) (lt : n < k) :
    Seen (reader g k) x = Sum.inr (g n x) :=
  have stable := (Lookup.machine g k).stable x (Lookup.exact_time g k x).2 lt
  have finish := Lookup.final_state g k x
  have label := (Lookup.result g k x).symm.trans (Lookup.agrees same (Nat.le_of_lt lt) x)
  stable.trans (finish.trans (congrArg Sum.inr label))

theorem reader_long (g : Lookup.Labels) (x : Word n) (le : k ≤ n) :
    Seen (reader g k) x = Sum.inl (some (Lookup.pack (Nat.le_refl k) (Lookup.copy x k))) :=
  have ok : Lookup.snapshot k (Lookup.copy x k) = some (Lookup.pack (Nat.le_refl k)
      (Lookup.copy x k)) := dite_eq_left (Nat.le_refl k)
  (Lookup.run g k x le).1.trans (congrArg Sum.inl ok)

def peek (i : Nat) : Lookup.State k → Bool
  | .inl v => Lookup.finish (fun _ z => Lookup.digit z i) v
  | .inr b => b

theorem reader_digit (g : Lookup.Labels) (x : Word n) (le : k ≤ n) (lt : i < k) :
    peek (k := k) i (Seen (reader g k) x) = Lift.stream x i := by
  rw [reader_long g x le]
  have digit : Lookup.digit (Lookup.decode (Lookup.copy x k)) i =
      Lookup.decode (Lookup.copy x k) ⟨i,lt⟩ := dite_eq_left lt
  exact digit.trans (Lookup.prefix_bit x k ⟨i,lt⟩)

theorem reader_forces (same : Lookup.Respects g) (yes : g n x = true) (no : g m y ≠ true)
    (eq : Coincide (reader g (k+1)) x y) : Prefix k x y := by
  unfold Coincide at eq
  rcases Nat.lt_or_ge n (k+1) with sx | lx
  · rw [reader_short same x sx] at eq
    rcases Nat.lt_or_ge m (k+1) with sy | ly
    · rw [reader_short same y sy] at eq
      exact (no ((Sum.inr.inj eq).symm.trans yes)).elim
    · rw [reader_long g y ly] at eq
      exact nomatch eq
  rcases Nat.lt_or_ge m (k+1) with sy | ly
  · rw [reader_long g x lx,reader_short same y sy] at eq
    exact nomatch eq
  refine ⟨lx,ly,fun j hj => ?_⟩
  have lt := Nat.succ_le_succ hj
  exact (reader_digit g x lx lt).symm.trans
    ((congrArg (peek (k := k+1) j) eq).trans (reader_digit g y ly lt))

def PairFor (F : Family) (trials : List Uniform.Trial) (k : Nat) :=
  ∃ (n m : Nat) (x : Word n) (y : Word m), F n x ∧ ¬ F m y ∧ Prefix k x y ∧
    ∀ t ∈ trials, Coincide t x y

def Common (F : Family) :=
  ∀ (trials : List Uniform.Trial) (k : Nat), PairFor F trials k

theorem Shows.refined (h : Shows M r q F) (trials : List Uniform.Trial) (k : Nat) :
    ∃ u, Settled u ∧ ∀ n m (x : Word n) (y : Word m),
      F n x → ¬ F m y → Coincide u x y → Prefix k x y ∧ ∀ t ∈ trials, Coincide t x y := by
  let g := verifyBit M r q
  have same : Lookup.Respects g := fun _ _ _ eq => verify_same M r q eq
  let guard := reader g (k+1)
  obtain ⟨u,halt,project⟩ := refine_list (guard :: trials)
  refine ⟨u,halt,?_⟩
  intro n m x y yes no eq
  have all := project n m x y eq
  have diff : g m y ≠ true := fun hit => no ((h m y).mpr hit)
  exact ⟨reader_forces same ((h n x).mp yes) diff (all guard (.head _)),
    fun t ht => all t (.tail _ ht)⟩

theorem Shows.refined_pair (h : Shows M r q F) (trials : List Uniform.Trial) (k : Nat) :
    ∃ u, Settled u ∧ (Uniform.Ambiguous F u.machine u.time → PairFor F trials k) := by
  obtain ⟨u,halt,proj⟩ := h.refined trials k
  refine ⟨u,halt,?_⟩
  rintro ⟨n,m,x,y,yes,no,eq⟩
  exact ⟨n,m,x,y,yes,no,proj n m x y yes no eq⟩

theorem Shows.common_of_terminal (h : Shows M r q F) (pairs : TerminalPairs F) :
    Common F :=
  fun trials k => (h.refined_pair trials k).elim fun u ok =>
    ok.2 (pairs u.machine u.time u.bound ok.1)

theorem Shows.not_in_p_iff_common (h : Shows M r q F) :
    ¬ InP F ↔ ∀ trials k, ¬ ¬ PairFor F trials k := by
  have labels : ∀ n, Labelled (F n) := fun n => ⟨verifyBit M r q n,h n⟩
  constructor
  · intro hard trials k no
    obtain ⟨u,halt,project⟩ := h.refined_pair trials k
    exact (Uniform.collisions_iff labels).mpr hard u.machine u.time u.bound halt
      fun pair => no (project pair)
  · intro all
    apply (Uniform.collisions_iff labels).mp
    intro S Δ N p poly _ no
    let t : Uniform.Trial := ⟨S,Δ,N,p,poly⟩
    apply all [t] 0
    rintro ⟨n,m,x,y,yes,neg,_,eq⟩
    exact no ⟨n,m,x,y,yes,neg,eq t (.head _)⟩

theorem Common.terminal (common : Common F) : TerminalPairs F := by
  intro S Δ N p poly _
  let t : Uniform.Trial := ⟨S,Δ,N,p,poly⟩
  obtain ⟨n,m,x,y,yes,no,_,all⟩ := common [t] 0
  exact ⟨n,m,x,y,yes,no,all t (.head _)⟩

theorem Shows.hits_iff_common (h : Shows M r q F) : Hits M r q ↔ Common F :=
  h.hits_iff_terminal.trans ⟨h.common_of_terminal,Common.terminal⟩

end PNP.Pure.Tape.Slice

#print axioms PNP.Pure.Tape.Slice.reader_short
#print axioms PNP.Pure.Tape.Slice.reader_long
#print axioms PNP.Pure.Tape.Slice.reader_digit
#print axioms PNP.Pure.Tape.Slice.reader_forces
#print axioms PNP.Pure.Tape.Slice.Shows.refined
#print axioms PNP.Pure.Tape.Slice.Shows.refined_pair
#print axioms PNP.Pure.Tape.Slice.Shows.common_of_terminal
#print axioms PNP.Pure.Tape.Slice.Shows.not_in_p_iff_common
#print axioms PNP.Pure.Tape.Slice.Common.terminal
#print axioms PNP.Pure.Tape.Slice.Shows.hits_iff_common
