import PNP.PureEBit

/-!
# A missing positive mark at a supplied address

The program header itself, extended with zeros, supplies the input.
There is no final-state acceptance test. The four address fields select
a tag, a time, a position or state, and a tape symbol. Head and state
marks do not depend on the symbol field.
-/

namespace PNP.Pure.Tape.TraceBound.Absent

open PNP.Pure.Tape.Universal

variable {N m L R S n : Nat} {z : Word N} {y : Word m}

def data' (z : Word N) (L R : Nat) : Data :=
  { data z L R with input := fun i => if i < headSize R then Lift.stream z i else false }

def Good (z : Word N) (L R n : Nat) : Prop :=
  (∀ i, i < n → (data' z L R).guess i = false) ∧
    Initial (data' z L R) L R n ∧
    All L (fun t => t < L → Act (data' z L R) L R t ∧ Keep (data' z L R) L R t)

def Marked (z : Data) (tag t i a : Nat) : Prop :=
  (tag = 1 ∧ z.state t i) ∨ (tag = 2 ∧ z.head t i) ∨ (tag = 3 ∧ z.cell t i a)

def Missing (z : Word N) (L R S n : Nat) : Prop :=
  ∃ tag, tag ≤ L ∧ ∃ t, t ≤ L ∧ ∃ i, i ≤ L ∧ ∃ a, a ≤ L ∧
    Address.At z S R L n 0 tag ∧ Address.At z S R L n 1 t ∧
    Address.At z S R L n 2 i ∧ Address.At z S R L n 3 a ∧
    ¬Marked (data' z L R) tag t i a

theorem missing_iff
    (read : ∀ i, i < 6*(n+1) → Lift.stream z (headSize R + (3*i+1)) = Lift.stream y i)
    (good : Binary.Good z S L) (hn : n ≤ L) (room : 2^(n+1) ≤ L) :
    Missing z L R S n ↔ ¬Marked (data' z L R)
      (digitWord y n 0) (digitWord y n 1) (digitWord y n 2) (digitWord y n 3) := by
  have fits : ∀ k, digitWord y n k ≤ L :=
    fun k => Nat.le_trans (Nat.le_of_lt (Address.digit_bound y n k)) room
  have matchAt : ∀ k, k < 6 → Address.At z S R L n k (digitWord y n k) :=
    fun k hk => (Address.at_iff good (fits k) hn read hk).mpr rfl
  constructor
  · rintro ⟨tag,htag,t,ht,i,hi,a,ha,b₀,b₁,b₂,b₃,miss⟩
    rw [(Address.at_iff good htag hn read (by decide : 0 < 6)).mp b₀,
      (Address.at_iff good ht hn read (by decide : 1 < 6)).mp b₁,
      (Address.at_iff good hi hn read (by decide : 2 < 6)).mp b₂,
      (Address.at_iff good ha hn read (by decide : 3 < 6)).mp b₃]
    exact miss
  · intro miss
    exact ⟨_,fits 0,_,fits 1,_,fits 2,_,fits 3,matchAt 0 (by decide),
      matchAt 1 (by decide),matchAt 2 (by decide),matchAt 3 (by decide),miss⟩

end PNP.Pure.Tape.TraceBound.Absent

#print axioms PNP.Pure.Tape.TraceBound.Absent.missing_iff
