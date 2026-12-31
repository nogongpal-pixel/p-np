import PNP.PureTraceFreeze

/-!
# Passing from the full addresses to a short exact trace

A representation of the small coordinate box extends to the full
address space at linear gate cost. Only the box up to its last address
is used. Nothing about nonfunctional marks outside this box is assumed.
-/

namespace PNP.Pure.Tape.TraceBound

open PNP.Pure.Tape.Universal

variable {Q Γ : Type} {M : Machine Q Γ} {n r u R s : Nat} {x : Word n}

def Space (R n r u : Nat) :=
  r ≤ n ∧ 5 ≤ top (r+1) ∧ R ≤ top (r+1) ∧ n+n ≤ top (r+1) ∧ u < top (r+1)

def Compact (M : Machine Q Γ) (x : Word n) (p : Program (Pin r)) :=
  ∀ tag t i a b w, tag < 6 → t ≤ top (r+1) → i ≤ top (r+1) →
    a ≤ top (r+1) → b ≤ top (r+1) → w ≤ top (r+1) →
      decode p tag t i a b w = exactTable M x tag t i a b w

theorem extend_compact (legal : Legal M R) (space : Space R n r u)
    (stop : M.halted (M.after (fullInput x) u).state = true)
    {p : Program (Pin r)} (small : Compact M x p) :
    ∃ q : Program (Pin n), q.size ≤ p.size + overhead n r ∧
      Written (ports x R (decode q)) (2^n) (exactTable M x) := by
  obtain ⟨q,cost,eval⟩ := shrink_run space.1 p
  refine ⟨q,cost,?_⟩
  intro tag t i a b w htag ht hi ha hb hw
  have enough := Nat.le_trans (Nat.le_of_lt_succ htag) space.2.1
  have matchBits := shrink_address space.1 enough ht hi ha hb hw
  refine (eval (address n tag t i a b w)).trans ((program_respects p matchBits).trans ?_)
  exact (small tag _ _ _ _ _ htag (clip_le _ _) (clip_le _ _) (clip_le _ _) (clip_le _ _)
    (clip_le _ _)).trans
    (record_clip legal space.2.2.1 stop space.2.2.2.2 space.2.2.2.1 tag t i a b w)

theorem compact_lower (legal : Legal M R) (len : n+n ≤ 2^n)
    (start : Starts (code M R) x) (hard : Lower M R x s)
    (space : Space R n r u) (stop : M.halted (M.after (fullInput x) u).state = true)
    {p : Program (Pin r)} (small : Compact M x p) :
    s < p.size + overhead n r := by
  obtain ⟨q,cost,eval⟩ := extend_compact legal space stop small
  have large := exact_hard M (fits_prefix legal len start) start hard.1 hard.2.2 q eval
  exact Nat.lt_of_lt_of_le large cost

theorem overhead_linear (le : r ≤ n) : overhead n r ≤ 12*(n+1) := by
  unfold overhead
  rw [Nat.mul_comm 12,show 12 = 6+6 from rfl,Nat.mul_add (n+1) 6 6,Nat.mul_comm 6]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ le)) (Nat.le_refl _)

theorem numeric_lower (legal : Legal M R) (len : n+n ≤ 2^n)
    (start : Starts (code M R) x) (hard : Lower M R x s)
    (space : Space R n r u) (stop : M.halted (M.after (fullInput x) u).state = true)
    {p : Program (Pin r)} (small : Compact M x p) :
    s < p.size + 12*(n+1) :=
  Nat.lt_of_lt_of_le (compact_lower legal len start hard space stop small)
    (Nat.add_le_add_left (overhead_linear space.1) _)

end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.extend_compact
#print axioms PNP.Pure.Tape.TraceBound.compact_lower
#print axioms PNP.Pure.Tape.TraceBound.overhead_linear
#print axioms PNP.Pure.Tape.TraceBound.numeric_lower
