import PNP.PureCrossResistant

/-!
# The same cuts obstruct fast verification on the positive diagonal

The certificate is on the right of every cut. A splice therefore uses
the entire certificate of the second diagonal word. The quantitative
bound is independent of the number of certificate bits.
-/

namespace PNP.Pure.Tape.Bounds

open Triangle Window

variable {Q Γ : Type} {M : Machine Q Γ} {F : Family} {C k n m t L j : Nat} {β : Bool}

theorem inside (k : Nat) : a k + J k ≤ N k :=
  have sum : a k + J k = (27+54)*(k+1) := by
    unfold a J
    rw [Nat.mul_comm (27+54),Nat.mul_add (k+1) 27 54,Nat.mul_comm (k+1) 27,Nat.mul_comm (k+1) 54]
  Nat.le_trans (Nat.le_of_eq sum) <|
    Nat.le_trans (Nat.mul_le_mul_right _ (show 27+54 ≤ 108 by decide))
      (Nat.le_of_eq (N_eq k).symm)

theorem prefix_same (x y : Word k) (u v : Word m) (hj : j < J k)
    (i : Fin (N k + m)) (hi : i.val < a k + j) :
    append (U β x y) u i = append (U β x x) v i := by
  have fit := Nat.lt_of_lt_of_le hi
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hj) (a k)) (inside k))
  let p : Fin (N k) := ⟨i.val,fit⟩
  exact (append_left _ _ p).trans ((Triangle.left β x y _ hj p hi).trans
    (append_left _ _ p).symm)

theorem suffix_same (x y : Word k) (u : Word m) (hj : j < J k)
    (i : Fin (N k + m)) (hi : a k + j ≤ i.val) :
    append (U β x y) u i = append (U β y y) u i := by
  rcases Nat.lt_or_ge i.val (N k) with small | big
  · let p : Fin (N k) := ⟨i.val,small⟩
    exact (append_left _ _ p).trans ((Triangle.right β x y _ hj p hi).trans
      (append_left _ _ p).symm)
  · obtain ⟨r,eq⟩ := difference big
    have low := Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) i.isLt)
    have atRight : i = ⟨N k+r,Nat.add_lt_add_left low (N k)⟩ := Fin.eq_of_val_eq eq
    rw [atRight,append_right _ _ r low,append_right _ _ r low]

def CorrectVerify (M : Machine Q Γ) (F : Family) (n m t : Nat) :=
  (∀ x : Word n, ∀ y : Word m, M.halted (M.after (append x y) t).state = true) ∧
  ∀ x : Word n, F n x ↔ ∃ y : Word m, M.result (append x y) t = true

def present (M : Machine Q Γ) (t : Nat) (cert : Word k → Word m) :=
  ∀ x : Word k, M.result (append (U true x x) (cert x)) t = true

def traceWith (M : Machine Q Γ) (t : Nat) (cert : Word k → Word m) (x : Word k) (j : Nat) :=
  Cross.trace M (append (U true x x) (cert x)) (a k+j) t

theorem certified_splice (ok : CorrectVerify M F (N k) m t)
    {cert : Word k → Word m} (yes : present M t cert) (hj : j < J k) {x y : Word k}
    (same : traceWith M t cert x j = traceWith M t cert y j) :
    F (N k) (U true x y) ↔ true = true := by
  have result := Cross.splice (cut_pos k j) (prefix_same (β := true) x y (cert y) (cert x) hj)
    (suffix_same x y (cert y) hj) (ok.1 _ _) (ok.1 _ _) (ok.1 _ _)
    same ((yes x).trans (yes y).symm)
  exact ⟨fun _ => rfl,fun _ => (ok.2 _).mpr ⟨cert y,result.trans (yes x)⟩⟩

theorem certified_injects (matrix : HasMatrix F) (ok : CorrectVerify M F (N k) m t)
    {cert : Word k → Word m} (yes : present M t cert) (j : Nat)
    (hj : j < J k) (x y : Word k) (same : traceWith M t cert x j = traceWith M t cert y j) :
    Same x y :=
  (matrix k true).2.2 x y (certified_splice ok yes hj same)
    (certified_splice ok yes hj same.symm)

theorem select_list {X Y : Type} (z : Y) (hit : X → Y → Bool) (l : List Y) :
    ∃ f : X → Y, ∀ x y, y ∈ l → hit x y = true → hit x (f x) = true := by
  induction l with
  | nil => exact ⟨fun _ => z,fun _ _ no => nomatch no⟩
  | cons w ws ih =>
    obtain ⟨f,ok⟩ := ih
    refine ⟨fun x => if hit x w then w else f x,?_⟩
    intro x y mem accept
    change hit x (if hit x w then w else f x) = true
    by_cases h : hit x w = true
    · rw [ite_eq_left h]
      exact h
    · rw [ite_eq_right h]
      cases mem with
      | head => exact (h accept).elim
      | tail _ m => exact ok x y m accept

theorem certified (matrix : HasMatrix F) (ok : CorrectVerify M F (N k) m t) :
    ∃ cert : Word k → Word m, present M t cert := by
  obtain ⟨f,spec⟩ := select_list (fun _ => false)
    (fun (x : Word k) (y : Word m) => M.result (append (U true x x) y) t) (words m)
  refine ⟨f,fun x => ?_⟩
  obtain ⟨y,yes⟩ := (ok.2 _).mp (((matrix k true).2.1 x).mpr rfl)
  obtain ⟨v,mem,same⟩ := representatives y
  exact spec x v mem ((output_same M (same_append (x := U true x x)
    (x' := U true x x) (fun _ => rfl) same) t).trans yes)

theorem verifier_bound (matrix : HasMatrix F) (ok : CorrectVerify M F (N k) m t)
    (size : M.states.length ≤ C) (two : 2 ≤ C) (room : J k * C^L ≤ 2^k) :
    J k * L ≤ t :=
  (certified matrix ok).elim fun cert yes =>
    (CrossCount.all_long_power M.states size M.allStates (traceWith M t cert)
      (certified_injects matrix ok yes) two room).elim fun _ tall => Cross.many tall

theorem verifier_quadratic {s : Nat} (pos : 0 < s) (small : s ≤ Balance.quarter k)
    (ready : J k ≤ 2^Balance.quarter k)
    (matrix : HasMatrix F) (ok : CorrectVerify M F (N k) m t) (size : M.states.length ≤ 2^s) :
    N k * N k ≤ 432*s*t :=
  (available pos small).elim fun _ fit =>
    have two : 2 ≤ 2^s := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (show 1 ≤ s from pos)
    to_quadratic (verifier_bound matrix ok size two (count_ready ready fit.1)) fit.2

theorem verification_window {r : Frame} {q : Nat → Nat} {b s : Nat}
    (len : Poly q) (fit : NFit r q b F) (le : N k ≤ b)
    (pos : 0 < s) (small : s ≤ Balance.quarter k) (ready : J k ≤ 2^Balance.quarter k)
    (matrix : HasMatrix F) (cap : r.cap ≤ 2^s) :
    N k * N k ≤ 432*s*r.time (N k + q (N k)) := by
  obtain ⟨Q,Γ,M,size,stop,spec⟩ := fit
  have large := Nat.add_le_add le (lengths_increase len le)
  have ok : CorrectVerify M F (N k) (q (N k)) (r.time (N k+q (N k))) :=
    ⟨fun x y => stop _ large (append x y),spec _ le⟩
  exact verifier_quadratic pos small ready matrix ok (Nat.le_trans size.1 cap)

theorem verifier_tail {r : Frame} {q : Nat → Nat} (len : Poly q)
    (matrix : HasMatrix F) (fast : Subquadratic (fun n => r.time (n+q n))) :
    ∃ m, ∀ b, m ≤ b → ¬ NFit r q b F := by
  let s := r.cap+1
  obtain ⟨a,ready⟩ := eventually_ready
  obtain ⟨i,upper⟩ := fast (432*s)
  let k := a+i+4*s
  have ge : a+i ≤ k := Nat.le_add_right _ _
  have low : i ≤ N k :=
    Nat.le_trans (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left i a) ge)) (length_lower k)
  have cap : r.cap ≤ 2^s := Nat.le_trans (Nat.le_succ r.cap) (Nat.le_of_lt (grow s))
  have small : s ≤ Balance.quarter k := Nat.le_of_not_lt fun gt =>
    Nat.not_le_of_lt (Balance.bracket k).2 <| Nat.le_trans (Nat.mul_le_mul_right _ gt)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm s 4)) (Nat.le_add_left _ _))
  exact ⟨N k,fun _ le fit => Nat.not_le_of_lt (upper _ low)
    (verification_window len fit le (Nat.zero_lt_succ _) small
      (ready _ (Nat.le_trans (Nat.le_add_right _ _) ge)) matrix cap)⟩

end PNP.Pure.Tape.Bounds

#print axioms PNP.Pure.Tape.Bounds.inside
#print axioms PNP.Pure.Tape.Bounds.prefix_same
#print axioms PNP.Pure.Tape.Bounds.suffix_same
#print axioms PNP.Pure.Tape.Bounds.certified_splice
#print axioms PNP.Pure.Tape.Bounds.certified_injects
#print axioms PNP.Pure.Tape.Bounds.select_list
#print axioms PNP.Pure.Tape.Bounds.certified
#print axioms PNP.Pure.Tape.Bounds.verifier_bound
#print axioms PNP.Pure.Tape.Bounds.verifier_quadratic
#print axioms PNP.Pure.Tape.Bounds.verification_window
#print axioms PNP.Pure.Tape.Bounds.verifier_tail
