import PNP.PureTruthRaw
import PNP.PureExPadDivision

/-!
# Passing the full-coordinate lower bound to words

A word circuit is restricted to the six original pin groups by wire
substitution. Only the coordinates used by Written must agree, and all
of them fit in n+1 bits. This step does not assume that M halts early.
-/

namespace PNP.Pure.Tape.TraceBound

open PNP.Pure.Tape.Universal

variable {Q Γ : Type} {M : Machine Q Γ} {n m R b : Nat} {x : Word n}

theorem truth_room (pos : 0 < m/12) : 6 * (m/12 + 1) ≤ m := by
  let n := m/12
  have many : n+1 ≤ n+n := Nat.add_le_add_left pos n
  have eq : 6*(n+n) = 12*n := by
    rw [Nat.mul_add, Nat.mul_comm 6 n, ← Nat.mul_add, Nat.mul_comm n]
  exact Nat.le_trans (Nat.mul_le_mul_left 6 many)
    (Nat.le_trans (Nat.le_of_eq eq) (Pad.ExPad.div_bounds (Nat.zero_lt_succ 11) m).1)

theorem truth_tags (late : 3 ≤ n) : 5 ≤ top (n+1) :=
  Nat.le_trans (show 5 ≤ 2^3 by decide)
    (Nat.le_trans (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) late) (endpoint_le _))

theorem truth_written (space : 6*(n+1) ≤ m) (tags : 5 ≤ top (n+1))
    (c : Program (Fin m)) (solves : Solves c (fun y => readRecord M x n y = true)) (R : Nat) :
    ∃ p : Program (Pin n), p.size ≤ c.size ∧
      Written (ports x R (decode p)) (2^n) (exactTable M x) := by
  have run : Run (raw n) (fun v => output c (flat m v)) c.size :=
    Available.substitute c (fun j => Run.pin (raw n) (wire n j.val))
  obtain ⟨p, size, eval⟩ := run
  refine ⟨p, size, ?_⟩
  intro tag t i a b w htag ht hi ha hb hw
  have room := endpoint_le n
  exact (eval (address n tag t i a b w)).trans ((bool_agree (solves _).symm).trans
    (readRecord_flat space tags M x htag (Nat.le_trans ht room) (Nat.le_trans hi room)
      (Nat.le_trans ha room) (Nat.le_trans hb room) (Nat.le_trans hw room)))

theorem truth_lower (space : 6*(n+1) ≤ m) (tags : 5 ≤ top (n+1))
    (legal : Legal M R) (len : n+n ≤ 2^n) (start : Starts (code M R) x)
    (lower : Lower M R x b) (c : Program (Fin m))
    (solves : Solves c (fun y => readRecord M x n y = true)) : b < c.size := by
  obtain ⟨p, cost, written⟩ := truth_written space tags c solves R
  exact Nat.lt_of_lt_of_le
    (exact_hard M (fits_prefix legal len start) start lower.1 lower.2.2 p written) cost

theorem raw_eventually {s : Nat → Nat} (h : Cone s) :
    ∃ (Q Γ : Type) (M : Machine Q Γ) (R H : Nat), Legal M R ∧
      ∀ m, H ≤ m → ∀ c : Program (Fin m), Solves c (Raw M R m) → s (m/12) < c.size := by
  obtain ⟨Q, Γ, A, r, k, legal, header, all⟩ := h
  obtain ⟨j, enough⟩ := Balance.eventual (Poly.variableN.add .variableN)
  refine ⟨Q, Γ, A, r, 12*(k+j+3), legal, ?_⟩
  intro m late c solves
  have len : k+j+3 ≤ m/12 := (Pad.ExPad.div_iff (Nat.zero_lt_succ 11)).mpr late
  have full := Nat.le_trans (Nat.le_add_right _ _) len
  have long := Nat.le_trans (Nat.le_add_right _ _) full
  have time := enough _ (Nat.le_trans (Nat.le_add_left _ _) full)
  have big := Nat.le_trans (Nat.le_add_left _ _) len
  have pos := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) big
  have start := standard_starts (code A r) (Nat.le_trans header long)
  exact truth_lower (truth_room pos) (truth_tags big) legal time start (all _ long _ start) c solves

end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.truth_room
#print axioms PNP.Pure.Tape.TraceBound.truth_tags
#print axioms PNP.Pure.Tape.TraceBound.truth_written
#print axioms PNP.Pure.Tape.TraceBound.truth_lower
#print axioms PNP.Pure.Tape.TraceBound.raw_eventually
