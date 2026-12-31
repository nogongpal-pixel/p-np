import PNP.PureSharpAgree

/-!
# Keeping the exact excess above twice the input parameter

On the dyadic lengths n=2^l, a polynomial clock needs only l*d+1
address bits per field. In a fixed family of word queries, every gate
above the cost of the two overflow flags survives at all sufficiently
large lengths.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

open Universal

variable {Q Γ : Type} {M : Machine Q Γ} {n m l r b : Nat} {x : Word n}

theorem flatten_cost (space : 6*(r+1) ≤ m) (tags : 5 ≤ top (r+1))
    (hard : ∀ p : Program (Pin r), Compact M x p → b < p.size)
    (c : Program (Fin m)) (solves : Solves c (fun y => readRecord M x r y = true)) :
    b < c.size := by
  have run : Run (raw r) (fun v => output c (flat m v)) c.size :=
    Available.substitute c (fun j => Run.pin (raw r) (wire r j.val))
  obtain ⟨p,size,eval⟩ := run
  apply Nat.lt_of_lt_of_le _ size
  apply hard
  intro tag t i a d w ht ha hi hb hc hd
  exact (eval _).trans ((bool_agree (solves _).symm).trans
    (readRecord_flat space tags M x ht ha hi hb hc hd))

theorem top_mono {u v : Nat} (le : u ≤ v) : top u ≤ top v :=
  top_iff.mpr (Nat.lt_of_lt_of_le (top_iff.mp (Nat.le_refl _))
    (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) le))

theorem dyadic_room (R : Nat) {T : Nat → Nat} (poly : Poly T) :
    ∃ d H, 0 < d ∧ ∀ l, H ≤ l → l*d ≤ 2^l ∧
      Room R (2^l) (l*d) (T (2^l + 2^l)) := by
  obtain ⟨d,H,_,fit⟩ := logarithmic_space R poly
  obtain ⟨J,thin⟩ := Balance.eventual (Poly.variableN.mul (.constant (d+1)))
  refine ⟨d+1,H+J+1,Nat.zero_lt_succ _,?_⟩
  intro l late
  have positive := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) late
  have both := Nat.le_of_succ_le late
  have room := fit l (Nat.le_trans (Nat.le_add_right _ _) both)
  have grow : l*d+1 ≤ l*(d+1) := Nat.add_le_add_left positive _
  have higher := top_mono grow
  exact ⟨thin l (Nat.le_trans (Nat.le_add_left _ _) both),
    Nat.le_trans room.2.2.1 higher,Nat.le_trans room.2.2.2.1 higher,
    Nat.lt_of_lt_of_le room.2.2.2.2 higher⟩

def AtLeast (s : Nat → Nat) (l b : Nat) := 2^l + 2^l + b ≤ s (2^l)

def Residual (s : Nat → Nat) : Prop :=
  ∃ (Q Γ : Type) (M : Machine Q Γ) (R d H : Nat), Timely M ∧ Legal M R ∧ 0 < d ∧
    ∀ m, H ≤ m → ∀ p : Program (Fin m), Solves p (addresses M R d m) →
      let l := level d m
      ∀ b, AtLeast s l b → l*d + l*d + b < p.size

theorem residual {s : Nat → Nat} (hard : PolyCone s) : Residual s := by
  obtain ⟨Q,Γ,M,R,H,timely,legal,allowed,each⟩ := hard
  obtain ⟨T,poly,halt⟩ := timely
  obtain ⟨d,J,pd,narrow⟩ := dyadic_room R poly
  obtain ⟨K,enough⟩ := Balance.eventual (Poly.variableN.add .variableN)
  refine ⟨Q,Γ,M,R,d,(H+K+J+3)*scale d,⟨T,poly,halt⟩,legal,pd,?_⟩
  intro m late p check
  dsimp only
  intro b budget
  have full := level_large late
  have big := Nat.le_trans (Nat.le_add_left _ _) full
  have pos := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) big
  have earlier := Nat.le_trans (Nat.le_add_right _ _) full
  have first := Nat.le_trans (Nat.le_add_right _ _) earlier
  have size := Nat.le_trans first (Nat.le_of_succ_le (Catalogue.high_enough _))
  have len := Nat.le_trans (Nat.le_add_right _ _) size
  have enoughSpace := enough _ (Nat.le_trans (Nat.le_add_left _ _) size)
  obtain ⟨width,room⟩ := narrow _ (Nat.le_trans (Nat.le_add_left _ _) earlier)
  have start := standard_starts (code M R) (Nat.le_trans allowed len)
  have bound := each _ len _ start
  exact flatten_cost (level_room pos) (tags_room pd big)
    (fun _ small => excess_lower legal enoughSpace start bound room width
      (halt _ _) budget small) p check

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.flatten_cost
#print axioms PNP.Pure.Tape.TraceBound.Sharp.top_mono
#print axioms PNP.Pure.Tape.TraceBound.Sharp.dyadic_room
#print axioms PNP.Pure.Tape.TraceBound.Sharp.residual
