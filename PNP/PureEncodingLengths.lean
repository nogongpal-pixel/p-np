import PNP.PureUniversalData

/-!
# Polynomial lengths and bounds for a fixed table prefix

Five radix digits suffice for each of the six certificate tables.
The header does not vary with the input once the program and R are
fixed. The size estimates include empty inputs and zero padding.
-/

namespace PNP.Pure.Tape.Universal

theorem certSize_poly : Poly certSize :=
  have digit := Poly.variableN.add (.constant 1)
  (((((Poly.constant 6).mul digit).mul digit).mul digit).mul digit).mul digit

theorem packLength_poly {g : Nat → Nat} (len : Poly g) (R : Nat) :
    Poly (fun n => packLength R n (g n)) :=
  (Poly.constant (headSize R)).add ((Poly.constant 3).mul (Poly.variableN.add len))

theorem pack_bound (R n m : Nat) : n + m ≤ packLength R n m :=
  Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
    (Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 1 ≤ 3)) (Nat.le_add_left _ _))

theorem source_bound (R n m : Nat) : n + n ≤ packLength R n m :=
  Nat.le_trans (Nat.le_of_eq (Nat.two_mul n).symm)
    (Nat.le_trans (Nat.mul_le_mul (by decide : 2 ≤ 3) (Nat.le_add_right n m))
      (Nat.le_add_left _ _))

theorem radius_bound (R n m : Nat) : R ≤ packLength R n m :=
  Nat.le_trans (Nat.le_succ _) (Nat.le_trans (head_long R) (Nat.le_add_right _ _))

theorem pack_in_p (R : Nat) (d : Index.Description) {g : Nat → Nat} {F : Family}
    (len : Poly g) (h : InP F) :
    InP (fun n x => F (packLength R n (g n)) (pack R d x (g n))) :=
  Transfer.preimage_p (prefix_p (headSize R) (headerWord R d) h) len

variable {M L L' R R' n n' : Nat} {w : Word M}

theorem header_unique (h : HeaderOK w R) (k : HeaderOK w R') : R = R' :=
  Nat.le_antisymm
    (Nat.le_of_not_lt (fun lt => Bool.false_ne_true (k.1.symm.trans (h.2 _ lt))))
    (Nat.le_of_not_lt (fun lt => Bool.false_ne_true (h.1.symm.trans (k.2 _ lt))))

theorem gap_unique (h : GapOK w R n) (k : GapOK w R n') : n = n' :=
  Nat.le_antisymm
    (Nat.le_of_not_lt (fun lt => Bool.false_ne_true ((h.2 _ lt).symm.trans k.1)))
    (Nat.le_of_not_lt (fun lt => Bool.false_ne_true ((k.2 _ lt).symm.trans h.1)))

theorem shape_unique (h : Shape w L R n) (k : Shape w L' R' n') :
    L = L' ∧ R = R' ∧ n = n' := by
  obtain ⟨length,_,_,_,head,gap⟩ := h
  obtain ⟨length',_,_,_,head',gap'⟩ := k
  have eq := header_unique head head'
  exact ⟨split_unique certSize_poly (length.trans length'.symm),eq,
    gap_unique gap (eq.symm ▸ gap')⟩


end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.certSize_poly
#print axioms PNP.Pure.Tape.Universal.packLength_poly
#print axioms PNP.Pure.Tape.Universal.pack_bound
#print axioms PNP.Pure.Tape.Universal.source_bound
#print axioms PNP.Pure.Tape.Universal.radius_bound
#print axioms PNP.Pure.Tape.Universal.pack_in_p
#print axioms PNP.Pure.Tape.Universal.header_unique
#print axioms PNP.Pure.Tape.Universal.gap_unique
#print axioms PNP.Pure.Tape.Universal.shape_unique
