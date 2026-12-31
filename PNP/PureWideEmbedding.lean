import PNP.PureWideData

/-!
# Exact recovery of the universal language

No validity promise on the original input is used. Every virtual bit
agrees with the bit of the original input followed by the selected
certificate, so even malformed headers read exactly the same data.
-/

namespace PNP.Pure.Tape.Wide

open PNP.Pure.Tape.Lift PNP.Pure.Tape.Universal

variable {M L Y i : Nat} {z : Word M}

theorem verifier_iff (g : Gap z L) (len : L+certSize L ≤ M) :
    verifier M z ↔ check (L+certSize L) (view z L (L+certSize L)) := by
  constructor
  · rintro ⟨a,_,b,_,found,size,ok⟩
    have eq := gap_unique found g
    subst a
    subst b
    exact ok
  · intro ok
    exact ⟨L,Nat.le_trans (Nat.le_add_right _ _) len,_,len,g,rfl,ok⟩

variable (x : Word L) (y : Word Y)

def joined (x : Word L) (y : Word Y) := append (encode x (padding L)) y

theorem fields (hi : i < L+padding L) :
    stream (joined x y) (3*i+1) = (symbol x i).2.1 ∧
    stream (joined x y) (3*i+2) = (symbol x i).2.2 :=
  have high : 3*i+2 < start L := full_tag (Nat.le_refl _) hi
  have low := Nat.le_of_succ_le high
  ⟨(stream_left (encode x (padding L)) y low).trans
    ((in_word _ low).trans (at_digit x i 1 (by decide))),
   (stream_left (encode x (padding L)) y high).trans
    ((in_word _ high).trans (at_digit x i 2 (by decide)))⟩

theorem source (hi : i < L) :
    stream (joined x y) (3*i+1) = stream x i ∧ stream (joined x y) (3*i+2) = false := by
  have pair := fields x y (Nat.lt_add_right _ hi)
  have eq : symbol x i = fixed (x ⟨i,hi⟩) := dite_eq_left hi
  rw [eq] at pair
  exact ⟨pair.1.trans (in_word x hi).symm,pair.2⟩

theorem joined_gap : Gap (joined x y) L := by
  have pair := fields x y (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _))
  have eq : symbol x L = hole := dite_eq_right (Nat.lt_irrefl _)
  rw [eq] at pair
  exact ⟨pair.2,fun _ hi => (source x y hi).2⟩

theorem joined_iff (p : Word (certSize L)) (len : certSize L ≤ Y)
    (same : ∀ j, j < certSize L → stream y j = stream p j) :
    verifier (start L + Y) (joined x y) ↔ check (L+certSize L) (append x p) := by
  have space := Nat.le_trans (room L) (Nat.le_add_right (start L) Y)
  refine (verifier_iff (joined_gap x y) space).trans
    (Branch.respects check_in_p _ _ rfl ?_)
  intro j hj
  rcases Nat.lt_or_ge j L with lt | ge
  · exact (view_left hj lt).trans ((source x y lt).1.trans (stream_left x p lt).symm)
  · obtain ⟨k,rfl⟩ := difference ge
    have inside := Nat.lt_of_add_lt_add_left hj
    exact (view_right hj).trans
      ((stream_right (encode x (padding L)) y (Nat.lt_of_lt_of_le inside len)).trans
        ((same k inside).trans (stream_right x p inside).symm))

theorem embedding_at (q : Nat → Nat) (wide : ∀ L, certSize L ≤ q (start L)) :
    Embeds language (target q) padding := by
  intro L x
  have enough := wide L
  constructor
  · rintro ⟨p,ok⟩
    let y := takeWord (stream p) (q (start L))
    exact ⟨y,(joined_iff x y p enough
      (fun _ hj => in_word y (Nat.lt_of_lt_of_le hj enough))).mpr ok⟩
  · rintro ⟨y,ok⟩
    let p := takeWord (stream y) (certSize L)
    exact ⟨p,(joined_iff x y p enough (fun _ hj => (in_word p hj).symm)).mp ok⟩

theorem embedding (q : Nat → Nat) (wide : ∀ n, n ≤ q n) :
    Embeds language (target q) padding :=
  embedding_at q fun L => Nat.le_trans (Nat.le_add_left _ L)
    (Nat.le_trans (room L) (wide _))

end PNP.Pure.Tape.Wide

#print axioms PNP.Pure.Tape.Wide.verifier_iff
#print axioms PNP.Pure.Tape.Wide.fields
#print axioms PNP.Pure.Tape.Wide.source
#print axioms PNP.Pure.Tape.Wide.joined_gap
#print axioms PNP.Pure.Tape.Wide.joined_iff
#print axioms PNP.Pure.Tape.Wide.embedding_at
#print axioms PNP.Pure.Tape.Wide.embedding
