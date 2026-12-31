import PNP.PurePeakJoin

/-!
# What every successful first block must prove

A smaller circuit for the chosen table supplies a specific challenge.
An arbitrary second table can be sent with an empty challenge region
to obtain the upper bound and the tie break.
-/

namespace PNP.Pure.Tape.Peak

open TraceBound Universal Lift

variable {N n m s t i j k a b : Nat}

variable {L U W : Nat} {w : Word L} {u : Word (offer L)} {x : Word n}


theorem Stands.view (ok : Stands w u n s) (r : Reads x w) (len : width n (2^n) = L) :
    s < flags L ∧ stream u (value x) = true := by
  let empty : Word (contest (second L)) := fun _ => false
  obtain ⟨y,a,_⟩ := ok empty
  have big := Nat.le_trans (width_second _ _) (Nat.le_of_eq len)
  have read := echoed w u empty y r len
  have written := saved w u empty y big
  have valid := positive_iff read (Nat.le_trans (width_ge _ _) (Nat.le_of_eq len)) big
    a.2.2.2.2.1 written
  exact ⟨Nat.lt_of_not_ge a.2.2.1,valid.mp a.2.2.2.2.2⟩

theorem Stands.lower (ok : Stands w u n s) (hn : n ≤ L) (ht : 2^n ≤ L)
    (hs : s < flags L) : ¬ Below n (stream u) s := by
  rintro ⟨a,lo,small⟩
  have lu : L ≤ second L := Nat.le_add_right _ _
  have au : a ≤ second L :=
    Nat.le_trans (Nat.le_of_lt (Nat.lt_trans lo hs)) (flags_le L)
  obtain ⟨c,proof⟩ := Cert.send (Nat.le_trans hn lu) (Nat.le_trans ht lu) au rfl small
  let first : Word (second L) := fun _ => false
  let g := append first c
  obtain ⟨y,offered,no,_⟩ := ok g
  have packet := (sections w u g y).2.1
  have record := written_right first c packet
  have marks := offered.2.2.2.2.1
  exact no ⟨a,lo,proof _ _ _ _ _ _ hn ht marks (saved w u g y ht) record⟩

theorem Stands.upper (ok : Stands w u n s) (hn : n ≤ L) (ht : 2^n ≤ L) (g : Bits) :
    Fits n g s ∧ (Before (2^n) g (stream u) → Below n g s) := by
  let table := takeWord g (second L)
  let empty : Word (Cert.amount (second L)) := fun _ => false
  let guess := append table empty
  have room : 2^n ≤ second L := Nat.le_trans ht (Nat.le_add_right _ _)
  obtain ⟨y,offered,_,a,le,earlierAt,valid⟩ := ok guess
  have start := written_left table empty (sections w u guess y).2.1
  have write : Gate.Writes (join w u guess y) (second L) (2^n) g := by
    intro i hi
    have inside := Nat.lt_of_lt_of_le hi room
    exact (start i inside).trans (in_word table inside)
  have fit := Cert.get hn ht rfl offered.2.2.2.2.1 write valid
  exact ⟨fit.mono le,fun e =>
    ⟨a,earlierAt ((earlier write (saved w u guess y ht)).mpr e),fit⟩⟩

theorem Stands.top (ok : Stands w u n s) (r : Reads x w) (len : width n (2^n) = L) :
    Top n (stream u) s ∧ stream u (value x) = true := by
  have hn := Nat.le_trans (width_ge _ _) (Nat.le_of_eq len)
  have ht := Nat.le_trans (width_second _ _) (Nat.le_of_eq len)
  obtain ⟨hs,bit⟩ := ok.view r len
  exact ⟨⟨ok.lower hn ht hs,ok.upper hn ht⟩,bit⟩

theorem necessary (yes : maximal n x) :
    ∃ f s, Top n f s ∧ f (value x) = true := by
  have r := encoded x (Nat.pow_pos (n := n) (Nat.zero_lt_succ 1))
  obtain ⟨u,s,win⟩ := (request_iff rfl r).mp yes
  exact ⟨_,_,win.top r rfl⟩

theorem Top.reply {f : Bits} (top : Top n f s) (g : Bits) :
    ∃ a, a ≤ s ∧ (Before (2^n) g f → a < s) ∧ Fits n g a := by
  rcases compare (2^n) g f with lo | hi | same
  · obtain ⟨a,small,h⟩ := (top.2 g).2 lo
    exact ⟨a,Nat.le_of_lt small,fun _ => small,h⟩
  · exact ⟨s,Nat.le_refl _,fun e => (hi.reverse e).elim,(top.2 g).1⟩
  · exact ⟨s,Nat.le_refl _,fun e => (e.different same).elim,(top.2 g).1⟩

end PNP.Pure.Tape.Peak

#print axioms PNP.Pure.Tape.Peak.Stands.view
#print axioms PNP.Pure.Tape.Peak.Stands.lower
#print axioms PNP.Pure.Tape.Peak.Stands.upper
#print axioms PNP.Pure.Tape.Peak.Stands.top
#print axioms PNP.Pure.Tape.Peak.necessary
#print axioms PNP.Pure.Tape.Peak.Top.reply
