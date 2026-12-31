import PNP.PureHierarchyAction
import PNP.PureHierarchyRecord

/-!
# A fixed verifier on every extension of a program prefix

Only the number of certificate bits varies with the chosen horizon.
All payload bits, including the program itself, are read as input
to the machine named by the prefix.
-/

namespace PNP.Pure.Tape.DiagonalTime

open Universal Universal.TableauProof PNP.Pure.Tape.Index

variable {Q Γ : Type} (M : Machine Q Γ)
variable {L R n t i q a h : Nat} {x : Word n} {z : Data}

open Lift

def project (q : Nat → Nat) : Family :=
  fun n x => ∃ y : Word (q n), check (n+q n) (append x y)

theorem at_width (q : Nat → Nat) : Window.AtWidth (project q) q :=
  ⟨DiagonalTime.check,check_in_p,fun _ _ => Iff.rfl⟩

theorem in_np {q : Nat → Nat} (poly : Poly q) : InNP (project q) :=
  Window.at_width_np poly (at_width _)

def Begins (R : Nat) (x : Word n) :=
  headSize R ≤ n ∧
    ∀ i, i < headSize R → stream x i = stream (headerWord R (describe M)) i

theorem extend_prefix (R : Nat) (x : Word n) :
    Begins M R (append (headerWord R (describe M)) x) :=
  ⟨Nat.le_add_right _ _,fun _ hi => stream_left _ _ hi⟩

theorem same_prefix (start : Begins M R x) {k : Nat} (w : Word k) :
    Begins M R (append x w) :=
  ⟨Nat.le_trans start.1 (Nat.le_add_right _ _),fun _ hi =>
    (stream_left _ _ (Nat.lt_of_lt_of_le hi start.1)).trans (start.2 _ hi)⟩

theorem program (start : Begins M R x) (w : Word (certSize L)) :
    ProgramAt (ports (append x w) L R n) R (describe M) :=
  fun _ _ _ _ _ _ ht hq ha hu hb hw =>
    ((same_prefix M start w).2 _ (spot_lt ht hq ha hu hb hw)).trans
      (header_at _ ht hq ha hu hb hw)

theorem frame (size : TableauProof.Fits M L R n) (start : Begins M R x)
    (w : Word (certSize L)) : Form (append x w) L R n := by
  have read := (same_prefix M start w).2
  exact ⟨rfl,size.2.1,size.2.2.1,size.1,start.1,
    (read _ (head_long R)).trans (header_zero _ _),
    fun _ hi => (read _ (Nat.lt_of_lt_of_le hi
      (Nat.le_trans (Nat.le_succ _) (head_long R)))).trans (header_one _ hi)⟩

theorem copy (x : Word n) (p : Table) (L R : Nat) :
    Written (ports (append x (tile L p)) L R n) L p :=
  fun _ _ _ _ _ _ ht hq ha hu hb hw =>
    (stream_right _ _ (place_lt ht hq ha hu hb hw)).trans (tile_at _ _ ht hq ha hu hb hw)

theorem original (L R : Nat) (x : Word n) (w : Word (certSize L)) :
    SourceAt (ports (append x w) L R n) x :=
  fun _ hi => stream_left _ _ hi

theorem project_iff {w : Nat → Nat} (size : TableauProof.Fits M L R n)
    (start : Begins M R x) (len : w n = certSize L) :
    project w n x ↔ M.result x L = true := by
  unfold project
  rw [len]
  constructor
  · rintro ⟨y,ok⟩
    exact sound M size (program M start y) (original L R x y)
      ((check_iff (frame M size start y)).mp ok)
  · intro ok
    let y := tile L (plain M x)
    exact ⟨y,(check_iff (frame M size start y)).mpr
      (complete M size (program M start y) (original L R x y) (copy x _ L R) ok)⟩

end PNP.Pure.Tape.DiagonalTime

#print axioms PNP.Pure.Tape.DiagonalTime.at_width
#print axioms PNP.Pure.Tape.DiagonalTime.in_np
#print axioms PNP.Pure.Tape.DiagonalTime.extend_prefix
#print axioms PNP.Pure.Tape.DiagonalTime.same_prefix
#print axioms PNP.Pure.Tape.DiagonalTime.program
#print axioms PNP.Pure.Tape.DiagonalTime.frame
#print axioms PNP.Pure.Tape.DiagonalTime.copy
#print axioms PNP.Pure.Tape.DiagonalTime.original
#print axioms PNP.Pure.Tape.DiagonalTime.project_iff
