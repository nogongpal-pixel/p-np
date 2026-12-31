import PNP.PureAntiCheck
import PNP.PureAntiSound

/-!
# A local obstruction on the prefix of a single correct machine

The same polynomial certificate width works for every opponent and clock.
A single correct answer at a stopping time rules out every closed family
of rows fitting this instance. There is no time bound on that answer.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

open Universal PNP.Pure.Tape.Index
variable {Q Γ : Type} {L R n t : Nat} {x : Word n} {p : Nat → Nat}

def Brief (M : Machine Q Γ) (x : Word n) (R L : Nat) :=
  ∃ sheet : Table, ∀ z : Data, ProgramAt z R (describe M) → SourceAt z x →
    Written z L sheet → Closed z L R n

theorem supplied (M : Machine Q Γ) (sz : TableauProof.Fits M (p n) R n)
    (read : Starts (code M R) x) (small : Brief M x R (p n)) :
    language p n x := by
  obtain ⟨sheet,valid⟩ := small
  let y := tile (p n) sheet
  exact ⟨y,(check_iff (DiagonalTime.frame M sz read y)).mpr
    (valid _ (DiagonalTime.program M read y) (DiagonalTime.original _ _ x y)
      (DiagonalTime.copy x sheet _ _))⟩

theorem conflict (M : Machine Q Γ) (sz : TableauProof.Fits M (p n) R n)
    (read : Starts (code M R) x) (ok : DiagonalTime.CorrectAt M (language p) x t) :
    M.result x t = false ∧ ¬Brief M x R (p n) := by
  have impossible : ¬language p n x := by
    rintro ⟨y,check⟩
    have valid := (check_iff (DiagonalTime.frame M sz read y)).mp check
    exact sound M sz (DiagonalTime.program M read y)
      (DiagonalTime.original _ _ x y) valid ok.1 (ok.2.mp ⟨y,check⟩)
  exact ⟨Bool.eq_false_iff.mpr (fun yes => impossible (ok.2.mpr yes)),
    fun small => impossible (supplied M sz read small)⟩

theorem fixed_size {M : Machine Q Γ} (legal : Legal M R)
    (read : Starts (code M R) x) : TableauProof.Fits M (cap n) R n :=
  ⟨Nat.le_refl _,legal.1,Nat.le_trans (Nat.le_of_succ_le (head_long R))
    (Nat.le_trans read.1 (Nat.le_add_right _ _)),legal.2⟩

theorem fixed_lower (M : Machine Q Γ) (legal : Legal M R)
    (read : Starts (code M R) x) (ok : DiagonalTime.CorrectAt M fixed x t) :
    M.result x t = false ∧ ¬Brief M x R (n+n) :=
  conflict M (fixed_size legal read) read ok

theorem all_suffixes (M : Machine Q Γ) (legal : Legal M R)
    (ok : M.Decides p fixed) (w : Word n) :
    let x := append (code M R) w
    let m := headSize R + n
    M.result x (p m) = false ∧ ¬Brief M x R (m+m) :=
  fixed_lower M legal (DiagonalTime.extend_prefix M R w) (ok _ _)

theorem single (M : Machine Q Γ) (legal : Legal M R) (ok : M.Decides p fixed)
    (room : headSize R ≤ n) :
    M.result (standard (code M R) n) (p n) = false ∧
      ¬Brief M (standard (code M R) n) R (n+n) :=
  fixed_lower M legal (standard_starts _ room) (ok _ _)

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.supplied
#print axioms PNP.Pure.Tape.TraceBound.Anti.conflict
#print axioms PNP.Pure.Tape.TraceBound.Anti.fixed_size
#print axioms PNP.Pure.Tape.TraceBound.Anti.fixed_lower
#print axioms PNP.Pure.Tape.TraceBound.Anti.all_suffixes
#print axioms PNP.Pure.Tape.TraceBound.Anti.single
