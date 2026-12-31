import PNP.PureTraceAddress
import PNP.PureTableau

/-!
# A single predicate on circuit descriptions of positive tableaux

The input x contains a fixed header when the predicate is used for a
particular machine. The test itself reads all program fields from x.
It allows extra facts. The second half of the machine input is fixed to
zeros to remove all nondeterministic choices.
-/

namespace PNP.Pure.Tape.TraceBound

open PNP.Pure.Tape.Universal PNP.Pure.Tape.Universal.TableauProof

variable {Q Γ : Type} {n r R b : Nat} {x y : Word n}

def zeroWord (n : Nat) : Word n := fun _ => false

def fullInput (x : Word n) := append x (zeroWord n)

def Starts (pre : Word r) (x : Word n) : Prop :=
  r ≤ n ∧ ∀ i, i < r → Lift.stream x i = Lift.stream pre i

def standard (pre : Word r) (n : Nat) : Word n := Lift.takeWord (Lift.stream pre) n

theorem standard_starts (pre : Word r) (len : r ≤ n) : Starts pre (standard pre n) :=
  ⟨len,fun _ hi => Lift.in_word _ (Nat.lt_of_lt_of_le hi len)⟩

theorem starts_same {pre : Word r} (h : Starts pre x) (same : Same y x) : Starts pre y :=
  ⟨h.1,fun i hi =>
    have inside := Nat.lt_of_lt_of_le hi h.1
    (Lift.in_word y inside).trans ((same _).trans
      ((Lift.in_word x inside).symm.trans (h.2 i hi)))⟩

def ports (x : Word n) (R : Nat) (T : Table) : Data :=
  ⟨fun t q a u b w => Lift.stream x (spot R t q a u b w),Lift.stream x,T⟩

def Evidence (x : Word n) (R : Nat) (T : Table) :=
  GuessAt (ports x R T) (zeroWord n) ∧ Tableau (ports x R T) (2^n) R n

def Short (x : Word n) (R b : Nat) :=
  ∃ p : Program (Pin n), p.size ≤ b ∧ Evidence x R (decode p)

def Reports (x : Word n) (b : Nat) :=
  ∃ y : Word n, Same y x ∧
    ∃ R, 2 ≤ R ∧ headSize R ≤ n ∧ HeaderOK y R ∧ Short y R b

def Hard (x : Word n) (R b : Nat) :=
  ∀ p : Program (Pin n), Evidence x R (decode p) → b < p.size

def Accepts (M : Machine Q Γ) (x : Word n) :=
  M.result (fullInput x) (2^n) = true

def exactTable (M : Machine Q Γ) (x : Word n) : Table := record M x (zeroWord n)

variable (M : Machine Q Γ)

def code (M : Machine Q Γ) (R : Nat) := headerWord R (Index.describe M)

theorem prefix_header (start : Starts (code M R) x) : HeaderOK x R :=
  ⟨(start.2 R (head_long R)).trans (header_zero R _),
   fun i hi => (start.2 i (Nat.lt_of_lt_of_le hi
     (Nat.le_trans (Nat.le_succ _) (head_long R)))).trans (header_one _ hi)⟩

theorem prefix_program (start : Starts (code M R) x) (T : Table) :
    ProgramAt (ports x R T) R (Index.describe M) :=
  fun _ _ _ _ _ _ ht hq ha hu hb hw =>
    (start.2 _ (spot_lt ht hq ha hu hb hw)).trans
      (header_at _ ht hq ha hu hb hw)

theorem port_source (R : Nat) (T : Table) (same : Same y x) :
    SourceAt (ports y R T) x :=
  fun _ hi => (Lift.in_word y hi).trans ((same _).trans (Lift.in_word x hi).symm)

theorem reports_sound (size : TableauProof.Fits M (2^n) R n) (start : Starts (code M R) x)
    (h : Reports x b) : Accepts M x := by
  obtain ⟨y,same,S,_,_,head,p,_,guess,table⟩ := h
  have read := starts_same start same
  have eq := header_unique head (prefix_header M read)
  subst S
  exact accepted M size (prefix_program M read _) (port_source _ _ same) guess table

theorem exact_evidence (size : TableauProof.Fits M (2^n) R n) (start : Starts (code M R) x)
    (accept : Accepts M x) : Evidence x R (exactTable M x) := by
  have wr : Written (ports x R (exactTable M x)) (2^n) (record M x (zeroWord n)) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  exact ⟨recorded_guess M size.1 wr,recorded M size (prefix_program M start _)
    (port_source _ _ (fun _ => rfl)) wr accept⟩

theorem missing_hard (hr : 2 ≤ R) (start : Starts (code M R) x)
    (no : ¬Reports x b) : Hard x R b :=
  fun p evidence => Nat.lt_of_not_ge fun small =>
    no ⟨x,fun _ => rfl,R,hr,start.1,prefix_header M start,p,small,evidence⟩

theorem direct_conflict (size : TableauProof.Fits M (2^n) R n) (start : Starts (code M R) x)
    (answer : Accepts M x ↔ ¬Reports x b) :
    Accepts M x ∧ Evidence x R (exactTable M x) ∧ Hard x R b := by
  have no : ¬Reports x b := fun h => answer.mp (reports_sound M size start h) h
  have accept := answer.mpr no
  exact ⟨accept,exact_evidence M size start accept,missing_hard M size.2.1 start no⟩

theorem exact_hard (size : TableauProof.Fits M (2^n) R n) (start : Starts (code M R) x)
    (yes : Accepts M x) (hard : Hard x R b) (p : Program (Pin n))
    (wr : Written (ports x R (decode p)) (2^n) (record M x (zeroWord n))) :
    b < p.size :=
  hard p ⟨recorded_guess M size.1 wr,recorded M size (prefix_program M start _)
    (port_source _ _ (fun _ => rfl)) wr yes⟩


end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.standard_starts
#print axioms PNP.Pure.Tape.TraceBound.starts_same
#print axioms PNP.Pure.Tape.TraceBound.prefix_header
#print axioms PNP.Pure.Tape.TraceBound.prefix_program
#print axioms PNP.Pure.Tape.TraceBound.port_source
#print axioms PNP.Pure.Tape.TraceBound.reports_sound
#print axioms PNP.Pure.Tape.TraceBound.exact_evidence
#print axioms PNP.Pure.Tape.TraceBound.missing_hard
#print axioms PNP.Pure.Tape.TraceBound.direct_conflict
#print axioms PNP.Pure.Tape.TraceBound.exact_hard
