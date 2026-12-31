import PNP.PureMaxObstructionExtension

/-!
# A finite failure predicate

At a specified length n and observation time t the quantifiers run
over input representatives, candidate sizes through 4*2^n, truth
tables and bounded circuit records. No test of totality is needed.
-/

namespace PNP.Pure.Tape.Peak.Obstruction

open TraceBound Universal

variable {Q Γ : Type} {n s t : Nat} {F : Family} {f : Bits}

def Possible (n s : Nat) (f : Bits) : Prop :=
  let L := n+2^n+s
  ∃ u ∈ words (Cert.amount L), probe L n (2^n) s _ (append (view f L) u)

theorem possible_iff : Possible n s f ↔ Fits n f s := by
  let L := n+2^n+s
  have hn : n ≤ L := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have ht : 2^n ≤ L := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hs : s ≤ L := Nat.le_add_left _ _
  refine Iff.trans ?_ (fits_probe f hn ht hs).symm
  constructor
  · rintro ⟨u,_,ok⟩
    exact ⟨u,ok⟩
  · rintro ⟨u,ok⟩
    obtain ⟨v,mem,same⟩ := representatives u
    obtain ⟨_,_,A,clock,_,dec⟩ := probe_p L n (2^n) s
    have pair := same_append (x := view f L) (x' := view f L) (fun _ => rfl) same
    exact ⟨v,mem,(dec _ _).2.mpr ((Window.output_same A pair (clock _)).trans
      ((dec _ _).2.mp ok))⟩

variable (M : Machine Q Γ)

def answer (t : Nat) : Family := fun _ x => M.result x t = true

def truth (n t : Nat) : Bits := fun j => M.result (fun i : Fin n => dig j i.val) t

theorem truth_at (x : Word n) (t : Nat) : truth M n t (value x) = M.result x t :=
  Window.output_same M (x := fun i : Fin n => dig (value x) i.val) (y := x)
    (fun i => (dig_value x i.val).trans (Lift.in_word x i.isLt)) t

def Missing (n t : Nat) : Prop :=
  ∃ s ∈ window (4*2^n), Possible n s (truth M n t) ∧
    ∃ y ∈ words (2^n), ¬ Possible n s (Lift.stream y)

theorem missing_iff : Missing M n t ↔ Loss (answer M t) n := by
  constructor
  · rintro ⟨s,_,fits,y,_,no⟩
    obtain ⟨p,le,ok⟩ := possible_iff.mp fits
    exact ⟨p,fun x => bit_congr ((ok x).trans (truth_at M x t)).symm,
      Lift.stream y,fun small => no (possible_iff.mpr (small.mono le))⟩
  · rintro ⟨p,solve,g,large⟩
    obtain ⟨s,le,_,top⟩ := optimum n
    have strict : p.size < s := Nat.lt_of_not_ge fun enough =>
      large ((top.2 g).1.mono enough)
    have fit : Fits n (truth M n t) p.size := by
      refine ⟨p,Nat.le_refl _,?_⟩
      intro x
      exact (bits_eq (solve x).symm).trans (truth_at M x t).symm
    obtain ⟨y,mem,same⟩ := representative (2^n) g
    exact ⟨p.size,window_mem (Nat.le_trans (Nat.le_of_lt strict) le),possible_iff.mpr fit,
      y,mem,fun small => large ((possible_iff.mp small).change same)⟩

def Timeout (n t : Nat) : Prop := ∃ x ∈ words n, ¬Terminates M x t

def Fault (n t : Nat) : Prop := Timeout M n t ∨ Missing M n t

theorem halt_cases (n t : Nat) :
    Timeout M n t ∨ ∀ x : Word n, Terminates M x t := by
  let flag := fun x : Word n => !(M.halted (M.after x t).state)
  cases bit : Pure.any flag (words n) with
  | true =>
    obtain ⟨x,mem,fail⟩ := (any_iff _ _).mp bit
    exact .inl ⟨x,mem,(Window.invert_iff _).mp fail⟩
  | false =>
    refine .inr ?_
    intro x
    obtain ⟨y,mem,same⟩ := representatives x
    have no : ¬flag y = true := fun bad =>
      Bool.false_ne_true (bit.symm.trans ((any_iff _ _).mpr ⟨y,mem,bad⟩))
    have stop : M.halted (M.after y t).state = true := by
      cases out : M.halted (M.after y t).state with
      | true => rfl
      | false => exact (no ((Window.invert_iff _).mpr
          (fun yes => Bool.false_ne_true (out.symm.trans yes)))).elim
    exact (Window.halted_same M same t).symm.trans stop

theorem fault_cases (n t : Nat) : Fault M n t ∨ ¬Fault M n t := by
  rcases halt_cases M n t with out | stops
  · exact .inl (.inl out)
  obtain ⟨_,_,A,fill,q,poly,ok⟩ := Pad.total M (Poly.constant t)
  have easy : InP (answer M t) := Pad.pullback A fill (Poly.constant t) poly ok
  rcases alternatives_at (in_e_of_p easy) n with hard | loss
  · refine .inr ?_
    rintro (⟨x,_,bad⟩ | miss)
    · exact bad (stops x)
    · exact hard.excludes ((missing_iff M).mp miss)
  · exact .inl (.inr ((missing_iff M).mpr loss))

theorem fault_of_loss (obs : ∀ x : Word n, Terminates M x t → (F n x ↔ M.result x t = true))
    (small : Loss F n) : Fault M n t := by
  rcases halt_cases M n t with out | stop
  · exact .inl out
  · have same : At F (answer M t) n := fun x => obs x (stop x)
    exact .inr ((missing_iff M).mpr (same.symm.loss small))

theorem loss_of_fault (ok : ∀ x : Word n, Terminates M x t ∧ (F n x ↔ M.result x t = true))
    (bad : Fault M n t) : Loss F n := by
  rcases bad with ⟨x,_,long⟩ | miss
  · exact (long (ok x).1).elim
  · have same : At F (answer M t) n := fun x => (ok x).2
    exact same.loss ((missing_iff M).mp miss)

end PNP.Pure.Tape.Peak.Obstruction

#print axioms PNP.Pure.Tape.Peak.Obstruction.possible_iff
#print axioms PNP.Pure.Tape.Peak.Obstruction.truth_at
#print axioms PNP.Pure.Tape.Peak.Obstruction.missing_iff
#print axioms PNP.Pure.Tape.Peak.Obstruction.halt_cases
#print axioms PNP.Pure.Tape.Peak.Obstruction.fault_cases
#print axioms PNP.Pure.Tape.Peak.Obstruction.fault_of_loss
#print axioms PNP.Pure.Tape.Peak.Obstruction.loss_of_fault
