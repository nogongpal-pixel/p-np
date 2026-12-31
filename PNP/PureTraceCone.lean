import PNP.PureTraceQuestion

/-!
# Conditional lower bounds on all sufficiently long words of one prefix

The fixed problem Question is defined before choosing the polynomial,
machine, header, and threshold. The upper bound in Cofinal is a separate
hypothesis. No such bound is proved here.
-/

namespace PNP.Pure.Tape.TraceBound

open PNP.Pure.Tape.Universal

variable {Q Γ : Type} {M : Machine Q Γ} {R n : Nat} {x : Word n} {s g : Nat → Nat}

def Legal (M : Machine Q Γ) (R : Nat) : Prop :=
  2 ≤ R ∧ M.states.length ≤ R ∧ M.symbols.length ≤ R

def Lower (M : Machine Q Γ) (R : Nat) (x : Word n) (b : Nat) : Prop :=
  Accepts M x ∧ Evidence x R (exactTable M x) ∧ Hard x R b

def Cone (s : Nat → Nat) : Prop :=
  ∃ (Q Γ : Type) (M : Machine Q Γ) (R H : Nat), Legal M R ∧ headSize R ≤ H ∧
    ∀ n, H ≤ n → ∀ x : Word n, Starts (code M R) x → Lower M R x (s n)

def Cofinal (s : Nat → Nat) : Prop :=
  ∀ (Q Γ : Type) (M : Machine Q Γ) (R : Nat), Legal M R →
    ∀ H, ∃ n, H ≤ n ∧ ∃ x : Word n, Starts (code M R) x ∧
      (¬Accepts M x ∨ Short x R (s n))

theorem fits_prefix (legal : Legal M R) (len : n+n ≤ 2^n) (start : Starts (code M R) x) :
    TableauProof.Fits M (2^n) R n :=
  have room := Nat.le_trans (head_long R) start.1
  ⟨len,legal.1,Nat.le_trans (Nat.le_of_succ_le room)
    (Nat.le_trans (Nat.le_add_right _ _) len),legal.2⟩

theorem long_prefix (runs : Against s) : Cone s := by
  obtain ⟨U,V,A,start,correct⟩ := runs
  let r := A.states.length + A.symbols.length + 2
  have legal : Legal A r := ⟨Nat.le_add_left _ _,
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)⟩
  obtain ⟨u,large⟩ := Balance.eventual (Poly.variableN.add .variableN)
  refine ⟨U,V,A,r,headSize r + (start+u),legal,Nat.le_add_right _ _,?_⟩
  intro n late x read
  have both := Nat.le_trans (Nat.le_add_left _ _) late
  have size := fits_prefix legal (large n (Nat.le_trans (Nat.le_add_left _ _) both)) read
  exact direct_conflict A size read (correct n (Nat.le_trans (Nat.le_add_right _ _) both) x)

theorem standard_lower (h : Cone s) :
    ∃ (Q Γ : Type) (M : Machine Q Γ) (R H : Nat), Legal M R ∧
      ∀ n, H ≤ n → Lower M R (standard (code M R) n) (s n) := by
  obtain ⟨Q,Γ,M,R,H,size,room,all⟩ := h
  exact ⟨Q,Γ,M,R,H,size,fun n late =>
    all n late _ (standard_starts _ (Nat.le_trans room late))⟩

theorem disjoint (hard : Cone s) (often : Cofinal s) : False := by
  obtain ⟨Q,Γ,M,R,H,size,_,all⟩ := hard
  obtain ⟨n,late,x,start,good⟩ := often Q Γ M R size H
  have h := all n late x start
  exact good.elim (fun no => no h.1) fun short =>
    short.elim fun p hp => Nat.not_lt_of_ge hp.1 (h.2.2 p hp.2)

theorem all_polynomials (quick : InP Question) (len : Poly g) (pos : ∀ n, 0 < g n) :
    Cone (fun n => g (n+n)) :=
  long_prefix (against_of_in_p quick len pos)

theorem excludes_question (len : Poly g) (pos : ∀ n, 0 < g n)
    (often : Cofinal (fun n => g (n+n))) : ¬InP Question :=
  fun quick => disjoint (all_polynomials quick len pos) often

/-- Explicit second-level premise. It is not postulated for Question. -/
def SecondLevel (F : Family) : Prop :=
  ∃ (A : Family) (p : Nat → Nat), InNP A ∧ Poly p ∧
    ∀ n (x : Word n), F n x ↔ ∃ y : Word (p n), ¬A (n+p n) (append x y)

theorem complement_p {A : Family} (h : InP A) : InP (fun n x => ¬A n x) := by
  obtain ⟨Q,Γ,M,T,poly,ok⟩ := h
  refine ⟨Q,Γ,opposite M,T,poly,?_⟩
  intro n x
  exact ⟨(congrArg (fun c : Config Q Γ => M.halted c.state) (opposite_after M x (T n))).trans
    (ok n x).1,(opposite_answer M ok x (Nat.le_refl _)).symm⟩

theorem collapse {F : Family} (eq : PeqNP) (cert : SecondLevel F) : InP F := by
  obtain ⟨A,p,np,len,ok⟩ := cert
  exact (eq F).mpr ⟨_,p,complement_p ((eq A).mpr np),len,ok⟩

theorem conditional (cert : SecondLevel Question) (len : Poly g) (pos : ∀ n, 0 < g n)
    (often : Cofinal (fun n => g (n+n))) : ¬PeqNP :=
  fun eq => excludes_question len pos often (collapse eq cert)


end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.fits_prefix
#print axioms PNP.Pure.Tape.TraceBound.long_prefix
#print axioms PNP.Pure.Tape.TraceBound.standard_lower
#print axioms PNP.Pure.Tape.TraceBound.disjoint
#print axioms PNP.Pure.Tape.TraceBound.all_polynomials
#print axioms PNP.Pure.Tape.TraceBound.excludes_question
#print axioms PNP.Pure.Tape.TraceBound.complement_p
#print axioms PNP.Pure.Tape.TraceBound.collapse
#print axioms PNP.Pure.Tape.TraceBound.conditional
