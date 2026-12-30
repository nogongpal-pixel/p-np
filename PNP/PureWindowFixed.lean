import PNP.PureWindowCode

/-!
# Finite obstructions for a fixed language

A code has a single time polynomial and a single certificate width
polynomial. The cap on the finite control can be arbitrary but is
fixed before moving the window. The negations in the conclusions
do not require an unbounded choice or a Markov principle.
-/

namespace PNP.Pure.Tape.Window

open PNP.Pure.Tape.Index

variable {F : Family} {q : Nat → Nat} {b i : Nat}

def AtWidth (F : Family) (q : Nat → Nat) :=
  ∃ V, InP V ∧ ∀ n (x : Word n), F n x ↔ ∃ y : Word (q n), V (n+q n) (append x y)

theorem at_zero : AtWidth F (fun _ => 0) ↔ InP F := by
  constructor
  · intro cert
    obtain ⟨V,⟨Q,Γ,M,T,poly,machine⟩,spec⟩ := cert
    exact ⟨Q,Γ,M,T,poly,fun n x =>
      ⟨(machine n x).1,(spec n x).trans <| Iff.trans (b := V n x)
        ⟨fun yes => yes.elim fun _ h => h,fun yes => ⟨fun _ => false,yes⟩⟩ (machine n x).2⟩⟩
  · intro check
    exact ⟨F,check,fun _ _ =>
      ⟨fun h => ⟨fun _ => false,h⟩,fun yes => yes.elim fun _ h => h⟩⟩

theorem at_width_np (len : Poly q) (h : AtWidth F q) : InNP F :=
  h.elim fun V ok => ⟨V,q,ok.1,len,ok.2⟩

theorem global_width (h : AtWidth F q) : ∃ r, ∀ b, NFit r q b F := by
  obtain ⟨V,⟨Q,Γ,M,T,poly,works⟩,spec⟩ := h
  refine ⟨⟨M.states.length+M.symbols.length,T,poly⟩,fun _ =>
    ⟨Q,Γ,M,⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩,
     fun n _ x => (works n x).1,?_⟩⟩
  intro n _ x
  exact (spec n x).trans
    ⟨fun yes => yes.elim fun y ok => ⟨y,(works _ _).2.mp ok⟩,
     fun yes => yes.elim fun y ok => ⟨y,(works _ _).2.mpr ok⟩⟩

theorem width_of_code (valid : GoodNP i) (width : limit i = q)
    (ok : ∀ n (x : Word n), F n x ↔ npListing i n x = true) : AtWidth F q := by
  subst q
  exact ⟨fun n x => listing (verifier i) n x = true,good_in_p valid,
    fun n x => (ok n x).trans (np_spec i x)⟩

def Excludes (F : Family) (q : Nat → Nat) (i b : Nat) :=
  limit i = q → ¬ FitsCode i b F

theorem one_obstruction (lab : ∀ n, Labelled (F n)) (hard : ¬AtWidth F q) (i : Nat) :
    ¬ ¬ ∃ b, Excludes F q i b := by
  intro no
  have all : ∀ b, ¬ ¬ FitsCode i b F :=
    fun b bad => no ⟨b,fun _ => bad⟩
  apply admissible_of_fits all
  intro ok
  exact no ⟨0,fun width _ => hard (width_of_code ok width (compatible lab all))⟩

theorem together (lab : ∀ n, Labelled (F n)) (hard : ¬AtWidth F q) :
    ∀ B, ¬ ¬ ∃ b, ∀ i, i ≤ B → Excludes F q i b
  | 0 => fun no => one_obstruction lab hard 0 fun yes => yes.elim fun b bad =>
      no ⟨b,fun _ le => (Nat.eq_zero_of_le_zero le).symm ▸ bad⟩
  | B+1 => fun no => together lab hard B fun before => before.elim fun b reject =>
      one_obstruction lab hard (B+1) fun after => after.elim fun a last =>
        no ⟨b+a,fun i le width ok => (Nat.lt_or_eq_of_le le).elim
          (fun low => reject i (Nat.le_of_lt_succ low) width (ok.shrink (Nat.le_add_right _ _)))
          (fun eq => last (eq ▸ width) (eq ▸ ok.shrink (Nat.le_add_left _ _)))⟩

theorem fixed_iff (lab : ∀ n, Labelled (F n)) (len : Poly q) :
    ¬AtWidth F q ↔ ∀ r, ¬ ¬ ∃ b, ¬NFit r q b F := by
  constructor
  · intro hard r no
    obtain ⟨B,represent⟩ := representative r len
    apply together lab hard B
    intro block
    obtain ⟨b,bad⟩ := block
    exact no ⟨b,fun fit => (represent b F fit).elim fun i ok => bad i ok.1 ok.2.1 ok.2.2⟩
  · intro blocks check
    obtain ⟨r,all⟩ := global_width check
    exact blocks r fun yes => yes.elim fun b bad => bad (all b)

theorem uniform_iff (lab : ∀ n, Labelled (F n)) :
    ¬InP F ↔ ∀ r, ¬ ¬ ∃ b, ¬DFit r b F := by
  constructor
  · intro hard r no
    exact (fixed_iff lab (Poly.constant 0)).mp (fun h => hard (at_zero.mp h)) r
      fun yes => yes.elim fun b bad => no ⟨b,fun f => bad (zero_iff.mpr f)⟩
  · intro blocks p
    obtain ⟨r,all⟩ := global_d p
    exact blocks r fun yes => yes.elim fun b bad => bad (all b)

theorem nondeterministic_iff (lab : ∀ n, Labelled (F n)) :
    ¬InNP F ↔ ∀ q, Poly q → ∀ r, ¬ ¬ ∃ b, ¬NFit r q b F := by
  constructor
  · intro hard q len
    exact (fixed_iff lab len).mp fun w => hard (at_width_np len w)
  · intro blocks np
    obtain ⟨r,q,len,all⟩ := global_n np
    exact blocks q len r fun yes => yes.elim fun b bad => bad (all b)

end PNP.Pure.Tape.Window

#print axioms PNP.Pure.Tape.Window.at_zero
#print axioms PNP.Pure.Tape.Window.at_width_np
#print axioms PNP.Pure.Tape.Window.global_width
#print axioms PNP.Pure.Tape.Window.width_of_code
#print axioms PNP.Pure.Tape.Window.one_obstruction
#print axioms PNP.Pure.Tape.Window.together
#print axioms PNP.Pure.Tape.Window.fixed_iff
#print axioms PNP.Pure.Tape.Window.uniform_iff
#print axioms PNP.Pure.Tape.Window.nondeterministic_iff
