import PNP.PureCursorCheck

/-!
# Logical operations on tests with restored registers

All restrictions on the environment concern the visible positions.
A repeated test is allowed to start with arbitrary bounded scratch.
-/

namespace PNP.Pure.Tape.Cursor

variable {P L R A : Pred} {k n i : Nat} {e s : Store}

def Valid (n k : Nat) (e : Store) := ∀ i, i < k → e i ≤ n

theorem Match.valid (m : Match n k e s) : Valid n k e :=
  fun j h => Nat.le_trans (Nat.le_of_eq (m.same j h).symm) (m.bound _)

theorem Checks.congr (h : Checks k P)
    (eq : ∀ n (x : Word n) e, Valid n k e → (A n x e ↔ P n x e)) :
    Checks k A := by
  obtain ⟨c,t,poly,run⟩ := h
  refine ⟨c,t,poly,fun n x e s m => ?_⟩
  obtain ⟨u,b,r,ok,iff⟩ := run n x e s m
  exact ⟨u,b,r,ok,(eq n x e m.valid).trans iff⟩

theorem Checks.decide (h : Checks k P) (x : Word n) (v : Valid n k e) :
    P n x e ∨ ¬P n x e := by
  let s := fun j => if j < k then e j else 0
  have bound : ∀ j, s j ≤ n := by
    intro j
    unfold s
    by_cases d : j < k
    · rw [ite_eq_left d]
      exact v j d
    · rw [ite_eq_right d]
      exact Nat.zero_le _
  obtain ⟨_,_,_,run⟩ := h
  obtain ⟨_,b,_,_,iff⟩ := run n x e s ⟨bound,fun _ d => ite_eq_left d⟩
  cases b with
  | true => exact .inl (iff.mpr rfl)
  | false => exact .inr fun yes => Bool.false_ne_true (iff.mp yes)

theorem Checks.casesOnBit (chk : Checks k P) (left : Checks k L) (right : Checks k R)
    (yes : ∀ n (x : Word n) e, P n x e → (A n x e ↔ L n x e))
    (no : ∀ n (x : Word n) e, ¬P n x e → (A n x e ↔ R n x e)) :
    Checks k A := by
  obtain ⟨c,t,p,rc⟩ := chk
  obtain ⟨a,d,u,ra⟩ := left
  obtain ⟨b,g,v,rb⟩ := right
  refine ⟨.branch c a b,_,(p.add (u.add v)).add (.constant 1),fun n x e s m => ?_⟩
  obtain ⟨z,bit,one,matchZ,out⟩ := rc n x e s m
  cases bit with
  | true =>
    obtain ⟨w,r,two,matchW,res⟩ := ra n x e z matchZ
    exact ⟨w,r,one.branch (l := a) (r := b) (two.grow (Nat.le_add_right _ _)),
      matchW,(yes n x e (out.mpr rfl)).trans res⟩
  | false =>
    obtain ⟨w,r,two,matchW,res⟩ := rb n x e z matchZ
    exact ⟨w,r,one.branch (l := a) (r := b) (two.grow (Nat.le_add_left _ _)),
      matchW,(no n x e (fun h => Bool.false_ne_true (out.mp h))).trans res⟩

theorem always (k : Nat) : Checks k (fun _ _ _ => True) :=
  ⟨.test 0 (fun _ _ => true),_,.constant 1,fun _ _ _ s m =>
    ⟨s,true,⟨1,Nat.le_refl _,.test ..⟩,m,⟨fun _ => rfl,fun _ => True.intro⟩⟩⟩

theorem never (k : Nat) : Checks k (fun _ _ _ => False) :=
  ⟨.test 0 (fun _ _ => false),_,.constant 1,fun _ _ _ s m =>
    ⟨s,false,⟨1,Nat.le_refl _,.test ..⟩,m,⟨fun h => h.elim,Bool.false_ne_true⟩⟩⟩

theorem Checks.not (h : Checks k P) : Checks k (fun n x e => ¬P n x e) :=
  h.casesOnBit (never k) (always k)
    (fun _ _ _ p => ⟨fun h => h p,False.elim⟩)
    (fun _ _ _ p => ⟨fun _ => True.intro,fun _ => p⟩)

theorem Checks.and (h : Checks k P) (g : Checks k L) :
    Checks k (fun n x e => P n x e ∧ L n x e) :=
  h.casesOnBit g (never k) (fun _ _ _ p => ⟨And.right,fun y => ⟨p,y⟩⟩)
    (fun _ _ _ p => ⟨fun y => p y.1,False.elim⟩)

theorem Checks.or (h : Checks k P) (g : Checks k L) :
    Checks k (fun n x e => P n x e ∨ L n x e) :=
  h.casesOnBit (always k) g (fun _ _ _ p => ⟨fun _ => True.intro,fun _ => .inl p⟩)
    (fun _ _ _ p => ⟨fun y => y.elim (fun z => (p z).elim) id,Or.inr⟩)

theorem Checks.imp (h : Checks k P) (g : Checks k L) :
    Checks k (fun n x e => P n x e → L n x e) :=
  h.casesOnBit g (always k) (fun _ _ _ p => ⟨fun y => y p,fun y _ => y⟩)
    (fun _ _ _ p => ⟨fun _ => True.intro,fun _ y => (p y).elim⟩)

theorem Checks.iff (h : Checks k P) (g : Checks k L) :
    Checks k (fun n x e => P n x e ↔ L n x e) :=
  ((h.imp g).and (g.imp h)).congr fun _ _ _ _ =>
    ⟨fun r => ⟨r.mp,r.mpr⟩,fun r => ⟨r.1,r.2⟩⟩

theorem Checks.close {F : Family} (h : Checks 0 (fun n x _ => F n x)) :
    ∃ c t, Poly t ∧ Computes c t F := by
  obtain ⟨c,t,p,run⟩ := h
  refine ⟨c,t,p,fun n x => ?_⟩
  obtain ⟨s,b,⟨k,le,r⟩,_,out⟩ := run n x (fun _ => 0) (fun _ => 0)
    ⟨fun _ => Nat.zero_le _,fun _ _ => rfl⟩
  exact ⟨s,b,k,le,r,out⟩

end PNP.Pure.Tape.Cursor

#print axioms PNP.Pure.Tape.Cursor.Match.valid
#print axioms PNP.Pure.Tape.Cursor.Checks.congr
#print axioms PNP.Pure.Tape.Cursor.Checks.decide
#print axioms PNP.Pure.Tape.Cursor.Checks.casesOnBit
#print axioms PNP.Pure.Tape.Cursor.always
#print axioms PNP.Pure.Tape.Cursor.never
#print axioms PNP.Pure.Tape.Cursor.Checks.not
#print axioms PNP.Pure.Tape.Cursor.Checks.and
#print axioms PNP.Pure.Tape.Cursor.Checks.or
#print axioms PNP.Pure.Tape.Cursor.Checks.imp
#print axioms PNP.Pure.Tape.Cursor.Checks.iff
#print axioms PNP.Pure.Tape.Cursor.Checks.close
