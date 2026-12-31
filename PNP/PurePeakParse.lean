import PNP.PurePeakRef

/-!
# Unique parsing including the unconsumed suffix
-/

namespace PNP.Pure.Tape.Peak.Count

open TraceBound Lift

variable {n m d k i j a b : Nat}

variable {x y t : Form} {pool seen temp rest last : Bank} {u v w : List Bool}


inductive Packed (n d : Nat) : Bank → Form → Bank → List Bool → Prop
  | ref {b : Bank} {i : Nat} {t : Form} : Named n b i t → i < 2^d →
      Packed n d b t b (false::digits d i)
  | fork {b c e : Bank} {p q : Form} {g o : Bool} {l r : List Bool} :
      Packed n d b p c l → Packed n d c q e r →
      Packed n d b (.gate g o p q) (.gate g o p q::e) (true::g::o::(l++r))

theorem assoc (x y z : List Bool) : (x++y)++z = x++(y++z) := by
  induction x with
  | nil => rfl
  | cons a _ ih => exact congrArg (List.cons a) ih

theorem Packed.unique {u' v' : List Bool} (left : Packed n d seen x rest u)
    (right : Packed n d seen y last v) (eq : u ++ u' = v ++ v') :
    x = y ∧ rest = last ∧ u' = v' := by
  induction left generalizing y v last u' v' with
  | ref c l =>
    cases right with
    | ref e r =>
      obtain ⟨same,tail⟩ := digits_cancel l r (List.cons.inj eq).2
      exact ⟨c.unique e same,rfl,tail⟩
    | fork _ _ => exact (Bool.false_ne_true (List.cons.inj eq).1).elim
  | @fork b c e p q g o l r _ _ ih jh =>
    cases right with
    | ref _ _ => exact (Bool.false_ne_true (List.cons.inj eq).1.symm).elim
    | @fork _ a f h k g' o' s t one two =>
      have head := List.cons.inj (List.cons.inj eq).2
      have op := List.cons.inj head.2
      have tails := (assoc l r u').symm.trans (op.2.trans (assoc s t v'))
      obtain ⟨pEq,bankEq,tail⟩ := ih one tails
      subst a
      obtain ⟨qEq,endEq,suffixEq⟩ := jh two tail
      have flag := head.1
      have kind := op.1
      subst h
      subst k
      subst f
      subst g'
      subst o'
      exact ⟨rfl,rfl,suffixEq⟩

end PNP.Pure.Tape.Peak.Count

#print axioms PNP.Pure.Tape.Peak.Count.assoc
#print axioms PNP.Pure.Tape.Peak.Count.Packed.unique
