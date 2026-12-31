import PNP.PureCounterMove

/-!
# Counting down a temporary register

Each iteration decrements the counter just before the body. The body
must preserve this new value. It need not preserve higher registers.
An invariant indexed by the number of completed iterations supplies
the postcondition without storing that index in the machine.
-/

namespace PNP.Pure.Tape.Cursor.Counter

variable {n t a i : Nat} {x : Word n} {s u v : Store} {c : Cmd} {b : Bool}

def turn (i : Nat) (c : Cmd) : Cmd :=
  .branch (zero i) (literal true) (chain (.move i .left) (chain c (literal false)))

def loop (i : Nat) (c : Cmd) : Cmd := .untilTrue (turn i c)

def cost (t m : Nat) := 4 + (t+7)*m

theorem cost_poly {t : Nat → Nat} (h : Poly t) : Poly (fun n => cost (t n) n) :=
  .add (.constant 4) (.mul (.add h (.constant 7)) .variableN)

theorem cost_mono (h : a ≤ n) (t : Nat) : cost t a ≤ cost t n :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ h) 4

theorem turn_cost (t : Nat) : 1+(1+(t+1+1)+1)+1 = t+6 :=
  (congrArg Nat.succ (Nat.add_comm 1 (1+(t+2)+1))).trans
    (congrArg (fun k => k+3) (Nat.add_comm 1 (t+2)))

theorem loop_cost (t m : Nat) : (t+6) + cost t m + 1 = cost t (m+1) :=
  (congrArg Nat.succ (Nat.add_comm (t+6) (cost t m))).trans
    (Nat.add_assoc 4 ((t+7)*m) (t+7))

theorem turn_live (p : 0 < s i) (h : Takes x c (down s i) u b t) :
    Takes x (turn i c) s u false (t+6) :=
  (if_false (zero_false x p) (literal true)
    (then_do (dec x s i) (then_do h (say x false u)))).grow (Nat.le_of_eq (turn_cost t))

theorem loop_end (h : s i = 0) (x : Word n) (c : Cmd) : Takes x (loop i c) s s true 4 :=
  have h' : Takes x (turn i c) s s true 3 :=
    if_true (zero_true x h) _ (say x true s)
  h'.elim fun _ e => ⟨_,Nat.succ_le_succ e.1,.done e.2⟩

theorem loop_more (p : 0 < s i) (h : Takes x c (down s i) u b t)
    (r : Takes x (loop i c) u v true a) : Takes x (loop i c) s v true (t+6+a+1) :=
  (turn_live p h).elim fun _ he => r.elim fun _ hr =>
    ⟨_,Nat.succ_le_succ (Nat.add_le_add he.1 hr.1),.more he.2 hr.2⟩

def Step (x : Word n) (i : Nat) (c : Cmd) (t : Nat) (P : Nat → Store → Prop) :=
  ∀ j w, P j w → 0 < w i → ∃ v b,
    Takes x c (down w i) v b t ∧ P (j+1) v ∧ v i = (w i).pred

theorem loop_aux {P : Nat → Store → Prop} (step : Step x i c t P)
    (m j : Nat) (w : Store) (size : w i = m) (init : P j w) :
    ∃ u, Takes x (loop i c) w u true (cost t m) ∧ P (j+m) u ∧ u i = 0 := by
  induction m generalizing j w with
  | zero => exact ⟨w,loop_end size x c,init,size⟩
  | succ m ih =>
    have p : 0 < w i := Nat.lt_of_lt_of_le (Nat.zero_lt_succ m) (Nat.le_of_eq size.symm)
    obtain ⟨v,b,h,hv,cnt⟩ := step j w init p
    obtain ⟨u,k,l,z⟩ := ih (j+1) v (cnt.trans (congrArg Nat.pred size)) hv
    have fin := Eq.subst (motive := fun a => P a u) (Nat.succ_add j m) l
    exact ⟨u,(loop_more p h k).grow (Nat.le_of_eq (loop_cost t m)),fin,z⟩

theorem iterate {P : Nat → Store → Prop} (step : Step x i c t P)
    (init : P 0 s) (bound : s i ≤ n) :
    ∃ u, Takes x (loop i c) s u true (cost t n) ∧ P (s i) u ∧ u i = 0 := by
  obtain ⟨u,h,v,z⟩ := loop_aux step (s i) 0 s rfl init
  exact ⟨u,h.grow (cost_mono bound t),Eq.subst (motive := fun a => P a u) (Nat.zero_add _) v,z⟩

end PNP.Pure.Tape.Cursor.Counter

#print axioms PNP.Pure.Tape.Cursor.Counter.cost_poly
#print axioms PNP.Pure.Tape.Cursor.Counter.cost_mono
#print axioms PNP.Pure.Tape.Cursor.Counter.turn_cost
#print axioms PNP.Pure.Tape.Cursor.Counter.loop_cost
#print axioms PNP.Pure.Tape.Cursor.Counter.turn_live
#print axioms PNP.Pure.Tape.Cursor.Counter.loop_end
#print axioms PNP.Pure.Tape.Cursor.Counter.loop_more
#print axioms PNP.Pure.Tape.Cursor.Counter.loop_aux
#print axioms PNP.Pure.Tape.Cursor.Counter.iterate
