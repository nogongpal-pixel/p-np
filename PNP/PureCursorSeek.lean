import PNP.PureCursorReset

/-!
# Searching all input positions, including the one after the last bit

The loop stops on the first success or at the right endpoint.
One final check distinguishes these two cases.
-/

namespace PNP.Pure.Tape.Cursor

variable {n k t j a i : Nat} {e s u : Store} {c : Cmd} {x : Word n}
  {P : Pred} {b : Bool}

theorem Match.extend (m : Match n k e s) (atI : s k = i) :
    Match n (k+1) (write e k i) s := by
  refine ⟨m.bound,?_⟩
  intro j lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | eq
  · exact (m.same _ l).trans (write_ne _ _ _ _ (Nat.ne_of_lt l)).symm
  · rw [eq,write_self]
    exact atI

theorem Match.forget (m : Match n (k+1) (write e k i) s) :
    Match n k e s ∧ s k = i :=
  ⟨⟨m.bound,fun _ lt => (m.same _ (Nat.lt_succ_of_lt lt)).trans
    (write_ne _ _ _ _ (Nat.ne_of_lt lt))⟩,
   (m.same k (Nat.lt_succ_self _)).trans (write_self ..)⟩

def retry (k : Nat) : Cmd := .branch (edge k) (say true) (stepAndRetry k .right)

def seekBody (k : Nat) (c : Cmd) : Cmd := .branch c (say true) (retry k)

theorem stop_at_edge (x : Word n) (eq : u k = n) : Takes x (retry k) u u true 5 := by
  have e := edge_ok x u k
  rw [(edge_iff x (Nat.le_of_eq eq)).mp eq] at e
  exact (e.branch (l := say true) (r := stepAndRetry k .right) (spoken ..)).grow (by decide)

theorem step_at_bit (x : Word n) (eq : u k = i) (lt : i < n) :
    Takes x (retry k) u (write u k (i+1)) false 5 := by
  have e := edge_ok x u k
  rw [eq,Heads.look,dite_eq_left lt] at e
  have step := moved x u k .right
  rw [eq,Heads.shift,ite_eq_left lt] at step
  exact e.branch (l := say true) (r := stepAndRetry k .right) step

def CheckAt (x : Word n) (k : Nat) (e : Store) (c : Cmd) (t : Nat) (P : Pred) :=
  ∀ i s, Match n k e s → s k = i →
    ∃ u b, Takes x c s u b t ∧ Match n k e u ∧ u k = i ∧ (P n x (write e k i) ↔ b = true)

def Tail (n : Nat) (x : Word n) (k : Nat) (e : Store) (P : Pred) (i : Nat) :=
  ∃ j, i ≤ j ∧ j ≤ n ∧ P n x (write e k j)

def Seek (x : Word n) (k : Nat) (e : Store) (c : Cmd) (t : Nat)
    (P : Pred) (i d : Nat) (s : Store) :=
  ∃ u, Takes x (.untilTrue (seekBody k c)) s u true ((t+7)*(d+1)) ∧
    Match n k e u ∧ (Tail n x k e P i ↔ P n x (write e k (u k)))

theorem seek_done (run : Takes x (seekBody k c) s u true (t+6)) (pos : u k = i)
    (bound : i ≤ n) (ok : Match n k e u)
    (why : P n x (write e k i) ∨ i = n) (d : Nat) : Seek x k e c t P i d s := by
  refine ⟨u,run.last.grow (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)),ok,?_⟩
  rw [pos]
  constructor
  · rintro ⟨j,low,high,p⟩
    rcases why with y | z
    · exact y
    · have eq := Nat.le_antisymm low (Nat.le_trans high (Nat.le_of_eq z.symm))
      rw [eq]
      exact p
  · exact fun y => ⟨i,Nat.le_refl _,bound,y⟩

theorem seek_failed (no : ¬P n x (write e k i)) :
    Tail n x k e P i ↔ Tail n x k e P (i+1) := by
  constructor
  · rintro ⟨j,lo,hi,yes⟩
    rcases Nat.lt_or_eq_of_le lo with lt | eq
    · exact ⟨j,lt,hi,yes⟩
    · rw [← eq] at yes
      exact (no yes).elim
  · rintro ⟨j,lo,hi,yes⟩
    exact ⟨j,Nat.le_trans (Nat.le_succ _) lo,hi,yes⟩

theorem seek_aux {d : Nat} (test : CheckAt x k e c t P) (m : Match n k e s)
    (pos : s k = i) (limit : n ≤ i+d) : Seek x k e c t P i d s := by
  induction d using Nat.strongRecOn generalizing i s with
  | ind d ih =>
    have bound := Nat.le_trans (Nat.le_of_eq pos.symm) (m.bound k)
    obtain ⟨u,b,run,ok,cur,out⟩ := test i s m pos
    cases b with
    | true =>
      have step := run.branch (l := say true) (r := retry k) ((spoken x u true).grow (by decide : 1 ≤ 5))
      exact seek_done step cur bound ok (.inl (out.mpr rfl)) d
    | false =>
      rcases Nat.lt_or_eq_of_le bound with lt | eq
      · cases d with
        | zero => exact (Nat.not_le_of_lt lt limit).elim
        | succ d =>
          have step := run.branch (l := say true) (r := retry k) (step_at_bit x cur lt)
          have le : n ≤ (i+1)+d := Nat.le_trans limit (Nat.le_of_eq (Nat.add_right_comm i d 1))
          obtain ⟨z,rest,after,yes⟩ := ih d (Nat.lt_succ_self _) (ok.write_at lt) (write_self ..) le
          have cost : t+6+(t+7)*(d+1)+1 = (t+7)*(d+1+1) := by
            rw [Nat.mul_succ (t+7) (d+1),Nat.add_comm (t+6),Nat.add_assoc]
          exact ⟨z,(step.again rest).grow (Nat.le_of_eq cost),after,
            (seek_failed fun w => Bool.false_ne_true (out.mp w)).trans yes⟩
      · have step := run.branch (l := say true) (r := retry k) (stop_at_edge x (cur.trans eq))
        exact seek_done step cur bound ok (.inr eq) d

def seek (k : Nat) (c : Cmd) : Cmd :=
  afterCmd (reset k) (afterCmd (.untilTrue (seekBody k c)) c)

theorem Checks.some (h : Checks (k+1) P) :
    Checks k (fun n x e => ∃ i, i ≤ n ∧ P n x (write e k i)) := by
  obtain ⟨c,t,poly,run⟩ := h
  have succ : Poly (fun n => n+1) := Poly.variableN.add (.constant 1)
  have init := (Poly.constant 6).mul succ
  have seekTime := ((poly.add (.constant 7)).mul succ).add poly
  refine ⟨seek k c,_,(init.add (seekTime.add (.constant 1))).add (.constant 1),
    fun n x e s m => ?_⟩
  have atJ : CheckAt x k e c (t n) P := by
    intro j z ok eq
    obtain ⟨v,b,r,m',out⟩ := run n x _ z (ok.extend eq)
    exact ⟨v,b,r,m'.forget.1,m'.forget.2,out⟩
  obtain ⟨u,start,good,zero⟩ := reset_ok x m
  obtain ⟨v,loop,final,iff⟩ := seek_aux (d := n) atJ good zero (Nat.le_of_eq (Nat.zero_add n).symm)
  obtain ⟨w,b,last,endOk,_,answer⟩ := atJ (v k) v final rfl
  refine ⟨w,b,start.after (loop.after last),endOk,Iff.trans ?_ (iff.trans answer)⟩
  exact ⟨fun yes => yes.elim fun i p => ⟨i,Nat.zero_le _,p⟩,
    fun hit => hit.elim fun i p => ⟨i,p.2⟩⟩

theorem Valid.write_at (h : Valid n k e) (lim : i ≤ n) :
    Valid n (k+1) (write e k i) := by
  intro j bound
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ bound) with lt | eq
  · rw [write_ne _ _ _ _ (Nat.ne_of_lt lt)]
    exact h j lt
  · rw [eq,write_self]
    exact lim

theorem Checks.all (h : Checks (k+1) P) :
    Checks k (fun n x e => ∀ i, i ≤ n → P n x (write e k i)) := by
  apply h.not.some.not.congr
  intro n x e valid
  constructor
  · exact fun yes no => no.elim fun i r => r.2 (yes i r.1)
  · intro no i le
    exact (h.decide x (valid.write_at le)).elim id fun bad => (no ⟨i,le,bad⟩).elim

end PNP.Pure.Tape.Cursor

#print axioms PNP.Pure.Tape.Cursor.Match.extend
#print axioms PNP.Pure.Tape.Cursor.Match.forget
#print axioms PNP.Pure.Tape.Cursor.stop_at_edge
#print axioms PNP.Pure.Tape.Cursor.step_at_bit
#print axioms PNP.Pure.Tape.Cursor.seek_done
#print axioms PNP.Pure.Tape.Cursor.seek_failed
#print axioms PNP.Pure.Tape.Cursor.seek_aux
#print axioms PNP.Pure.Tape.Cursor.Checks.some
#print axioms PNP.Pure.Tape.Cursor.Valid.write_at
#print axioms PNP.Pure.Tape.Cursor.Checks.all
