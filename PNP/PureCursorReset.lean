import PNP.PureCursorLogic

/-!
# Sequencing, input bits and resetting one position

For an auxiliary register k the reset restores all earlier
registers and has a uniform bound independent of the starting value.
-/

namespace PNP.Pure.Tape.Cursor

variable {n k i j t a : Nat} {c d : Cmd} {x : Word n} {s u v e : Store} {b f : Bool}

def say (a : Bool) : Cmd := .test 0 (fun _ _ => a)

def afterCmd (c d : Cmd) : Cmd := .branch c d d

theorem spoken (x : Word n) (s : Store) (a : Bool) : Takes x (say a) s s a 1 :=
  ⟨_,Nat.le_refl _,.test ..⟩

theorem Takes.after (h : Takes x c s u b t) (g : Takes x d u v f a) :
    Takes x (afterCmd c d) s v f (t+a+1) := by
  cases b
  · exact h.branch g
  · exact h.branch g

theorem Takes.last (h : Takes x c s u true t) :
    Takes x (.untilTrue c) s u true (t+1) :=
  h.elim fun _ r => ⟨_,Nat.succ_le_succ r.1,.done r.2⟩

theorem Takes.again (h : Takes x c s u false t)
    (g : Takes x (.untilTrue c) u v true a) :
    Takes x (.untilTrue c) s v true (t+a+1) :=
  h.elim fun _ r => g.elim fun _ s =>
    ⟨_,Nat.succ_le_succ (Nat.add_le_add r.1 s.1),.more r.2 s.2⟩

def atZero (i : Nat) : Cmd := .test i (fun z _ => z)

def edge (i : Nat) : Cmd := .test i (fun _ a => a.isNone)

def stepAndRetry (i : Nat) (d : Move) : Cmd :=
  afterCmd (.move i d) (say false)

theorem moved (x : Word n) (s : Store) (i : Nat) (d : Move) :
    Takes x (stepAndRetry i d) s (write s i (Heads.shift n (s i) d)) false 3 :=
  Takes.after (t := 1) (a := 1) (b := true) ⟨_,Nat.le_refl _,.move ..⟩ (spoken ..)

theorem Match.write_at (m : Match n k e s) (lim : j ≤ n) :
    Match n k e (write s k j) := by
  constructor
  · intro i
    by_cases eq : i = k
    · rw [eq,write_self]
      exact lim
    · rw [write_ne _ _ _ _ eq]
      exact m.bound i
  · intro i lt
    exact (write_ne _ _ _ _ (Nat.ne_of_lt lt)).trans (m.same _ lt)

def resetBody (k : Nat) : Cmd :=
  .branch (atZero k) (say true) (stepAndRetry k .left)

def reset (k : Nat) : Cmd := .untilTrue (resetBody k)

theorem reset_aux (x : Word n) (m : Match n k e s) (eq : s k = i) :
    ∃ u, Takes x (reset k) s u true (6*(i+1)) ∧ Match n k e u ∧ u k = 0 := by
  have chk : Takes x (atZero k) s s (s k == 0) 1 := ⟨1,Nat.le_refl _,.test ..⟩
  rw [eq] at chk
  induction i generalizing s with
  | zero =>
    have hit : Takes x (resetBody k) s s true 3 :=
      chk.branch (l := say true) (r := stepAndRetry k .left) (spoken ..)
    exact ⟨s,hit.last.grow (by decide),m,eq⟩
  | succ i ih =>
    have step : Takes x (resetBody k) s (write s k i) false 5 := by
      have move := moved x s k .left
      rw [eq] at move
      exact chk.branch (l := say true) (r := stepAndRetry k .left) move
    have bounded := m.bound k
    rw [eq] at bounded
    have m' := m.write_at (Nat.le_of_succ_le bounded)
    obtain ⟨u,run,post,zero⟩ := ih m' (write_self ..)
      (by
        have h : Takes x (atZero k) (write s k i) (write s k i)
            (write s k i k == 0) 1 := ⟨1,Nat.le_refl _,.test ..⟩
        rw [write_self] at h
        exact h)
    have time : 5+6*(i+1)+1 = 6*(i+1+1) := by
      rw [Nat.mul_succ 6 (i+1),Nat.add_comm 5, Nat.add_assoc]
    exact ⟨u,(step.again run).grow (Nat.le_of_eq time),post,zero⟩

theorem reset_ok (x : Word n) (m : Match n k e s) :
    ∃ u, Takes x (reset k) s u true (6*(n+1)) ∧ Match n k e u ∧ u k = 0 := by
  obtain ⟨u,h,p,z⟩ := reset_aux x m rfl
  exact ⟨u,h.grow (Nat.mul_le_mul_left _ (Nat.succ_le_succ (m.bound k))),p,z⟩

theorem edge_ok (x : Word n) (s : Store) (i : Nat) :
    Takes x (edge i) s s (Heads.look x (s i)).isNone 1 :=
  ⟨_,Nat.le_refl _,.test ..⟩

theorem edge_iff (x : Word n) (bound : i ≤ n) :
    i = n ↔ (Heads.look x i).isNone = true := by
  unfold Heads.look
  rcases Nat.lt_or_eq_of_le bound with h | h
  · rw [dite_eq_left h]
    exact ⟨fun eq => (Nat.ne_of_lt h eq).elim,fun h => nomatch h⟩
  · rw [h,dite_eq_right (Nat.lt_irrefl n)]
    exact ⟨fun _ => rfl,fun _ => rfl⟩

end PNP.Pure.Tape.Cursor

#print axioms PNP.Pure.Tape.Cursor.spoken
#print axioms PNP.Pure.Tape.Cursor.Takes.after
#print axioms PNP.Pure.Tape.Cursor.Takes.last
#print axioms PNP.Pure.Tape.Cursor.Takes.again
#print axioms PNP.Pure.Tape.Cursor.moved
#print axioms PNP.Pure.Tape.Cursor.Match.write_at
#print axioms PNP.Pure.Tape.Cursor.reset_aux
#print axioms PNP.Pure.Tape.Cursor.reset_ok
#print axioms PNP.Pure.Tape.Cursor.edge_ok
#print axioms PNP.Pure.Tape.Cursor.edge_iff
