import PNP.PureClockedMachine

/-!
# Complete token trips

One successful trip marks the head, seeks the first token, consumes it,
returns to the mark, and applies one transition. Its cost is 1+d+1+d+1
when the distance is d. A final trip reaches the end after 1+d+1 steps.
-/

namespace PNP.Pure.Tape.Pad.Clocked

variable {Q Γ : Type} {M : Machine Q Γ} {n : Nat} {x : Word n}
  {v : Config Q Γ} {h l r m d t : Nat} {p : Nat → Bool}

def run (M : Machine Q Γ) (x : Word n) (m : Nat) :=
  march (machine M) (start (machine M) (token M) x m)

theorem outward (ok : Encodes (run M x m t) v seek h l r p) (le : h+d ≤ l) :
    Encodes (run M x m (t+d)) v seek (h+d) l r p :=
  Nat.rec (motive := fun k => h+k ≤ l → Encodes (run M x m (t+k)) v seek (h+k) l r p)
    (fun _ => ok)
    (fun _ ih hi => forward M (ih (Nat.le_of_succ_le hi)) hi) d le

theorem inward (ok : Encodes (run M x m t) v back (v.head+d) l r (mark v.head)) :
    Encodes (run M x m (t+d)) v back v.head l r (mark v.head) :=
  Nat.rec (motive := fun k => ∀ s,
    Encodes (run M x m s) v back (v.head+k) l r (mark v.head) →
    Encodes (run M x m (s+k)) v back v.head l r (mark v.head))
    (fun _ same => same)
    (fun k ih s pos =>
      have ne : v.head+k+1 ≠ v.head := Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_add_right _ _))
      have eq : s+1+k = s+k.succ := Nat.succ_add s k
      eq ▸ ih (s+1) (rewind M pos ne)) d t ok

theorem position {z : Config (Control Q) (Cell Γ)} {k : Phase} {j : Nat}
    (ok : Encodes z v k h l r p) (eq : h = j) : Encodes z v k j l r p :=
  ⟨ok.1,ok.2.1.trans eq,ok.2.2⟩

theorem arrive (ok : Encodes (run M x m t) v ready v.head l r dark)
    (dist : l = v.head+d) :
    Encodes (run M x m (t+1+d)) v seek l l r (mark v.head) :=
  position (outward (t := t+1) (stamp M ok) (Nat.le_of_eq dist.symm)) dist.symm

theorem trip (ok : Encodes (run M x m t) v ready v.head l r dark)
    (dist : l = v.head+d) (live : l < r) :
    Encodes (run M x m (t+1+d+1+d+1)) (M.step v) ready (M.step v).head (l+1) r dark :=
  have turned := charge M (arrive ok dist) live
  have origin := inward (t := t+1+d+1) (d := d) (position turned dist)
  have lt : v.head < l+1 :=
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq dist.symm))
  execute M origin lt

theorem last (ok : Encodes (run M x m t) v ready v.head r r dark)
    (dist : r = v.head+d) :
    (run M x m (t+1+d+1)).state = (v.state,done) :=
  (finish M (arrive ok dist)).1

theorem settled {s : Nat} {q : Q} (ok : (run M x m t).state = (q,done)) (le : t ≤ s) :
    (run M x m s).state = (q,done) :=
  Nat.le.rec (motive := fun i _ => (run M x m i).state = (q,done)) ok
    (fun {i} _ same =>
      let z := run M x m i
      congrArg Instruction.next (congrArg (fun a => tick M a (z.cells z.head)) same)) le

def allowance (r : Nat) := 1+r+1+r+1

theorem cost {b : Nat} (base : t ≤ b) (gap : d ≤ r) :
    t+1+d+1+d+1 ≤ b+allowance r :=
  have first : t+1+d ≤ b+(1+r) :=
    Nat.le_trans (Nat.add_le_add (Nat.succ_le_succ base) gap)
      (Nat.le_of_eq (Nat.add_assoc b 1 r))
  have both : t+1+d+1+d ≤ b+(1+r+1+r) :=
    Nat.le_trans (Nat.add_le_add (Nat.succ_le_succ first) gap)
      (Nat.le_of_eq (Nat.add_assoc b (1+r+1) r))
  Nat.succ_le_succ both

theorem distance (M : Machine Q Γ) (x : Word n) {k m : Nat} (le : k ≤ m) :
    ∃ d, n+k = (M.after x k).head+d ∧ d ≤ n+m :=
  have low := Nat.le_trans (M.drift x k) (Nat.le_add_left k n)
  (difference low).elim fun d eq =>
    ⟨d,eq,Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_trans (Nat.le_of_eq eq.symm) (Nat.add_le_add_left le n))⟩

/-- The simulated state, tape and position match the original machine after k
steps. No property of the original machine's halting flag is used. -/
theorem rounds (M : Machine Q Γ) (x : Word n) (m : Nat) :
    ∀ k, k ≤ m → ∃ t, t ≤ allowance (n+m)*k ∧
      Encodes (run M x m t) (M.after x k) ready (M.after x k).head (n+k) (n+m) dark
  | 0, _ => ⟨0,Nat.zero_le _,initial M x m⟩
  | k+1, le =>
    (rounds M x m k (Nat.le_of_succ_le le)).elim fun t ok =>
      (distance M x (Nat.le_of_succ_le le)).elim fun d gap =>
        ⟨t+1+d+1+d+1,cost ok.1 gap.2,trip ok.2 gap.1 (Nat.add_le_add_left le n)⟩

def timeout (n m : Nat) := allowance (n+m)*(m+1)

theorem result (M : Machine Q Γ) (x : Word n) (m : Nat) :
    (run M x m (timeout n m)).state = ((M.after x m).state,done) :=
  (rounds M x m m (Nat.le_refl m)).elim fun t ok =>
    (distance M x (Nat.le_refl m)).elim fun d gap =>
      have short : t+1+d+1 ≤ t+1+d+1+d+1 := Nat.le_succ_of_le (Nat.le_add_right _ _)
      settled (last ok.2 gap.1) (Nat.le_trans short (cost ok.1 gap.2))

end PNP.Pure.Tape.Pad.Clocked

#print axioms PNP.Pure.Tape.Pad.Clocked.outward
#print axioms PNP.Pure.Tape.Pad.Clocked.inward
#print axioms PNP.Pure.Tape.Pad.Clocked.arrive
#print axioms PNP.Pure.Tape.Pad.Clocked.trip
#print axioms PNP.Pure.Tape.Pad.Clocked.last
#print axioms PNP.Pure.Tape.Pad.Clocked.settled
#print axioms PNP.Pure.Tape.Pad.Clocked.cost
#print axioms PNP.Pure.Tape.Pad.Clocked.distance
#print axioms PNP.Pure.Tape.Pad.Clocked.rounds
#print axioms PNP.Pure.Tape.Pad.Clocked.result
