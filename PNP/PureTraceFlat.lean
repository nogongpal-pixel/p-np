import PNP.PureTraceNarrow
import PNP.PureBinaryDigits

/-!
# Flattening the six short coordinates

A word can have some unused final positions. Restricting a word
circuit to valid encodings introduces no gates.
-/

namespace PNP.Pure.Tape.TraceBound

open PNP.Pure.Tape.Universal

variable {Q Γ : Type} {m n r i k : Nat} {M : Machine Q Γ} {x : Word n}

def wire (r k : Nat) : Pin r :=
  let pair := readDigit r k
  if ha : pair.1 < 6 then
    if hj : pair.2 < r+1 then (⟨pair.1,ha⟩,⟨pair.2,hj⟩)
    else (⟨0,by decide⟩,⟨0,Nat.zero_lt_succ r⟩)
  else (⟨0,by decide⟩,⟨0,Nat.zero_lt_succ r⟩)

def flat (m : Nat) (v : Input (Pin r)) : Word m :=
  fun j => v (wire r j.val)

def digitWord (y : Word m) (r k : Nat) :=
  Binary.num (r+1) (fun j => Lift.stream y (Universal.put r k j))

def readRecord (M : Machine Q Γ) (x : Word n) (r : Nat) (y : Word m) :=
  let d := digitWord y r
  exactTable M x (d 0) (d 1) (d 2) (d 3) (d 4) (d 5)

theorem wire_at {j : Nat} (hk : k < 6) (hj : j < r+1) :
    wire r (Universal.put r k j) = (⟨k,hk⟩,⟨j,hj⟩) := by
  unfold wire
  rw [read_put _ (Nat.le_of_lt_succ hj)]
  dsimp only
  rw [dite_eq_left hk,dite_eq_left hj]

theorem flat_at (space : 6*(r+1) ≤ m) (v : Input (Pin r)) {j : Nat}
    (hk : k < 6) (hj : j < r+1) :
    Lift.stream (flat m v) (Universal.put r k j) = v (⟨k,hk⟩,⟨j,hj⟩) := by
  have inside := Nat.lt_of_lt_of_le (put_below hk (Nat.le_of_lt_succ hj)) space
  exact (Lift.in_word _ inside).trans (congrArg v (wire_at hk hj))

theorem digitWord_flat (space : 6*(r+1) ≤ m) (v : Input (Pin r))
    (hk : k < 6) (low : i ≤ top (r+1))
    (bits : ∀ j : Fin (r+1), v (⟨k,hk⟩,j) = dig i j.val) :
    digitWord (flat m v) r k = i := by
  have matchBits : digitWord (flat m v) r k = Binary.num (r+1) (dig i) :=
    Binary.num_eq.mpr fun j hj => (flat_at space v hk hj).trans (bits ⟨j,hj⟩)
  exact matchBits.trans (Binary.value_dig _ _ (top_iff.mp low))

theorem readRecord_flat (space : 6*(r+1) ≤ m) (tags : 5 ≤ top (r+1))
    (M : Machine Q Γ) (x : Word n) {tag t i a b w : Nat}
    (htag : tag < 6) (ht : t ≤ top (r+1)) (hi : i ≤ top (r+1))
    (ha : a ≤ top (r+1)) (hb : b ≤ top (r+1)) (hw : w ≤ top (r+1)) :
    readRecord M x r (flat m (address r tag t i a b w)) = exactTable M x tag t i a b w := by
  have inside := Nat.le_trans (Nat.le_of_lt_succ htag) tags
  have read := fun {k y : Nat} => digitWord_flat (k := k) (i := y) space (address r tag t i a b w)
  unfold readRecord
  dsimp only
  rw [read (k := 0) (by decide) inside (fun _ => rfl),
    read (k := 1) (by decide) ht (fun _ => rfl),
    read (k := 2) (by decide) hi (fun _ => rfl),
    read (k := 3) (by decide) ha (fun _ => rfl),
    read (k := 4) (by decide) hb (fun _ => rfl),
    read (k := 5) (by decide) hw (fun _ => rfl)]

theorem flatten_lower (space : 6*(r+1) ≤ m) (tags : 5 ≤ top (r+1))
    (hard : ∀ p : Program (Pin r), Compact M x p → n < p.size)
    (c : Program (Fin m)) (solves : Solves c (fun y => readRecord M x r y = true)) :
    n < c.size := by
  have run : Run (raw r) (fun v => output c (flat m v)) c.size :=
    Available.substitute c (fun j => Run.pin (raw r) (wire r j.val))
  obtain ⟨p,size,eval⟩ := run
  apply Nat.lt_of_lt_of_le _ size
  apply hard
  intro tag t i a b w ht ha hi hb hc hd
  exact (eval _).trans ((bool_agree (solves _).symm).trans
    (readRecord_flat space tags M x ht ha hi hb hc hd))

end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.wire_at
#print axioms PNP.Pure.Tape.TraceBound.flat_at
#print axioms PNP.Pure.Tape.TraceBound.digitWord_flat
#print axioms PNP.Pure.Tape.TraceBound.readRecord_flat
#print axioms PNP.Pure.Tape.TraceBound.flatten_lower
