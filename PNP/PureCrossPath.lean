import PNP.PureVerifier

/-!
# A crossing sequence for an actual one-tape run

At cut c, cells i < c are on the left. Each move to the opposite side
records the new state. A stationary move, including a left move at zero,
records nothing. The start and end of each finite run are explicit.
-/

namespace PNP.Pure.Tape.Cross

variable {Q Γ : Type} {n c i j : Nat}

def side (c i : Nat) : Bool := if i < c then true else false

def gate (c : Nat) (b : Bool) := if b then c else c.pred

def edge (i j : Nat) := if i < j then j else i

def mix (c : Nat) (x y : Word n) : Word n :=
  fun i => if i.val < c then x i else y i

def finish (M : Machine Q Γ) : Nat → Config Q Γ → Config Q Γ
  | 0, A => A
  | t+1, A => finish M t (M.step A)

def route (M : Machine Q Γ) (c : Nat) : Nat → Config Q Γ → List Q
  | 0, _ => []
  | t+1, A =>
    let A' := M.step A
    let tail := route M c t A'
    if side c A.head = side c A'.head then tail else A'.state :: tail

def trace (M : Machine Q Γ) (x : Word n) (c t : Nat) : List Q :=
  route M c t (M.load x)

theorem side_left (h : i < c) : side c i = true := ite_eq_left h

theorem side_right (h : c ≤ i) : side c i = false := ite_eq_right (Nat.not_lt_of_ge h)

theorem reverse_le (i : Nat) (d : Move) : i ≤ advance i d + 1 :=
  match d with
  | .left => match i with
    | 0 => Nat.zero_le _
    | _+1 => Nat.le_refl _
  | .stay => Nat.le_succ _
  | .right => Nat.le_succ_of_le (Nat.le_succ _)

/-- The cut crossed by a move and the landing cell are both forced. -/
theorem shape (up : j ≤ i+1) (down : i ≤ j+1) (h : side c i ≠ side c j) :
    j = gate c (side c i) ∧ edge i j = c :=
  (Nat.lt_or_ge i c).elim
    (fun li => (Nat.lt_or_ge j c).elim
      (fun lj => False.elim (h ((side_left li).trans (side_left lj).symm)))
      (fun rj =>
        have here : j = c := Nat.le_antisymm (Nat.le_trans up li) rj
        ⟨here.trans (congrArg (gate c) (side_left li)).symm,
          (ite_eq_left (Nat.lt_of_lt_of_le li rj)).trans here⟩))
    (fun ri => (Nat.lt_or_ge j c).elim
      (fun lj =>
        have here : j+1 = c := Nat.le_antisymm lj (Nat.le_trans ri down)
        have top : i = c := Nat.le_antisymm (Nat.le_trans down lj) ri
        ⟨(congrArg Nat.pred here).trans (congrArg (gate c) (side_right ri)).symm,
          (ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_lt lj) ri))).trans top⟩)
      (fun rj => False.elim (h ((side_right ri).trans (side_right rj).symm))))

theorem movement (M : Machine Q Γ) (A : Config Q Γ)
    (h : side c A.head ≠ side c (M.step A).head) :
    (M.step A).head = gate c (side c A.head) ∧ edge A.head (M.step A).head = c :=
  shape (advance_le A.head (M.rule A.state (A.cells A.head)).move)
    (reverse_le A.head (M.rule A.state (A.cells A.head)).move) h

theorem finish_succ (M : Machine Q Γ) (t : Nat) :
    ∀ A, finish M (t+1) A = M.step (finish M t A) :=
  Nat.rec (motive := fun k => ∀ A, finish M (k+1) A = M.step (finish M k A))
    (fun _ => rfl) (fun _ ih A => ih (M.step A)) t

theorem finish_load (M : Machine Q Γ) (x : Word n) :
    ∀ t, finish M t (M.load x) = M.after x t
  | 0 => rfl
  | t+1 => (finish_succ M t (M.load x)).trans (congrArg M.step (finish_load M x t))

end PNP.Pure.Tape.Cross

#print axioms PNP.Pure.Tape.Cross.side_left
#print axioms PNP.Pure.Tape.Cross.side_right
#print axioms PNP.Pure.Tape.Cross.reverse_le
#print axioms PNP.Pure.Tape.Cross.shape
#print axioms PNP.Pure.Tape.Cross.movement
#print axioms PNP.Pure.Tape.Cross.finish_succ
#print axioms PNP.Pure.Tape.Cross.finish_load
