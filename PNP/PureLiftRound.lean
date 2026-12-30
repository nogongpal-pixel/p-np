import PNP.PureLiftLaunch
import PNP.PureLiftTail

/-!
# One complete pair costs at most a linear function of the input length

The low and high invalid labels terminate immediately. A legal label
writes exactly one bit and leaves the next interval ready.
-/

namespace PNP.Pure.Tape.Lift

variable {Q Γ : Type} (M : Machine Q Γ)
variable {n r i h d : Nat} {a : Nat → Cell Γ} {u : Stream}

def oneCost (n : Nat) := scanTime n + (n+3)

theorem scan_le {r n : Nat} (le : r ≤ n) : scanTime r ≤ scanTime n :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.succ_le_succ le) _) _

theorem scan_cap {r n : Nat} (le : r ≤ n) : scanTime r ≤ oneCost n :=
  Nat.le_trans (scan_le le) (Nat.le_add_right _ _)

theorem motion_cap (le : r+3 ≤ n) : scanTime (r+3) + (r.pred+3) ≤ oneCost n :=
  Nat.add_le_add (scan_le le) (Nat.add_le_add_right
    (Nat.le_trans (Nat.pred_le _) (Nat.le_trans (Nat.le_add_right _ _) le)) _)

def Continue (n i r : Nat) (u : Stream) (a : Nat → Cell Γ) :=
  ∃ b, Goes (machine M) .read (3*i) a .read (3*(i+1)) b (oneCost n) ∧
       Work M (emitted n u) (i+1) b ∧ Zone u b (3*(i+1)) r clearFace

theorem round_step (w : Work M (emitted n u) i a)
    (zone : Zone u a (3*i) (r+3) clearFace)
    (room : 3*i+3 ≤ r) (size : r+3 ≤ n) (index : minus n (3*(i+1)) = r) :
    (valid (tag u (3*i)) = true ∧ Continue M n i r u a) ∨
    (valid (tag u (3*i)) = false ∧
      Stops (machine M) .read (3*i) a (high (tag u (3*i))) (oneCost n)) := by
  obtain ⟨b, path, tail, keep⟩ := scan_pair M zone room
  cases eq : valid (tag u (3*i)) with
  | false =>
    have next : dispatch (Q := Q) (tag u (3*i)) (u r) = .answer (high (tag u (3*i))) :=
      ite_eq_right (Bool.eq_false_iff.mp eq)
    have route : Goes (machine M) .read (3*i) a (.answer (high (tag u (3*i))))
        r.pred b (scanTime (r+3)) := next ▸ path
    exact .inr ⟨rfl, _, _, _, route.weaken (scan_cap size), rfl, rfl⟩
  | true =>
    let bit := emitted n u i
    have next : dispatch (Q := Q) (tag u (3*i)) (u r) = .returning bit :=
      (ite_eq_left eq).trans (congrArg State.returning
        (congrArg (select (tag u (3*i))) (congrArg u index.symm)))
    have route : Goes (machine M) .read (3*i) a (.returning bit)
        r.pred b (scanTime (r+3)) := next ▸ path
    have back := (rewind M bit tail room).follow (store_bit M bit tail)
    exact .inl ⟨rfl, _, (route.follow back).weaken (motion_cap size),
      w.advance keep, restored M bit tail room⟩

theorem round (w : Work M (emitted n u) i a)
    (zone : Zone u a (3*i) (edge i (h+1) d) clearFace)
    (total : n = 6*(i+(h+1))+d) :
    (valid (tag u (3*i)) = true ∧ Continue M n i (edge (i+1) h d) u a) ∨
    (valid (tag u (3*i)) = false ∧
      Stops (machine M) .read (3*i) a (high (tag u (3*i))) (oneCost n)) :=
  have totalNext : n = 6*(i+1+h)+d :=
    total.trans (congrArg (fun j => 6*j+d) (Nat.succ_add i h).symm)
  round_step M w (edge_next i h d ▸ zone) (edge_lower (i+1) h d)
    (Nat.le_trans (Nat.le_of_eq (edge_next i h d).symm) (edge_upper total))
    (right_position totalNext)

theorem short
    (zone : Zone u a (3*i) (edge i 0 d) clearFace)
    (total : n = 6*i+d) (pos : 0 < d) (shorter : d < 6) :
    Stops (machine M) .read (3*i) a false (oneCost n) := by
  obtain ⟨j,b,path⟩ := short_tail M (d := d) zone pos shorter
  have le : edge i 0 d ≤ n := edge_upper (i := i) (h := 0) total
  exact ⟨_,j,b,path.weaken (scan_cap le),rfl,rfl⟩

end PNP.Pure.Tape.Lift

#print axioms PNP.Pure.Tape.Lift.round_step
#print axioms PNP.Pure.Tape.Lift.round
#print axioms PNP.Pure.Tape.Lift.short
