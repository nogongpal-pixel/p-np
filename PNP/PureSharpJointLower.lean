import PNP.PureSharpBundle
import PNP.PureSharpOptimal

/-!
# Joint lower bound for literal saturation of all retained bits

A high input can turn on every output bit on its axis, and each
retained input can turn on its own output. Each selected axis thus
requires all n+1 of its inputs to lie in the connected component of
a single root, regardless of sharing between axes.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

variable {n r c : Nat} {axes : List (Fin 6)}

def Joint (axes : List (Fin 6)) (le : r ≤ n) (c : Nat) :=
  Bundle (fun p : Pin r => p.1 ∈ axes) (fun p x => shrink le x p) (raw n) c

theorem saturated_dark (le : r ≤ n) (p : Pin r) : shrink le (dark n) p = false := by
  have none : overflow r p.1 (dark n) = false :=
    overflow_off r _ _ (fun j => (dig_zero j.val).symm) (Nat.zero_le _)
  unfold shrink
  rw [none]
  rfl

theorem light_affects {V : Input (Pin n) → Bool} {a : Pin n}
    (off : V (dark n) = false) (on_ : V (lit a) = true) : Affects V a :=
  ⟨dark n,lit a,fun _ ne => (ite_eq_right ne).symm,
    fun e => Bool.false_ne_true (off.symm.trans (e.trans on_))⟩

theorem old_affects (le : r ≤ n) (d : Fin 6) (j : Fin (n+1)) (low : j.val ≤ r) :
    Affects (fun x => shrink le x (d,⟨j.val,Nat.lt_succ_of_le low⟩)) (d,j) := by
  refine light_affects (saturated_dark le _) ?_
  exact (or_bit _ _).mp (.inl (ite_eq_left rfl))

theorem high_affects (le : r ≤ n) (d : Fin 6) (j : Fin (n+1)) (high : r < j.val)
    (i : Fin (r+1)) : Affects (fun x => shrink le x (d,i)) (d,j) := by
  refine light_affects (saturated_dark le _) ?_
  have set : overflow r d (lit (d,j)) = true :=
    (any_iff _ _).mpr ⟨j,positions_all _ _,(ite_eq_left high).trans (ite_eq_left rfl)⟩
  exact (or_bit _ _).mp (.inr set)

theorem blocks {l : List (Pin n)} (unique : axes.Nodup)
    (all : ∀ d ∈ axes, ∀ j : Fin (n+1), (d,j) ∈ l) :
    axes.length * (n+1) ≤ l.length := by
  induction axes generalizing l with
  | nil => exact Nat.le_trans (Nat.le_of_eq (Nat.zero_mul _)) (Nat.zero_le _)
  | cons d tail ih =>
    obtain ⟨fresh,rest⟩ := List.pairwise_cons.mp unique
    obtain ⟨u,len,kept⟩ := strip (fun j : Fin (n+1) => (d,j))
      (fun _ _ eq => congrArg Prod.snd eq) (all _ (.head _))
    have bound := ih (l := u) rest (fun e mem j =>
      kept _ (all _ (.tail _ mem) j)
        (fun _ eq => fresh _ mem (congrArg Prod.fst eq)))
    change (tail.length+1)*(n+1) ≤ l.length
    rw [Nat.succ_mul,← len,Nat.add_comm (n+1)]
    exact Nat.add_le_add_right bound _

theorem joint_lower (lt : r < n) (unique : axes.Nodup)
    (build : Joint axes (Nat.le_of_lt lt) c) : axes.length*n ≤ c := by
  let hi : Fin (n+1) := ⟨n,Nat.lt_succ_self _⟩
  let root := fun d : Fin 6 => (d,hi)
  obtain ⟨l,bound,one⟩ := input_links (root timeAxis) build
  obtain ⟨u,len,all⟩ := tied_list l (axes.map root)
  have used : ∀ d ∈ axes, ∀ j : Fin (n+1), (d,j) ∈ u := by
    intro d mem j
    apply all
    intro h links low
    have off := low _ (mapped_mem root mem)
    have same := one h links
    if small : j.val ≤ r then
      exact (same _ mem _ _ (old_affects _ d j small) (high_affects _ d hi lt _)).trans off
    else
      let zero : Fin (r+1) := ⟨0,Nat.zero_lt_succ _⟩
      exact (same (d,zero) mem _ _ (high_affects _ d j (Nat.lt_of_not_ge small) zero)
        (high_affects _ d hi lt zero)).trans off
  rw [mapped_length] at len
  have paid := Nat.le_trans (blocks unique used) (Nat.le_trans len (Nat.add_le_add_right bound _))
  rw [Nat.mul_succ] at paid
  exact Nat.le_of_not_lt fun below => Nat.not_le_of_lt (Nat.add_lt_add_right below _) paid

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.saturated_dark
#print axioms PNP.Pure.Tape.TraceBound.Sharp.light_affects
#print axioms PNP.Pure.Tape.TraceBound.Sharp.old_affects
#print axioms PNP.Pure.Tape.TraceBound.Sharp.high_affects
#print axioms PNP.Pure.Tape.TraceBound.Sharp.blocks
#print axioms PNP.Pure.Tape.TraceBound.Sharp.joint_lower
