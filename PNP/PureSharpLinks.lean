import PNP.PureSharpCount

/-!
# Counting input wires connected to a list of roots

An edge imposes equality of two colors. Contracting one endpoint
onto the other removes the edge. One edge can therefore add at most
one new wire whose color is forced by the roots.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp

variable {W : Type}

def Linked (edges : List (W × W)) (h : W → Bool) :=
  ∀ edge, edge ∈ edges → h edge.1 = h edge.2

def Tied (edges : List (W × W)) (roots : List W) (x : W) :=
  ∀ h, Linked edges h → (∀ y ∈ roots, h y = false) → h x = false

theorem tied_list [DecidableEq W] (edges : List (W × W)) (roots : List W) :
    ∃ active : List W, active.length ≤ edges.length + roots.length ∧
      ∀ x, Tied edges roots x → x ∈ active := by
  generalize k : edges.length = n
  induction n generalizing edges roots with
  | zero =>
    cases edges
    case cons => exact Nat.noConfusion k
    refine ⟨roots,Nat.le_of_eq (Nat.zero_add _).symm,?_⟩
    intro x forced
    cases Arity.either_mem x roots with
    | inl mem => exact mem
    | inr miss =>
      let h := fun y => if y = x then true else false
      have yes : h x = true := ite_eq_left rfl
      have no := forced h (fun _ mem => nomatch mem)
        (fun y mem => ite_eq_right (fun e : y = x => miss (e ▸ mem)))
      exact (Bool.false_ne_true (no.symm.trans yes)).elim
  | succ n ih =>
    cases edges
    case nil => exact Nat.noConfusion k
    rename_i e edges
    have len : edges.length = n := Nat.succ.inj k
    subst n
    let collapse := fun x : W => if x = e.2 then e.1 else x
    let ends := fun a : W × W => (collapse a.1,collapse a.2)
    have same : collapse e.1 = collapse e.2 := by
      unfold collapse
      rw [ite_eq_left (rfl : e.2 = e.2)]
      if eq : e.1 = e.2 then rw [ite_eq_left eq]
      else rw [ite_eq_right eq]
    obtain ⟨active,size,all⟩ := ih (edges.map ends) (roots.map collapse) (mapped_length _ _)
    rw [mapped_length] at size
    refine ⟨e.2 :: active,?_,?_⟩
    · change active.length + 1 ≤ edges.length + 1 + roots.length
      rw [Nat.succ_add]
      exact Nat.succ_le_succ size
    · intro x forced
      if eq : x = e.2 then
        subst x
        exact .head _
      else
        apply List.Mem.tail
        apply all
        intro h linked zero
        have pre : Linked (e :: edges) (fun y => h (collapse y)) := by
          intro a ha
          cases ha with
          | head => exact congrArg h same
          | tail _ mem => exact linked _ (mapped_mem ends mem)
        have low := forced _ pre (fun _ m => zero _ (mapped_mem collapse m))
        have drop : collapse x = x := ite_eq_right eq
        exact (congrArg h drop.symm).trans low

end PNP.Pure.Tape.TraceBound.Sharp

#print axioms PNP.Pure.Tape.TraceBound.Sharp.tied_list
