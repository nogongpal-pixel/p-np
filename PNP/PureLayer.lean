import PNP.PureCounting
import PNP.PureRails

/-!
# Fixed weight layers

A list contains each wire exactly once. Clearing a selected wire is free
in a monotone circuit. At weight t, the threshold at t on the remaining
wires gives the complement of the selected bit, even at t = 0.
-/

namespace PNP.Pure

variable {W : Type}

structure Index (W : Type) where
  items : List W
  unique : items.Nodup
  all : ∀ i, i ∈ items

def weight (l : List W) (x : Input W) := count x l

theorem add_eq {a b c d : Nat} (f : a = b) (g : c = d) : a+c = b+d :=
  congr (congrArg Nat.add f) g

theorem weight_eq (l : List W) {x y : Input W} (h : ∀ i ∈ l, x i = y i) :
    weight l x = weight l y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact add_eq (ih fun j hj => h j (.tail i hj))
      (congrArg bit (h i (.head _)))

def cutCost (n : Nat) := countCost n 0

theorem weight_cut (l : List W) (t : Nat) :
    Fits (cutCost l.length) (fun x => atLeast t (weight l x)) :=
  (Real.threshold (k := 0) (e := fun x => x) l (fun i x => x i)
    (fun i _ => Real.pin _ i) t).fits

variable [DecidableEq W]

def clear (i : W) (x : Input W) : Input W := fun j => if j = i then false else x j

theorem clear_here (i : W) (x : Input W) : clear i x i = false :=
  ite_eq_left rfl

theorem clear_other {i j : W} (x : Input W) (diff : j ≠ i) : clear i x j = x j :=
  ite_eq_right diff

theorem clear_free (i j : W) : Test 0 (fun x => clear i x j = true) :=
  match decEq j i with
  | .isTrue h => (Test.lit false).agree fun x =>
    have eq : clear i x j = false := ite_eq_left h
    ⟨fun yes => eq.trans yes, fun yes => eq.symm.trans yes⟩
  | .isFalse h => (Test.pin j).agree fun x =>
    have eq := clear_other x h
    ⟨fun yes => eq.trans yes, fun yes => eq.symm.trans yes⟩

theorem clear_sub (i : W) (x : Input W) : Sub (clear i x) x :=
  fun j yes => match decEq j i with
  | .isTrue h => False.elim (Bool.noConfusion
      (((show clear i x j = false from ite_eq_left h).symm).trans yes))
  | .isFalse h => (clear_other x h).symm.trans yes

theorem missing {i : W} {x : Input W} (off : x i = false) : Sub x (clear i x) :=
  fun j yes => match decEq j i with
  | .isTrue h =>
    have no := (congrArg x h).trans off
    False.elim (Bool.noConfusion (no.symm.trans yes))
  | .isFalse h => (clear_other x h).trans yes

theorem clear_count (l : List W) (x : Input W) (i : W) (nd : l.Nodup) (mem : i ∈ l) :
    weight l (clear i x) + bit (x i) = weight l x := by
  induction nd with
  | nil => exact nomatch mem
  | @cons j l diff nd ih =>
    cases mem with
    | head =>
      have tail : weight l (clear i x) = weight l x :=
        weight_eq l (fun k hk => clear_other x (fun h => diff k hk h.symm))
      have skip : weight (i::l) (clear i x) = weight l x :=
        add_eq tail (congrArg bit (clear_here i x))
      exact congrArg (fun z => z + bit (x i)) skip
    | tail _ h =>
      have same := clear_other x (diff i h)
      exact (Nat.add_right_comm (weight l (clear i x)) (bit (clear i x j)) (bit (x i))).trans
        (add_eq (ih h) (congrArg bit same))

theorem bit_complement (r t : Nat) (b : Bool) (eq : r + bit b = t) :
    atLeast t r = !b :=
  match b with
  | false => counted.mpr (Nat.le_of_eq eq.symm)
  | true => Bool.eq_false_iff.mpr fun h =>
    Nat.not_succ_le_self r (Nat.le_trans (Nat.le_of_eq eq) (counted.mp h))

theorem clear_size {s : Nat} {g : Input W → Bool} (h : Fits s g) (i : W) :
    Fits s (fun x => g (clear i x)) :=
  h.elim fun _ hg => ⟨_, hg.1, hg.2.rewire (clear i) (clear_free i)⟩

abbrev Layer (l : List W) (t : Nat) := {x : Input W // weight l x = t}

def unpack (l : List W) (t : Nat) (x : Layer l t) := x.val

theorem complement (D : Index W) (t : Nat) (i : W) :
    Real (unpack D.items t) (fun x => !(x.val i)) (cutCost D.items.length) :=
  ⟨_, clear_size (weight_cut D.items t) i, fun x =>
    bit_complement _ _ _ ((clear_count D.items x.val i D.unique (D.all i)).trans x.property)⟩

def layerCost (n s : Nat) := 2*s + cutCost n*n

/-- A conventional shared program has a polynomial monotone representative on
    each layer. The representative may depend on the layer. -/
theorem on_layer (D : Index W) (p : Program W) (t : Nat) :
    ∃ g, Fits (layerCost D.items.length p.size) g ∧
      ∀ x, weight D.items x = t → g x = output p x :=
  (simulate_on p D.items D.all (unpack D.items t) (complement D t)).elim
    fun g h => ⟨g, h.1, fun x hx => h.2 ⟨x, hx⟩⟩

end PNP.Pure

#print axioms PNP.Pure.clear_count
#print axioms PNP.Pure.complement
#print axioms PNP.Pure.on_layer
