import PNP.PureHostileSupport

/-!
# How the input and certificate share a gate budget

If all n input coordinates are essential for the projected language,
the number of retained certificate pins plus n is bounded by the
number of binary gates plus one. No upper bound on the original
certificate width is needed.
-/

namespace PNP.Pure.Arity

open Tape Hostile

variable {W : Type} {n q : Nat}

theorem remove_one {a : W} {l : List W} (h : a ∈ l) :
    ∃ t : List W, t.length+1 = l.length ∧ ∀ i ∈ l, a ≠ i → i ∈ t :=
  List.Mem.rec (a := a) (motive := fun l _ =>
      ∃ t : List W, t.length+1 = l.length ∧ ∀ i ∈ l, a ≠ i → i ∈ t)
    (fun tail => ⟨tail, rfl, fun
      | _, .head _, diff => False.elim (diff rfl)
      | _, .tail _ mem, _ => mem⟩)
    (fun b {_} _ ih => ih.elim fun t ht =>
      ⟨b::t, congrArg Nat.succ ht.1, fun
        | _, .head _, _ => .head _
        | i, .tail _ mem, ne => .tail _ (ht.2 i mem ne)⟩) h

theorem distinct_bound {l : List W} (unique : l.Nodup) :
    ∀ t : List W, (∀ i ∈ l, i ∈ t) → l.length ≤ t.length :=
  List.Pairwise.rec (motive := fun l _ =>
      ∀ t : List W, (∀ i ∈ l, i ∈ t) → l.length ≤ t.length)
    (fun _ _ => Nat.zero_le _)
    (fun different _ ih _ all =>
      (remove_one (all _ (.head _))).elim fun u hu =>
        Nat.le_trans (Nat.succ_le_succ (ih u (fun i hi =>
          hu.2 i (all i (.tail _ hi)) (different i hi)))) (Nat.le_of_eq hu.1)) unique

def AgreeOn (l : List W) (x y : Input W) := ∀ i ∈ l, x i = y i

def Split (n q : Nat) (l : List (Fin (n+q))) (A : List (Fin n)) (B : List (Fin q)) :=
  ∀ (x x' : Word n) (y y' : Word q), AgreeOn A x x' → AgreeOn B y y' →
    AgreeOn l (append x y) (append x' y')

theorem divide (n q : Nat) : ∀ l : List (Fin (n+q)), ∃ A B,
    A.length + B.length = l.length ∧ Split n q l A B
  | [] => ⟨[], [], rfl, fun _ _ _ _ _ _ _ mem => nomatch mem⟩
  | i::l => (divide n q l).elim fun A ha => ha.elim fun B hb =>
    (Nat.lt_or_ge i.val n).elim
      (fun lt =>
        let j : Fin n := ⟨i.val,lt⟩
        ⟨j::A, B, (Nat.succ_add _ _).trans (congrArg Nat.succ hb.1),
          fun x x' y y' a b => fun
          | _, .head _ => (append_left x y j).trans
              ((a j (.head _)).trans (append_left x' y' j).symm)
          | k, .tail _ mem => hb.2 x x' y y' (fun r h => a r (.tail _ h)) b k mem⟩)
      (fun ge => (difference ge).elim fun j eq =>
        have lt : j < q := Nat.lt_of_add_lt_add_left
          (Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) i.isLt)
        have idx : i = ⟨n+j,Nat.add_lt_add_left lt n⟩ := Fin.ext eq
        have get : ∀ (x : Word n) (y : Word q), append x y i = y ⟨j,lt⟩ :=
          fun x y => (congrArg (append x y) idx).trans (append_right x y j lt)
        ⟨A, ⟨j,lt⟩::B, congrArg Nat.succ hb.1,
          fun x x' y y' a b => fun
          | _, .head _ => (get x y).trans ((b _ (.head _)).trans (get x' y').symm)
          | k, .tail _ mem => hb.2 x x' y y' a (fun r h => b r (.tail _ h)) k mem⟩)

theorem either_mem [DecidableEq W] (i : W) : ∀ l : List W, i ∈ l ∨ i ∉ l
  | [] => .inr fun h => nomatch h
  | j::l =>
    match decEq i j with
    | isTrue eq => .inl (eq ▸ (List.Mem.head l))
    | isFalse ne =>
      (either_mem i l).elim (fun old => .inl (.tail _ old)) fun absent =>
        .inr fun
        | .head _ => ne rfl
        | .tail _ old => absent old

theorem unique_subset : ∀ l : List (Fin q),
    ∃ t : List (Fin q), t.Nodup ∧ t.length ≤ l.length ∧ ∀ i ∈ l, i ∈ t
  | [] => ⟨[], .nil, Nat.le_refl _, fun _ h => nomatch h⟩
  | i::l => (unique_subset l).elim fun t ht =>
    (either_mem i t).elim (fun hit =>
      ⟨t, ht.1, Nat.le_succ_of_le ht.2.1, fun
        | _, .head _ => hit
        | j, .tail _ mem => ht.2.2 j mem⟩)
    fun hit =>
      ⟨i::t, .cons (fun _ mem eq => hit (eq ▸ mem)) ht.1,
        Nat.succ_le_succ ht.2.1, fun
        | _, .head _ => .head _
        | j, .tail _ mem => .tail _ (ht.2.2 j mem)⟩

def FullArity (f : Word n → Prop) :=
  ∀ i : Fin n, ∃ x y : Word n, (∀ j, i ≠ j → x j = y j) ∧ ¬(f x ↔ f y)

def WitnessSupport (n q : Nat) (p : Program (Fin (n+q))) (B : List (Fin q)) :=
  ∀ (x : Word n) (y z : Word q), AgreeOn B y z →
    output p (append x y) = output p (append x z)

variable {f : Word n → Prop} {p : Program (Fin (n+q))}
variable {l : List (Fin (n+q))} {A : List (Fin n)} {B : List (Fin q)}

theorem all_required (spec : Checks p f) (essential : FullArity f)
    (fixed : Determines p l) (pins : Split n q l A B) (i : Fin n) : i ∈ A :=
  (either_mem i A).elim id fun mem =>
    (essential i).elim fun x hx => hx.elim fun x' diff =>
      have same : AgreeOn A x x' :=
        fun j hj => diff.1 j (fun eq => mem (eq ▸ hj))
      have forms : ∀ y : Word q,
          output p (append x y) = output p (append x' y) :=
        fun y => fixed _ _ (pins x x' y y same (fun _ _ => rfl))
      False.elim <| diff.2 <| (spec x).trans <| Iff.trans
        ⟨fun yes => yes.elim fun y hy => ⟨y, (forms y).symm.trans hy⟩,
         fun yes => yes.elim fun y hy => ⟨y, (forms y).trans hy⟩⟩ (spec x').symm

theorem width_budget {budget : Nat} (spec : Checks p f) (essential : FullArity f)
    (small : ∃ l : List (Fin (n+q)), l.length + p.negs ≤ budget ∧ Determines p l) :
    ∃ Y : List (Fin q), Y.Nodup ∧ Y.length ≤ q ∧ WitnessSupport n q p Y ∧
      n + Y.length + p.negs ≤ budget :=
  small.elim fun l hl =>
    (divide n q l).elim fun A ha => ha.elim fun B hb =>
      (unique_subset B).elim fun Y hy =>
        have full : n ≤ A.length := Nat.le_trans (Nat.le_of_eq (positions_length n).symm)
          (distinct_bound (positions_unique n) A
            (fun i _ => all_required spec essential hl.2 hb.2 i))
        have cap : Y.length ≤ q :=
          Nat.le_trans (distinct_bound hy.1 (positions q) (fun i _ => positions_all q i))
            (Nat.le_of_eq (positions_length q))
        have cells : n+Y.length ≤ l.length :=
          Nat.le_trans (Nat.add_le_add full hy.2.1) (Nat.le_of_eq hb.1)
        ⟨Y, hy.1, cap, fun x y z eq =>
          hl.2 _ _ (hb.2 x x y z (fun _ _ => rfl) (fun j mem => eq j (hy.2.2 j mem))),
          Nat.le_trans (Nat.add_le_add_right cells _) hl.1⟩

theorem width_bound (spec : Checks p f) (essential : FullArity f) :
    ∃ Y : List (Fin q), Y.Nodup ∧ Y.length ≤ q ∧ WitnessSupport n q p Y ∧
      n + Y.length + p.negs ≤ p.size + 1 :=
  width_budget spec essential (arity_bound p)

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.remove_one
#print axioms PNP.Pure.Arity.distinct_bound
#print axioms PNP.Pure.Arity.divide
#print axioms PNP.Pure.Arity.either_mem
#print axioms PNP.Pure.Arity.unique_subset
#print axioms PNP.Pure.Arity.all_required
#print axioms PNP.Pure.Arity.width_budget
#print axioms PNP.Pure.Arity.width_bound
