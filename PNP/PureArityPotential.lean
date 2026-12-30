import PNP.PureArityInputs

/-!
# An integer potential for existential tests

A supporting list of r certificate coordinates needs just 2^r
assignments. Sum the inversion ranks at these assignments. Each summand
is increasing along a rising chain. At every drop of the projected
predicate, at least one summand strictly increases.
-/

namespace PNP.Pure.Arity

open Tape Hostile Vote

variable {W I : Type} {n q k : Nat}

def writeBit (i : Fin q) (b : Bool) (y : Word q) : Word q :=
  fun j => if j = i then b else y j

def configurations : List (Fin q) → Batch (Fin q) :=
  List.foldr (fun i l => l.map (writeBit i false) ++ l.map (writeBit i true))
    [fun _ => false]

theorem configuration_count : ∀ Y : List (Fin q), (configurations Y).length = 2^Y.length
  | [] => rfl
  | _::Y =>
    have one := configuration_count Y
    (append_size _ _).trans <|
      (add_eq ((mapped_length _ _).trans one) ((mapped_length _ _).trans one)).trans
        (Nat.mul_two _).symm

theorem configuration_mem (i : Fin q) (b : Bool) {Y : List (Fin q)} {z : Word q}
    (mem : z ∈ configurations Y) : writeBit i b z ∈ configurations (i::Y) :=
  match b with
  | false => List.mem_append_left _ (mapped_mem _ mem)
  | true => List.mem_append_right _ (mapped_mem _ mem)

theorem representative (y : Word q) : ∀ Y : List (Fin q),
    ∃ z ∈ configurations Y, AgreeOn Y z y
  | [] => ⟨_, .head _, fun _ h => nomatch h⟩
  | i::Y => (representative y Y).elim fun z hz =>
    ⟨writeBit i (y i) z, configuration_mem i (y i) hz.1,
      fun j hj =>
        match decEq j i with
        | isTrue eq => (ite_eq_left eq).trans (congrArg y eq.symm)
        | isFalse ne => (ite_eq_right ne).trans (hz.2 j
            (match hj with
             | .head _ => False.elim (ne rfl)
             | .tail _ mem => mem))⟩

theorem sum_le {u v : I → Nat} (h : ∀ i, u i ≤ v i) :
    ∀ l : List I, Vote.mass u l ≤ Vote.mass v l
  | [] => Nat.le_refl _
  | i::l => Nat.add_le_add (sum_le h l) (h i)

theorem sum_lt {u v : I → Nat} (h : ∀ i, u i ≤ v i) (i : I) (lt : u i < v i) :
    ∀ l : List I, i ∈ l → Vote.mass u l < Vote.mass v l
  | _, .head tail => Nat.add_lt_add_of_le_of_lt (sum_le h tail) lt
  | _, .tail j mem => Nat.add_lt_add_of_lt_of_le (sum_lt h i lt _ mem) (h j)

theorem sum_room {u : I → Nat} (h : ∀ i, u i < k) :
    ∀ l : List I, Vote.mass u l + l.length ≤ k*l.length
  | [] => Nat.le_refl _
  | i::l =>
    Nat.le_trans (Nat.le_of_eq (sum_grid (Vote.mass u l) (u i) l.length 1))
      (Nat.add_le_add (sum_room h l) (h i))

theorem strict_rank (p : Program W) {x y : Input W} (le : Sub x y)
    (yes : output p x = true) (no : ¬output p y = true) :
    rank p x < rank p y :=
  have good : cut p (rank p x) false x := .inr ⟨Nat.le_refl _, .inr yes⟩
  ((Pure.compare p _ false).increasing le good).elim id fun tie =>
    tie.2.elim (fun bad => nomatch bad) (fun hit => False.elim (no hit))

theorem sub_blocks (a x : Word n) (b y : Word q) :
    Sub (append a b) (append x y) ↔ Sub a x ∧ Sub b y :=
  ⟨fun up =>
    ⟨fun i hi => (append_left x y i).symm.trans
      (up _ ((append_left a b i).trans hi)),
     fun j hj => (append_right x y j.val j.isLt).symm.trans
      (up _ ((append_right a b j.val j.isLt).trans hj))⟩,
   fun h i hi => (Nat.lt_or_ge i.val n).elim
    (fun lt => (append_left x y ⟨i.val,lt⟩).trans
      (h.1 ⟨i.val,lt⟩ ((append_left a b _).symm.trans hi)))
    (fun ge => (difference ge).elim fun j eq =>
      have lt : j < q := Nat.lt_of_add_lt_add_left
        (Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) i.isLt)
      have idx : i = ⟨n+j,Nat.add_lt_add_left lt n⟩ := Fin.ext eq
      have val : ∀ (u : Word n) (v : Word q), append u v i = v ⟨j,lt⟩ :=
        fun u v => (congrArg (append u v) idx).trans (append_right u v j lt)
      (val x y).trans (h.2 ⟨j,lt⟩ ((val a b).symm.trans hi)))⟩

theorem same_suffix {x x' : Word n} (le : Sub x x') (y : Word q) :
    Sub (append x y) (append x' y) :=
  (sub_blocks _ _ _ _).mpr ⟨le, fun _ hit => hit⟩

def Pays (f : Word n → Prop) (ρ : Word n → Nat) :=
  ∀ x y, Sub x y → ρ x ≤ ρ y ∧ (f x → ¬f y → ρ x < ρ y)

def potential (p : Program (Fin (n+q))) (Y : List (Fin q)) (x : Word n) :=
  Vote.mass (fun y => rank p (append x y)) (configurations Y)

variable {f : Word n → Prop} {p : Program (Fin (n+q))} {Y : List (Fin q)}

theorem potential_pays (spec : Checks p f) (support : WitnessSupport n q p Y) :
    Pays f (potential p Y) :=
  fun a b up =>
    have mono : ∀ y : Word q, rank p (append a y) ≤ rank p (append b y) :=
      fun y => rank_increasing p (same_suffix up y)
    ⟨sum_le mono _, fun yes no =>
      ((spec a).mp yes).elim fun y hy =>
        (representative y Y).elim fun z hz =>
          have accepted : output p (append a z) = true :=
            (support a z y hz.2).trans hy
          have rejected : ¬output p (append b z) = true :=
            fun hit => no ((spec b).mpr ⟨z,hit⟩)
          sum_lt mono z (strict_rank p (same_suffix up z) accepted rejected) _ hz.1⟩

theorem capped (p : Program (Fin (n+q))) (Y : List (Fin q)) (x : Word n) :
    potential p Y x + 2^Y.length ≤ 2^(Y.length+p.negs) :=
  have count := configuration_count Y
  have raw := sum_room (fun y => rank_bound p (append x y)) (configurations Y)
  have eq : 2^p.negs * (configurations Y).length = 2^(Y.length+p.negs) :=
    (Nat.mul_comm _ _).trans <| (times count rfl).trans (powers _ _ _)
  Nat.le_trans (Nat.le_of_eq (add_eq rfl count.symm)) <|
    Nat.le_trans raw (Nat.le_of_eq eq)

theorem potential_exists (spec : Checks p f) (essential : FullArity f) :
    ∃ (Y : List (Fin q)) (ρ : Word n → Nat),
      Y.Nodup ∧ Y.length ≤ q ∧ WitnessSupport n q p Y ∧
      n + Y.length + p.negs ≤ p.size+1 ∧ Pays f ρ ∧
      ∀ x, ρ x + 2^Y.length ≤ 2^(Y.length+p.negs) :=
  (width_bound spec essential).elim fun B hb =>
    ⟨B, potential p B, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
      potential_pays spec hb.2.2.1, capped p B⟩

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.configuration_count
#print axioms PNP.Pure.Arity.configuration_mem
#print axioms PNP.Pure.Arity.representative
#print axioms PNP.Pure.Arity.sum_le
#print axioms PNP.Pure.Arity.sum_lt
#print axioms PNP.Pure.Arity.sum_room
#print axioms PNP.Pure.Arity.strict_rank
#print axioms PNP.Pure.Arity.sub_blocks
#print axioms PNP.Pure.Arity.same_suffix
#print axioms PNP.Pure.Arity.potential_pays
#print axioms PNP.Pure.Arity.capped
#print axioms PNP.Pure.Arity.potential_exists
