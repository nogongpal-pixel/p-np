import PNP.PureUniform

/-!
# A rare shared certificate for a language recognized by a finite-state scan

Keep the positive rule fixed. It accepts an empty word, any word whose
first bit is true, and any word with an all-true tail. The very same
predicate checks the concatenation with certificates of arbitrary length.
For each positive input length, all but one certificate miss the same one
positive input. Agreement on almost all inputs cannot replace coverage.
-/

namespace PNP.Pure.Tape.Uniform

namespace Rare

variable {n m t : Nat} {x : Word n}

def Front (x : Word n) := ∀ i : Fin n, i.val = 0 → x i = true
def Tail (x : Word n) (t : Nat) := ∀ i : Fin n, t ≤ i.val → x i = true
def language : Family := fun _ x => Front x ∨ Tail x 1
def Full (y : Word m) := ∀ i, y i = true
def Universal (n : Nat) (y : Word m) :=
  ∀ x : Word n, language n x → language (n+m) (append x y)

abbrev State := Bool × Bool
abbrev Symbol := Option Bool

def tick (q : State) (a : Symbol) : Instruction State Symbol :=
  if q.1 then ⟨q,a,.stay⟩ else
    match a with
    | none => ⟨(true,true),a,.stay⟩
    | some b => if b = q.2 then ⟨(false,true),a,.right⟩
      else ⟨(true,b),a,.stay⟩

def machine : Machine State Symbol where
  states := cross Prod.mk Lift.bits Lift.bits
  symbols := [none, some false, some true]
  allStates q := cross_has Prod.mk (Lift.allBits q.1) (Lift.allBits q.2)
  allSymbols
    | none => .head _
    | some false => .tail _ (.head _)
    | some true => .tail _ (.tail _ (.head _))
  stateEq := inferInstance
  symbolEq := inferInstance
  start := (false,false)
  blank := none
  code := some
  distinct h := nomatch h
  nonblank _ h := nomatch h
  rule := tick
  accept := Prod.snd
  halted := Prod.fst
  absorbing _ h _ := ite_eq_left h

def Answer (x : Word n) (p : Prop) :=
  machine.halted (machine.after x (n+1)).state = true ∧
    (p ↔ machine.result x (n+1) = true)

def Live (x : Word n) (t : Nat) (b : Bool) :=
  let c := machine.after x t
  c.state = (false,b) ∧ c.head = t ∧ ∀ j, t ≤ j → c.cells j = (machine.load x).cells j

theorem rule {b : Bool} {a : Symbol} (h : Live x t b) (ha : (machine.load x).cells t = a) :
    machine.rule (machine.after x t).state
      ((machine.after x t).cells (machine.after x t).head) = tick (false,b) a :=
  congr (congrArg tick h.1)
    ((congrArg (machine.after x t).cells h.2.1).trans ((h.2.2 t (Nat.le_refl _)).trans ha))

theorem forward {b : Bool} (h : Live x t b) (e : (machine.load x).cells t = some b) :
    Live x (t+1) true :=
  have next : tick (false,b) (some b) = ⟨(false,true),some b,.right⟩ :=
    match b with | false | true => rfl
  have eq := (rule h e).trans next
  ⟨congrArg Instruction.next eq,congr (congrArg advance h.2.1) (congrArg Instruction.move eq),
   fun j le => (ite_eq_right (show j ≠ (machine.after x t).head from fun he =>
     Nat.not_lt_of_ge le (Nat.lt_succ_of_le (Nat.le_of_eq (he.trans h.2.1))))).trans
       (h.2.2 j (Nat.le_of_succ_le le))⟩

theorem stop {b : Bool} {p : Prop} (h : (machine.after x t).state = (true,b))
    (left : t ≤ n+1) (spec : p ↔ b = true) : Answer x p :=
  have eq := (machine.stable x (congrArg Prod.fst h) left).trans h
  ⟨congrArg Prod.fst eq, spec.trans (bit_congr (congrArg Prod.snd eq).symm)⟩

theorem check_digit (lt : t < n)
    (h : x ⟨t,lt⟩ = true) : Tail x t ↔ Tail x (t+1) :=
  ⟨fun all i l => all i (Nat.le_of_succ_le l),
   fun all i l => (Nat.lt_or_eq_of_le l).elim (all i)
      (fun e => (congrArg x (show i = ⟨t,lt⟩ from Fin.ext e.symm)).trans h)⟩

theorem scan (x : Word n) (d : Nat) :
    ∀ t, t + d = n → Live x t true → Answer x (Tail x t) :=
  Nat.rec (motive := fun k => ∀ t, t+k=n → Live x t true → Answer x (Tail x t))
    (fun t eq live =>
      have blank : (machine.load x).cells _ = none := dite_eq_right (Nat.not_lt_of_ge (Nat.le_of_eq eq.symm))
      stop (t := t+1) (b := true) (congrArg Instruction.next (rule live blank)) (Nat.succ_le_succ (Nat.le_of_eq eq))
        ⟨fun _ => rfl,fun _ i ge => False.elim (Nat.not_le_of_lt i.isLt
          (Nat.le_trans (Nat.le_of_eq eq.symm) ge))⟩)
    (fun k ih t eq live =>
      have lt : t < n := Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)) eq
      have cell : (machine.load x).cells t = some (x ⟨t,lt⟩) := dite_eq_left lt
      match h : x ⟨t,lt⟩ with
      | false => stop (t := t+1) (b := false)
          (congrArg Instruction.next (rule live (cell.trans (congrArg some h))))
          (Nat.le_succ_of_le lt)
          ⟨fun all => h.symm.trans (all _ (Nat.le_refl _)),fun bad => nomatch bad⟩
      | true =>
        have rest := ih (t+1) ((Nat.succ_add t k).trans eq)
          (forward live (cell.trans (congrArg some h)))
        ⟨rest.1,(check_digit lt h).trans rest.2⟩) d

theorem at_first (x : Word n) (pos : 0 < n) : Front x ↔ x ⟨0,pos⟩ = true :=
  ⟨fun f => f _ rfl,fun h i e =>
    (congrArg x (show i = ⟨0,pos⟩ from Fin.ext e)).trans h⟩

theorem correct (x : Word n) : Answer x (language n x) :=
  have live : Live x 0 false := ⟨rfl,rfl,fun _ _ => rfl⟩
  match n, x, live with
  | 0, x, start =>
      have blank : (machine.load x).cells 0 = none := rfl
      stop (t := 1) (b := true) (congrArg Instruction.next (rule start blank))
        (Nat.le_refl _) ⟨fun _ => rfl,fun _ => .inl fun i _ =>
          False.elim (Nat.not_lt_zero _ i.isLt)⟩
  | k+1, x, start =>
      have pos := Nat.zero_lt_succ k
      have cell : (machine.load x).cells 0 = some (x ⟨0,pos⟩) := rfl
      match h : x ⟨0,pos⟩ with
      | true => stop (t := 1) (b := true) (congrArg Instruction.next
          (rule start (cell.trans (congrArg some h)))) (Nat.zero_lt_succ _)
          ⟨fun _ => rfl,fun _ => .inl ((at_first x pos).mpr h)⟩
      | false =>
        have rest := scan x k 1 (Nat.one_add k) (forward start (cell.trans (congrArg some h)))
        ⟨rest.1, Iff.trans (b := Tail x 1)
          ⟨fun yes => yes.elim
            (fun e => False.elim (Bool.false_ne_true (h.symm.trans ((at_first x pos).mp e))))
            (fun e => e),Or.inr⟩ rest.2⟩

theorem in_p : InP language :=
  ⟨_,_,machine,_,Poly.variableN.add (.constant 1),fun _ => correct⟩

theorem increasing (n : Nat) : Increasing (language n) :=
  fun _ _ sub yes => yes.elim
    (fun f => .inl fun i e => sub i (f i e))
    (fun f => .inr fun i e => sub i (f i e))

theorem sound (x : Word n) (y : Word m) :
    language (n+m) (append x y) → language n x :=
  fun yes => yes.elim
    (fun h => .inl fun i e => (append_left x y i).symm.trans (h _ e))
    (fun h => .inr fun i e => (append_left x y i).symm.trans (h _ e))

theorem front_grow (pos : 0 < n) (y : Word m) (h : Front x) :
    Front (append x y) :=
  (at_first _ (Nat.lt_add_right m pos)).mpr
    ((append_left x y ⟨0,pos⟩).trans (h _ rfl))

theorem tail_grow {y : Word m} (h : Tail x 1) (all : Full y) :
    Tail (append x y) 1 :=
  fun i ge => (Nat.lt_or_ge i.val n).elim
    (fun lt => (append_left x y ⟨_,lt⟩).trans (h _ ge))
    (fun eq => (difference eq).elim fun j p =>
      have lt := Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_of_eq p.symm) i.isLt)
      (congrArg (append x y) (show i = ⟨n+j,Nat.add_lt_add_left lt n⟩ from Fin.ext p)).trans
        ((append_right x y j lt).trans (all _)))

theorem full_ok {y : Word m} (h : Full y) (n : Nat) : Universal n y :=
  fun _ yes => yes.elim
    (fun f => (Nat.lt_or_ge 0 n).elim (fun pos => .inl (front_grow pos _ f))
      (fun zero => .inr (tail_grow
        (fun i _ => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le i.isLt zero))) h)))
    (fun t => .inr (tail_grow t h))

theorem shared {q : Nat → Nat} (poly : Poly q) : Shared language :=
  ⟨_, q, in_p, poly, fun _ => sound,fun n => ⟨fun _ => true,full_ok (fun _ => rfl) n⟩⟩

def special (n : Nat) : Word n := fun i => decide (0 < i.val)

theorem special_iff (x : Word n) :
    Same x (special n) ↔ Tail x 1 ∧ (∀ i : Fin n, i.val = 0 → x i = false) :=
  ⟨fun eq => ⟨fun i hi => (eq i).trans ((truth _).mpr hi),
    fun i hi => (eq i).trans (Bool.eq_false_iff.mpr fun e =>
      Nat.lt_irrefl 0 (Nat.lt_of_lt_of_eq ((truth _).mp e) hi))⟩,
   fun bits i => (Nat.lt_or_ge 0 i.val).elim
    (fun lt => (bits.1 i lt).trans ((truth _).mpr lt).symm)
    (fun zero => (bits.2 i (Nat.eq_zero_of_le_zero zero)).trans
      (Bool.eq_false_iff.mpr fun e => Nat.not_lt_of_ge zero ((truth _).mp e)).symm)⟩

theorem tail_full {y : Word m} (pos : 0 < n) (h : Tail (append x y) 1) : Full y :=
  fun i => (append_right x y i.val i.isLt).symm.trans
    (h _ (Nat.le_trans pos (Nat.le_add_right n i.val)))

theorem no_head (pos : 0 < n) (eq : Same x (special n)) (y : Word m) :
    ¬ Front (append x y) :=
  fun h => Bool.false_ne_true (((special_iff x).mp eq).2 ⟨0,pos⟩ rfl |>.symm.trans
    ((append_left x y ⟨0,pos⟩).symm.trans (h _ rfl)))

theorem universal_iff (pos : 0 < n) (y : Word m) :
    Universal n y ↔ Full y :=
  ⟨fun good => (good (special n) (.inr ((special_iff _).mp (fun _ => rfl)).1)).elim
     (fun h => False.elim (no_head (x := special n) pos (fun _ => rfl) y h)) (tail_full pos),
   fun h => full_ok h n⟩

theorem miss_iff (pos : 0 < n) {y : Word m} (bad : ¬Full y) (x : Word n) :
    (language n x ∧ ¬language (n+m) (append x y)) ↔ Same x (special n) :=
  ⟨fun miss =>
    have no : ¬Front x := fun h => miss.2 (.inl (front_grow pos y h))
    (special_iff x).mpr ⟨miss.1.elim (fun h => False.elim (no h)) (fun h => h),
      fun i hi => Bool.eq_false_iff.mpr fun b => no ((at_first _ pos).mpr
        ((congrArg x (show (⟨0,pos⟩ : Fin n) = i from Fin.ext hi.symm)).trans b))⟩,
   fun eq => ⟨.inr ((special_iff _).mp eq).1, fun yes =>
     yes.elim (no_head pos eq y) (fun h => bad (tail_full pos h))⟩⟩

def indicator (a x : Word n) :=
  Cone.above a (positions n) x && decide (Cone.outside a (positions n) x = false)

theorem marked (a x : Word n) : indicator a x = true ↔ Same x a :=
  (and_bit _ _).symm.trans <|
    Iff.trans (b := Sub a x ∧ Sub x a)
      ⟨And.imp (Cone.above_iff _ _).mp ((truth _).trans (Cone.outside_iff _ _)).mp,
       And.imp (Cone.above_iff _ _).mpr ((truth _).trans (Cone.outside_iff _ _)).mpr⟩
      ⟨fun h i => bool_agree ⟨h.2 i,h.1 i⟩,
       fun eq => ⟨Cycle.sub_of_same (fun i => (eq i).symm),Cycle.sub_of_same eq⟩⟩

theorem counted (a : Word n) (l : Batch (Fin n)) :
    Balance.Unique l → ∀ z ∈ l, Same z a → hits l (indicator a) = 1 :=
  List.rec (motive := fun L =>
    Balance.Unique L → ∀ z ∈ L, Same z a → hits L (indicator a) = 1)
    (fun _ _ e => nomatch e)
    (fun x xs ih uniq z hm hz =>
      match eq : indicator a x with
      | true =>
        have no := Cone.empty (g := indicator a) xs fun y hy yes =>
          uniq.1 y hy fun i => ((marked _ _).mp eq i).trans (((marked _ _).mp yes i).symm)
        add_eq no (congrArg bit eq)
      | false =>
        have tailmem : z ∈ xs :=
          (show ∀ u, u ∈ x::xs → indicator a u = true → u ∈ xs from fun _ m =>
            match m with
            | .head _ => fun yes => False.elim (Bool.false_ne_true (eq.symm.trans yes))
            | .tail _ mem => fun _ => mem) z hm ((marked _ _).mpr hz)
        add_eq (ih uniq.2 _ tailmem hz) (congrArg bit eq)) l

theorem one (a : Word n) : hits (words n) (indicator a) = 1 :=
  (representatives a).elim fun z h => counted _ _ (Balance.unique_words n) z h.1 h.2

def Count (p : Word n → Prop) (k : Nat) :=
  ∃ g : Word n → Bool, (∀ x, p x ↔ g x = true) ∧ hits (words n) g = k

theorem one_common (m : Nat) (pos : 0 < n) :
    (words m).length = 2^m ∧ Count (Universal (m := m) n) 1 :=
  ⟨word_count _,indicator (fun _ => true),
   fun y => (universal_iff pos y).trans (marked _ _).symm, one _⟩

theorem one_error (pos : 0 < n) {y : Word m} (miss : ¬Universal n y) :
    (words n).length = 2^n ∧
      Count (fun x => language n x ∧ ¬language (n+m) (append x y)) 1 :=
  ⟨word_count _,indicator (special n),
   fun x => (miss_iff pos (fun h => miss (full_ok h n)) x).trans (marked _ _).symm, one _⟩

theorem cover_iff (pos : 0 < n) (T : Batch (Fin m)) :
    (∀ x : Word n, language n x → ∃ y ∈ T, language (n+m) (append x y)) ↔
      ∃ y ∈ T, Universal n y :=
  ⟨fun cover => (cover (special n) (.inr ((special_iff _).mp (fun _ => rfl)).1)).elim
    fun y h => ⟨y,h.1,full_ok (h.2.elim
      (fun f => False.elim (no_head (x := special n) pos (fun _ => rfl) y f))
      (tail_full pos)) n⟩,
   fun found x yes => found.elim fun y h => ⟨y,h.1,h.2 x yes⟩⟩

theorem rare_in_p :
    InP language ∧ Shared language ∧ ¬Collisions language ∧
      (∀ n, Increasing (language n)) ∧
      (∀ n m, 0 < n → (words m).length = 2^m ∧ Count (Universal (m := m) n) 1) ∧
      ∀ n m, 0 < n → ∀ y : Word m, ¬Universal n y → (words n).length = 2^n ∧
        Count (fun x => language n x ∧ ¬language (n+m) (append x y)) 1 :=
  ⟨in_p,shared Poly.variableN,fun h => excludes h in_p,increasing,
   fun _ m pos => one_common m pos,fun _ _ pos _ bad => one_error pos bad⟩

end Rare
end PNP.Pure.Tape.Uniform

#print axioms PNP.Pure.Tape.Uniform.Rare.rule
#print axioms PNP.Pure.Tape.Uniform.Rare.forward
#print axioms PNP.Pure.Tape.Uniform.Rare.stop
#print axioms PNP.Pure.Tape.Uniform.Rare.check_digit
#print axioms PNP.Pure.Tape.Uniform.Rare.scan
#print axioms PNP.Pure.Tape.Uniform.Rare.at_first
#print axioms PNP.Pure.Tape.Uniform.Rare.correct
#print axioms PNP.Pure.Tape.Uniform.Rare.in_p
#print axioms PNP.Pure.Tape.Uniform.Rare.increasing
#print axioms PNP.Pure.Tape.Uniform.Rare.sound
#print axioms PNP.Pure.Tape.Uniform.Rare.front_grow
#print axioms PNP.Pure.Tape.Uniform.Rare.tail_grow
#print axioms PNP.Pure.Tape.Uniform.Rare.full_ok
#print axioms PNP.Pure.Tape.Uniform.Rare.shared
#print axioms PNP.Pure.Tape.Uniform.Rare.special_iff
#print axioms PNP.Pure.Tape.Uniform.Rare.tail_full
#print axioms PNP.Pure.Tape.Uniform.Rare.no_head
#print axioms PNP.Pure.Tape.Uniform.Rare.universal_iff
#print axioms PNP.Pure.Tape.Uniform.Rare.miss_iff
#print axioms PNP.Pure.Tape.Uniform.Rare.marked
#print axioms PNP.Pure.Tape.Uniform.Rare.counted
#print axioms PNP.Pure.Tape.Uniform.Rare.one
#print axioms PNP.Pure.Tape.Uniform.Rare.one_common
#print axioms PNP.Pure.Tape.Uniform.Rare.one_error
#print axioms PNP.Pure.Tape.Uniform.Rare.cover_iff
#print axioms PNP.Pure.Tape.Uniform.Rare.rare_in_p
