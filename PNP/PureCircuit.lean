import PNP.Transcript

/-!
# A constructive interpretation of the shared circuit syntax

Wires take Boolean values. A test is a monotone circuit described by its
cost and the predicate it recognizes. Pointwise logical agreement changes
the description without requiring equality between predicates.
-/

namespace PNP.Pure

variable {W : Type}

abbrev Input (W : Type) := W → Bool

def extend (x : Input W) (b : Bool) : Input (Option W)
  | none => b
  | some i => x i

def combine : Bin → Bool → Bool → Bool
  | .both, a, b => a && b
  | .either, a, b => a || b

inductive Test : {W : Type} → Nat → (Input W → Prop) → Prop where
  | pin {W : Type} (i : W) : Test 0 (fun x => x i = true)
  | lit {W : Type} (b : Bool) : Test (W := W) 0 (fun _ => b = true)
  | both {W : Type} {P Q : Input W → Prop} {a b : Nat} :
      Test a P → Test b Q → Test (a+b+1) (fun x => P x ∧ Q x)
  | either {W : Type} {P Q : Input W → Prop} {a b : Nat} :
      Test a P → Test b Q → Test (a+b+1) (fun x => P x ∨ Q x)
  | bind {W : Type} {g : Input W → Bool} {H : Input (Option W) → Prop} {a b : Nat} :
      Test a (fun x => g x = true) → Test b H → Test (b+a) (fun x => H (extend x (g x)))
  | agree {W : Type} {P Q : Input W → Prop} {a : Nat} :
      Test a P → (∀ x, P x ↔ Q x) → Test a Q

def Sub (x y : Input W) := ∀ i, x i = true → y i = true

theorem Test.increasing {P : Input W → Prop} {a : Nat}
    (h : Test a P) {x y : Input W} (hxy : Sub x y) : P x → P y := by
  induction h with
  | pin i => exact hxy i
  | lit _ => exact id
  | both _ _ ih ih' => exact And.imp (ih hxy) (ih' hxy)
  | either _ _ ih ih' => exact Or.imp (ih hxy) (ih' hxy)
  | bind _ _ ih ih' => exact ih' fun | none => ih hxy | some i => hxy i
  | agree _ eq ih => exact fun p => (eq _).mp (ih hxy ((eq _).mpr p))

def output {W : Type} : Program W → Input W → Bool
  | .output i, x => x i
  | .const b p, x => output p (extend x b)
  | .gate op i j p, x => output p (extend x (combine op (x i) (x j)))
  | .inv i p, x => output p (extend x (!x i))

def offset : Bool → Nat → Nat → Nat
  | true, h, r => h + r
  | false, _, r => r

def rank {W : Type} : Program W → Input W → Nat
  | .output _, _ => 0
  | .const b p, x => rank p (extend x b)
  | .gate op i j p, x => rank p (extend x (combine op (x i) (x j)))
  | .inv i p, x => offset (x i) (2 ^ p.negs) (rank p (extend x (!x i)))

theorem offset_lt (b : Bool) {r h : Nat} (hr : r < h) : offset b h r < h+h :=
  match b with
  | true => Nat.add_lt_add_left hr h
  | false => Nat.lt_of_lt_of_le hr (Nat.le_add_right h h)

theorem rank_bound (p : Program W) (x : Input W) : rank p x < 2 ^ p.negs := by
  induction p with
  | output i => exact Nat.lt_succ_self 0
  | const b p ih => exact ih (extend x b)
  | gate op i j p ih => exact ih (extend x (combine op (x i) (x j)))
  | inv i p ih =>
    exact Nat.lt_of_lt_of_le (offset_lt (x i) (ih (extend x (!x i))))
      (Nat.le_of_eq ((Nat.pow_succ 2 p.negs).trans (Nat.mul_two _)).symm)

theorem difference {a b : Nat} (h : a ≤ b) : ∃ j, b = a+j := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => exact ih.elim fun i e => ⟨i+1, congrArg Nat.succ e⟩


/-- Strict rank comparison, with a predicate deciding ties. -/
def Pass (t r : Nat) (L : Prop) := t < r ∨ (t ≤ r ∧ L)

def cut (p : Program W) (t : Nat) (includeTie : Bool) (x : Input W) :=
  Pass t (rank p x) (includeTie = true ∨ output p x = true)

theorem shift (h t r : Nat) (L : Prop) :
    Pass t r L ↔ Pass (h+t) (h+r) L :=
  have cancel : h + t ≤ h + r → t ≤ r := fun eq =>
    Nat.le_of_lt_succ
      (Nat.lt_of_add_lt_add_left (show h+t < h+(r+1) from Nat.lt_succ_of_le eq))
  ⟨fun yes => yes.elim (fun hp => .inl (Nat.add_lt_add_left hp h))
      (fun p => .inr ⟨Nat.add_le_add_left p.1 h, p.2⟩),
   fun yes => yes.elim (fun hp => .inl (Nat.lt_of_add_lt_add_left hp))
      (fun p => .inr ⟨cancel p.1, p.2⟩)⟩

theorem low {t h : Nat} (small : t < h) (r : Bool → Nat) (L : Bool → Prop)
    (b : Bool) :
    Pass t (r true) (L true) ∨ b = true ↔ Pass t (offset b h (r (!b))) (L (!b)) :=
  match b with
  | true => ⟨fun _ => .inl (Nat.lt_add_right (r false) small), fun _ => .inr rfl⟩
  | false => ⟨fun hp => hp.elim id (fun e => nomatch e), Or.inl⟩

theorem high (h j : Nat) (r : Bool → Nat) (bound : r true < h)
    (L : Bool → Prop) (b : Bool) :
    Pass j (r false) (L false) ∧ b = true ↔
    Pass (h+j) (offset b h (r (!b))) (L (!b)) :=
  match b with
  | true => ⟨fun hp => (shift h j _ _).mp hp.1,
    fun hp => ⟨(shift h j _ _).mpr hp, rfl⟩⟩
  | false =>
    have bad := Nat.not_le_of_lt (Nat.lt_add_right j bound)
    ⟨fun hp => (nomatch hp.2), fun hp =>
      False.elim (hp.elim (fun ht => bad (Nat.le_of_lt ht)) (fun p => bad p.1))⟩

theorem output_test (i : W) (t : Nat) (u : Bool) : Test 0 (cut (.output i) t u) :=
  match t, u with
  | 0, true => (Test.lit true).agree fun _ =>
    ⟨fun _ => .inr ⟨Nat.le_refl 0, .inl rfl⟩, fun _ => rfl⟩
  | 0, false => (Test.pin i).agree fun _ =>
    ⟨fun yes => .inr ⟨Nat.le_refl 0, .inr yes⟩,
     fun p => p.elim (fun h => False.elim (Nat.lt_irrefl _ h))
       (fun a => a.2.elim (fun e => nomatch e) id)⟩
  | j+1, _ => (Test.lit false).agree fun _ =>
    ⟨fun h => (nomatch h), fun p => False.elim (p.elim
      (fun h => Nat.not_lt_zero _ h) (fun a => Nat.not_lt_zero j a.1))⟩

theorem and_bit (a b : Bool) : a = true ∧ b = true ↔ (a && b) = true :=
  match a with
  | true => ⟨And.right, fun p => ⟨rfl, p⟩⟩
  | false => ⟨And.left, fun p => nomatch p⟩

theorem or_bit (a b : Bool) : a = true ∨ b = true ↔ (a || b) = true :=
  match a with
  | false => ⟨fun p => p.elim (fun h => nomatch h) id, Or.inr⟩
  | true => ⟨fun _ => rfl, fun _ => .inl rfl⟩

theorem gate_test (op : Bin) (i j : W) :
    Test 1 (fun x => combine op (x i) (x j) = true) :=
  match op with
  | .both => (Test.both (.pin i) (.pin j)).agree fun x => and_bit (x i) (x j)
  | .either => (Test.either (.pin i) (.pin j)).agree fun x => or_bit (x i) (x j)

theorem freeze (b : Bool) {k : Nat} {P : Input (Option W) → Prop}
    (h : Test k P) : Test k (fun x => P (extend x b)) :=
  Test.bind (g := fun _ => b) (.lit b) h

theorem compare (p : Program W) (t : Nat) (u : Bool) :
    Test p.size (cut p t u) := by
  induction p generalizing t with
  | output i => exact output_test i t u
  | const b p ih => exact freeze b (ih t)
  | gate op i j p ih =>
    exact Test.bind (g := fun x => combine op (x i) (x j))
      (gate_test op i j) (ih t)
  | inv i p ih =>
    exact (Nat.lt_or_ge t (2 ^ p.negs)).elim
      (fun le => (Test.either (freeze true (ih t)) (.pin i)).agree fun x =>
        low le (fun b => rank p (extend x b))
          (fun b => u = true ∨ output p (extend x b) = true) (x i))
      (fun ge => (difference ge).elim fun j eq =>
        eq.symm ▸ ((Test.both (freeze false (ih j)) (.pin i)).agree
          (Q := cut (.inv i p) (2 ^ p.negs + j) u) fun x =>
          high (2 ^ p.negs) j (fun b => rank p (extend x b))
            (rank_bound p (extend x true))
            (fun b => u = true ∨ output p (extend x b) = true) (x i)))

theorem rank_test (p : Program W) (t : Nat) :
    Test p.size (fun x => t ≤ rank p x) :=
  (compare p t true).agree fun _ =>
    ⟨fun v => v.elim Nat.le_of_lt And.left, fun h => .inr ⟨h, .inl rfl⟩⟩

theorem rank_increasing (p : Program W) {x y : Input W} (xy : Sub x y) :
    rank p x ≤ rank p y :=
  (rank_test p (rank p x)).increasing xy (Nat.le_refl _)

def bit : Bool → Nat
  | false => 0
  | true => 1

def number (r : Nat) (b : Bool) := r+r+bit b

def code (p : Program W) (x : Input W) := number (rank p x) (output p x)

theorem twice_step (t : Nat) : (t+1)+(t+1) = t+t+1+1 :=
  congrArg Nat.succ (Nat.succ_add t t)

theorem below {t r : Nat} (h : t < r) (b : Bool) :
    number t b < r+r :=
  have d : t+t+1+1 ≤ r+r := twice_step t ▸ Nat.add_le_add h h
  match b with
  | true => d
  | false => Nat.lt_of_le_of_lt (Nat.le_succ (t+t)) d

theorem code_bound (p : Program W) (x : Input W) :
    code p x < 2 ^ p.negs * 2 :=
  Nat.lt_of_lt_of_le (below (rank_bound p x) (output p x))
    (Nat.le_of_eq (Nat.mul_two _).symm)

theorem even_cmp (t r : Nat) (b : Bool) :
    Pass t r (false = true ∨ b = true) ↔ t+t < number r b :=
  have lt : t < r → t+t < number r b := fun h =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add h h) (Nat.le_add_right _ _)
  ⟨fun yes => yes.elim lt (fun p =>
      have bit1 := p.2.elim (fun e => nomatch e) id
      bit1.symm ▸ (show t+t < number r true from Nat.lt_succ_of_le (Nat.add_le_add p.1 p.1))),
   fun hp =>
    have le : t ≤ r := Nat.le_of_not_lt fun h => Nat.lt_asymm hp (below h b)
    (Nat.lt_or_eq_of_le le).elim Or.inl fun e =>
      have strict : r+r < number r b := e ▸ hp
      have one : b = true :=
        by
          cases b with
          | true => rfl
          | false => exact False.elim (Nat.lt_irrefl _ strict)
      .inr ⟨le, .inr one⟩⟩

theorem odd_cmp (t r : Nat) (b : Bool) :
    t < r ↔ t+t+1 < number r b :=
  ⟨fun lt => Nat.lt_of_lt_of_le (below lt true) (Nat.le_add_right _ _),
   fun h => Nat.lt_of_not_ge fun ge =>
     have dbl := Nat.add_le_add ge ge
     have small : number r b ≤ r+r+1 :=
       match b with
       | true => Nat.le_refl _
       | false => Nat.le_succ _
     Nat.not_le_of_lt h (Nat.le_trans small (Nat.succ_le_succ dbl))⟩

theorem parity (n : Nat) : ∃ t, n = t+t ∨ n = t+t+1 := by
  induction n with
  | zero => exact ⟨0, .inl rfl⟩
  | succ _ ih =>
    exact ih.elim fun t e => e.elim
      (fun even => ⟨t, .inr (congrArg Nat.succ even)⟩)
      (fun odd => ⟨t+1, .inl ((congrArg Nat.succ odd).trans (twice_step t).symm)⟩)

theorem odd_bit (r : Nat) (b : Bool) :
    (∃ t, number r b = t+t+1) ↔ b = true :=
  match b with
  | true => ⟨fun _ => rfl, fun _ => ⟨r, rfl⟩⟩
  | false =>
    ⟨fun h => h.elim fun t e =>
      have same : r+r = t+t+1 := e
      have rt : r ≤ t := Nat.le_of_not_lt fun lt =>
        Nat.ne_of_lt (below lt true) same.symm
      False.elim (Nat.not_succ_le_self (t+t)
        (Nat.le_trans (Nat.le_of_eq same.symm) (Nat.add_le_add rt rt))),
     fun e => nomatch e⟩

theorem output_parity (p : Program W) (x : Input W) :
    (∃ t, code p x = t+t+1) ↔ output p x = true :=
  odd_bit _ _

/-- Each threshold uses the original gate budget, with free fan-out. -/
theorem cut_test (p : Program W) (n : Nat) : Test p.size (fun x => n < code p x) :=
  (parity n).elim fun t h => h.elim
    (fun even => (compare p t false).agree fun x =>
      even.symm ▸ (even_cmp t (rank p x) (output p x)))
    (fun odd => (rank_test p (t+1)).agree fun x =>
      odd.symm ▸ (odd_cmp t (rank p x) (output p x)))

end PNP.Pure

#print axioms PNP.Pure.Test.increasing
#print axioms PNP.Pure.rank_bound
#print axioms PNP.Pure.rank_increasing
#print axioms PNP.Pure.code_bound
#print axioms PNP.Pure.output_parity
#print axioms PNP.Pure.cut_test
