import PNP.PureCounterCopy

/-!
# Exact subtraction with a persistent overflow flag

Register k holds the unspent amount. Register k+1 records an attempt
to spend more than was available. A zero flag after a debit implies
an exact decomposition of the original amount. Conversely, every
such decomposition from a clean start forces the correct remainder
and a zero flag. No unbounded sum or product is stored on the input.
-/

namespace PNP.Pure.Tape.Cursor.Counter

variable {n i k l a b r : Nat} {s u v e : Store}

def Paid (k d : Nat) (s u : Store) :=
  (u (k+1) = 0 → s (k+1) = 0 ∧ s k = d + u k) ∧
  (s (k+1) = 0 → ∀ r, s k = d + r → u (k+1) = 0 ∧ u k = r)

theorem Paid.none (z : u k = s k) (f : u (k+1) = s (k+1)) : Paid k 0 s u :=
  ⟨fun h => ⟨f.symm.trans h,z.symm.trans (Nat.zero_add _).symm⟩,
    fun h _ p => ⟨f.trans h,z.trans (p.trans (Nat.zero_add _))⟩⟩

theorem Paid.trans (p : Paid k a s u) (q : Paid k b u v) : Paid k (a+b) s v := by
  constructor
  · intro h
    obtain ⟨hu,eu⟩ := q.1 h
    obtain ⟨hs,es⟩ := p.1 hu
    exact ⟨hs,es.trans ((add_eq rfl eu).trans (Nat.add_assoc _ _ _).symm)⟩
  · intro h r hr
    obtain ⟨hu,eu⟩ := p.2 h (b+r) (hr.trans (Nat.add_assoc _ _ _))
    exact q.2 hu r eu

theorem Paid.amount (p : Paid k a s u) (e : a = b) : Paid k b s u :=
  Eq.subst (motive := fun d => Paid k d s u) e p

theorem Paid.balance (p : Paid k a s u) (f : s (k+1) = 0) (r : Nat) :
    s k = a + r ↔ u (k+1) = 0 ∧ u k = r :=
  ⟨p.2 f r,fun h => (p.1 h.1).2.trans (add_eq rfl h.2)⟩

theorem Paid.enough (p : Paid k a s u) (f : s (k+1) = 0) : a ≤ s k ↔ u (k+1) = 0 :=
  ⟨fun h => (difference h).elim fun j eq => (p.2 f j eq).1,
    fun h => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (p.1 h).2.symm)⟩

theorem Paid.dec (p : 0 < s k) : Paid k 1 s (down s k) := by
  have f := down_ne s (Nat.ne_of_gt (Nat.lt_succ_self k))
  have m : down s k k + 1 = s k :=
    (congrArg Nat.succ (down_self s k)).trans (Nat.succ_pred_eq_of_pos p)
  exact ⟨fun h => ⟨f.symm.trans h,m.symm.trans (Nat.add_comm _ _)⟩,
    fun h r eq => ⟨f.trans h,Nat.succ.inj (m.trans (eq.trans (Nat.add_comm 1 r)))⟩⟩

theorem Paid.excess (z : s k = 0) (f : 0 < u (k+1)) : Paid k 1 s u :=
  ⟨fun h => False.elim (Nat.ne_of_gt f h),
    fun _ r eq => False.elim (Nat.ne_of_gt (Nat.zero_lt_succ r)
      ((Nat.add_comm r 1).trans (eq.symm.trans z)))⟩

def Guard (k l : Nat) (s u : Store) :=
  ∀ i, k+2 ≤ i → i < l → u i = s i

theorem Guard.trans (p : Guard k l s u) (q : Guard k l u v) : Guard k l s v :=
  fun i lo hi => (q i lo hi).trans (p i lo hi)

def Debit (k l : Nat) (g : Store → Nat) (c : Cmd) (t n : Nat) :=
  ∀ (x : Word n) (e s : Store), Match n k e s → ∃ u, Takes x c s u true t ∧
    Match n k e u ∧ Guard k l s u ∧ Paid k (g e) s u

def Pays (k : Nat) (g : Store → Nat) :=
  ∀ l, k+2 ≤ l → ∃ c t, Poly t ∧ ∀ n, Debit k l g c (t n) n

def unitStep (k : Nat) : Cmd := .branch (zero k) (.move (k+1) .right) (.move k .left)

theorem flag_value (h : 0 < n) (p : a ≤ n) :
    0 < Heads.shift n a .right ∧ Heads.shift n a .right ≤ n := by
  cases Nat.lt_or_ge a n with
  | inl lt =>
    have eq : Heads.shift n a .right = a+1 := ite_eq_left lt
    exact ⟨Nat.lt_of_lt_of_le (Nat.zero_lt_succ a) (Nat.le_of_eq eq.symm),
      Nat.le_trans (Nat.le_of_eq eq) lt⟩
  | inr ge =>
    have eq : Heads.shift n a .right = a := ite_eq_right (Nat.not_lt_of_ge ge)
    exact ⟨Nat.lt_of_lt_of_le h (Nat.le_trans ge (Nat.le_of_eq eq.symm)),
      Nat.le_trans (Nat.le_of_eq eq) p⟩

theorem debit_unit (k l : Nat) (pos : 0 < n) :
    Debit k l (fun _ => 1) (unitStep k) 3 n := by
  intro x e s m
  have bd : Within n s := m.bound
  cases Nat.decEq (s k) 0 with
  | isTrue z =>
    let a := Heads.shift n (s (k+1)) .right
    let u := write s (k+1) a
    have move : Takes x (.move (k+1) .right) s u true 1 :=
      ⟨1,Nat.le_refl 1,.move (k+1) .right s⟩
    have hf := flag_value pos (bd (k+1))
    exact ⟨u,if_true (zero_true x z) _ move,
      restore m (bd.write_at _ hf.2)
        (fun j lt => write_ne s _ _ j (Nat.ne_of_lt (Nat.lt_succ_of_lt lt))),
      fun i lo _ => write_ne s _ _ i (Nat.ne_of_gt lo),
      Paid.excess z (Nat.lt_of_lt_of_le hf.1 (Nat.le_of_eq (write_self s (k+1) a).symm))⟩
  | isFalse ne =>
    have p := Nat.pos_of_ne_zero ne
    exact ⟨down s k,if_false (zero_false x p) _ (dec x s k),
      restore m (bd.down_at k) (fun _ lt => down_ne s (Nat.ne_of_lt lt)),
      fun i lo _ => down_ne s (Nat.ne_of_gt (Nat.le_trans (Nat.le_succ _) lo)),
      Paid.dec p⟩

end PNP.Pure.Tape.Cursor.Counter

#print axioms PNP.Pure.Tape.Cursor.Counter.Paid.none
#print axioms PNP.Pure.Tape.Cursor.Counter.Paid.trans
#print axioms PNP.Pure.Tape.Cursor.Counter.Paid.amount
#print axioms PNP.Pure.Tape.Cursor.Counter.Paid.balance
#print axioms PNP.Pure.Tape.Cursor.Counter.Paid.enough
#print axioms PNP.Pure.Tape.Cursor.Counter.Paid.dec
#print axioms PNP.Pure.Tape.Cursor.Counter.Paid.excess
#print axioms PNP.Pure.Tape.Cursor.Counter.Guard.trans
#print axioms PNP.Pure.Tape.Cursor.Counter.flag_value
#print axioms PNP.Pure.Tape.Cursor.Counter.debit_unit
