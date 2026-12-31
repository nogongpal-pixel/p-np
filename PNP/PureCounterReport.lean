import PNP.PureCounterRepeat

/-!
# Reading the remainder without changing any input position

The full comparison first copies the proposed bound, leaving the
overflow flag clear. Only a final inspection of the flag and, where
needed, a test for a remainder of zero or one determine acceptance.
-/

namespace PNP.Pure.Tape.Cursor.Counter

variable {k i r q : Nat} {g : Store → Nat} {P : Store → Prop}

def Probe (k : Nat) (P : Store → Prop) :=
  ∃ c t, ∀ n (x : Word n) (e s : Store), Match n k e s →
    ∃ u b, Takes x c s u b t ∧ Match n k e u ∧ (P s ↔ b = true)

theorem zero_spec (a : Nat) : a = 0 ↔ (a == 0) = true := by
  cases a with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ m => exact ⟨fun h => False.elim (Nat.ne_of_gt (Nat.zero_lt_succ _) h),
      fun h => False.elim (Bool.false_ne_true h)⟩

theorem probe_zero (k i : Nat) : Probe k (fun s => s i = 0) :=
  ⟨zero i,1,fun _ x _ s m => ⟨s,_,test_zero x s i,m,zero_spec _⟩⟩

theorem probe_one (k : Nat) : Probe k (fun s => s k = 1) := by
  let tail := chain (.move k .left) (zero k)
  refine ⟨.branch (zero k) (literal false) tail,5,?_⟩
  intro n x e s m
  cases Nat.decEq (s k) 0 with
  | isTrue z =>
    have h := if_true (zero_true x z) tail (say x false s)
    exact ⟨s,false,h.grow (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)),m,
      ⟨fun p => False.elim (Nat.ne_of_gt Nat.zero_lt_one (p.symm.trans z)),
       fun p => False.elim (Bool.false_ne_true p)⟩⟩
  | isFalse ne =>
    have p := Nat.pos_of_ne_zero ne
    have bd : Within n s := m.bound
    have a : down s k k + 1 = s k :=
      (congrArg Nat.succ (down_self s k)).trans (Nat.succ_pred_eq_of_pos p)
    have test := then_do (dec x s k) (test_zero x (down s k) k)
    have eq : s k = 1 ↔ down s k k = 0 :=
      ⟨fun h => Nat.succ.inj (a.trans h),fun h => a.symm.trans (congrArg Nat.succ h)⟩
    exact ⟨down s k,_,if_false (zero_false x p) _ test,
      restore m (bd.down_at k) (fun _ lt => down_ne s (Nat.ne_of_lt lt)),
      eq.trans (zero_spec _)⟩

theorem Probe.clean (p : Probe k P) : Probe k (fun s => s (k+1) = 0 ∧ P s) := by
  obtain ⟨c,t,run⟩ := p
  refine ⟨.branch (zero (k+1)) c (literal false),1+t+1+1,?_⟩
  intro n x e s m
  cases Nat.decEq (s (k+1)) 0 with
  | isTrue z =>
    obtain ⟨u,b,h,mu,ok⟩ := run n x e s m
    exact ⟨u,b,(if_true (zero_true x z) _ h).grow (Nat.le_succ _),mu,
      ⟨fun a => ok.mp a.2,fun a => ⟨z,ok.mpr a⟩⟩⟩
  | isFalse ne =>
    have h := if_false (zero_false x (Nat.pos_of_ne_zero ne)) c (say x false s)
    exact ⟨s,false,h.grow (Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_right 1 t))),m,
      ⟨fun a => False.elim (ne a.1),fun a => False.elim (Bool.false_ne_true a)⟩⟩

theorem Pays.check (p : Pays k g) (key : r < k) (read : Probe k P)
    (R : Nat → Nat → Prop)
    (ok : ∀ a s u, s (k+1) = 0 → Paid k a s u → (R a (s k) ↔ P u)) :
    Checks k (fun _ _ e => R (g e) (e r)) := by
  obtain ⟨c,t,poly,run⟩ := p (k+2) (Nat.le_refl _)
  obtain ⟨d,q,report⟩ := read
  refine ⟨chain (chain (copy r k) c) d,sum (sum copyTime t) (fun _ => q),
    sum_poly (sum_poly copy_poly poly) (.constant q),?_⟩
  intro n x e s m
  obtain ⟨v,tv,bd,val,flag,frame⟩ := run_copy x m.bound key
  obtain ⟨w,tw,mw,_,paid⟩ := run n x e v (restore m bd frame)
  obtain ⟨u,b,tu,mu,equiv⟩ := report n x e w mw
  have h := (ok (g e) v w flag paid).trans equiv
  exact ⟨u,b,then_do (then_do tv tw) tu,mu,
    Eq.subst (motive := fun z => R (g e) z ↔ b = true) (val.trans (m.same r key)) h⟩

theorem Pays.le (p : Pays k g) (key : r < k) : Checks k (fun _ _ e => g e ≤ e r) :=
  p.check key (probe_zero k (k+1)) (fun a b => a ≤ b)
    (fun _ _ _ flag h => h.enough flag)

theorem Pays.remainder (p : Pays k g) (key : r < k) (probe : Probe k (fun s => s k = q)) :
    Checks k (fun _ _ e => g e + q = e r) :=
  p.check key probe.clean (fun a b => a + q = b)
    (fun _ _ _ flag h => ⟨fun eq => (h.balance flag q).mp eq.symm,
      fun eq => ((h.balance flag q).mpr eq).symm⟩)

theorem Pays.equal (p : Pays k g) (key : r < k) : Checks k (fun _ _ e => g e = e r) :=
  p.remainder key (probe_zero k k)

end PNP.Pure.Tape.Cursor.Counter

#print axioms PNP.Pure.Tape.Cursor.Counter.zero_spec
#print axioms PNP.Pure.Tape.Cursor.Counter.probe_zero
#print axioms PNP.Pure.Tape.Cursor.Counter.probe_one
#print axioms PNP.Pure.Tape.Cursor.Counter.Probe.clean
#print axioms PNP.Pure.Tape.Cursor.Counter.Pays.check
#print axioms PNP.Pure.Tape.Cursor.Counter.Pays.le
#print axioms PNP.Pure.Tape.Cursor.Counter.Pays.remainder
#print axioms PNP.Pure.Tape.Cursor.Counter.Pays.equal
