import PNP.PureCounterLoop

/-!
# Copying a bounded position without assuming clean scratch space

A drain moves a count into two empty registers. The first drain
empties the source. After erasing one copy, the second drain leaves
two copies in the requested positions and an empty scratch register.
Every increment during a drain is strictly below the right boundary.
-/

namespace PNP.Pure.Tape.Cursor.Counter

variable {n i j k d : Nat} {s : Store} {x : Word n}

def sum (p q : Nat → Nat) (n : Nat) := p n + q n + 1

theorem sum_poly {p q : Nat → Nat} (a : Poly p) (b : Poly q) : Poly (sum p q) :=
  .add (.add a b) (.constant 1)

def clear (i : Nat) := loop i (literal true)

theorem run_clear (x : Word n) (h : Within n s) (i : Nat) :
    ∃ u, Takes x (clear i) s u true (cost 1 n) ∧ Within n u ∧ u i = 0 ∧
      ∀ j, j ≠ i → u j = s j := by
  let P := fun (_ : Nat) (w : Store) => Within n w ∧ ∀ j, j ≠ i → w j = s j
  have step : Step x i (literal true) 1 P := fun _ w hw _ =>
    ⟨down w i,true,say x true (down w i),
      ⟨hw.1.down_at i,fun j ne => (down_ne w ne).trans (hw.2 j ne)⟩,down_self w i⟩
  obtain ⟨u,t,m,e⟩ := iterate (s := s) step ⟨h,fun _ _ => rfl⟩ (h i)
  exact ⟨u,t,m.1,e,m.2⟩

def pair_up (j k : Nat) := chain (.move j .right) (.move k .right)

def drain (i j k : Nat) := loop i (pair_up j k)

def Draining (n i j k : Nat) (s : Store) (m : Nat) (w : Store) :=
  Within n w ∧ m + w i = s i ∧ w j = m ∧ w k = m ∧
  ∀ a, a ≠ i → a ≠ j → a ≠ k → w a = s a

theorem drain_step (x : Word n) (h : Within n s) (ji : j ≠ i) (ki : k ≠ i) (kj : k ≠ j) :
    Step x i (pair_up j k) 3 (Draining n i j k s) := by
  intro m w inv p
  obtain ⟨hw,total,wj,wk,frame⟩ := inv
  have lt : m < n := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right p)
      (Nat.le_trans (Nat.le_of_eq total) (h i))
  let u := down w i
  let v := up u j
  let r := up v k
  have uj : u j = m := (down_ne w ji).trans wj
  have vk : v k = m := (up_ne u kj).trans ((down_ne w ki).trans wk)
  have jt : u j < n := Nat.lt_of_le_of_lt (Nat.le_of_eq uj) lt
  have kt : v k < n := Nat.lt_of_le_of_lt (Nat.le_of_eq vk) lt
  have bd : Within n r := ((hw.down_at i).up_at jt).up_at kt
  have ri : r i = (w i).pred :=
    (up_ne v (Ne.symm ki)).trans ((up_ne u (Ne.symm ji)).trans (down_self w i))
  have keep : m+1 + r i = s i :=
    (Nat.succ_add m (r i)).trans ((congrArg (fun a => m+a+1) ri).trans
      ((congrArg (fun a => m+a) (Nat.succ_pred_eq_of_pos p)).trans total))
  have rj : r j = m+1 :=
    (up_ne v (Ne.symm kj)).trans ((up_self u j).trans (congrArg Nat.succ uj))
  have rk : r k = m+1 := (up_self v k).trans (congrArg Nat.succ vk)
  exact ⟨r,true,then_do (inc x jt) (inc x kt),
    ⟨bd,keep,rj,rk,fun a ai aj ak =>
      (up_ne v ak).trans ((up_ne u aj).trans ((down_ne w ai).trans (frame a ai aj ak)))⟩,ri⟩

theorem run_drain (x : Word n) (h : Within n s) (ji : j ≠ i) (ki : k ≠ i) (kj : k ≠ j)
    (ej : s j = 0) (ek : s k = 0) :
    ∃ u, Takes x (drain i j k) s u true (cost 3 n) ∧ Within n u ∧ u i = 0 ∧
      u j = s i ∧ u k = s i ∧ ∀ a, a ≠ i → a ≠ j → a ≠ k → u a = s a := by
  have init : Draining n i j k s 0 s := ⟨h,Nat.zero_add _,ej,ek,fun _ _ _ _ => rfl⟩
  obtain ⟨u,t,m,e⟩ := iterate (drain_step x h ji ki kj) init (h i)
  obtain ⟨bd,_,a,b,c⟩ := m
  exact ⟨u,t,bd,e,a,b,c⟩

def copy (i d : Nat) :=
  chain (chain (chain (chain (clear d) (clear (d+1))) (drain i d (d+1))) (clear d))
    (drain (d+1) i d)

def copyTime := sum (sum (sum (sum (cost 1) (cost 1)) (cost 3)) (cost 1)) (cost 3)

theorem copy_poly : Poly copyTime :=
  have a : Poly (cost 1) := cost_poly (.constant 1)
  have b : Poly (cost 3) := cost_poly (.constant 3)
  sum_poly (sum_poly (sum_poly (sum_poly a a) b) a) b

theorem run_copy (x : Word n) (h : Within n s) (p : i < d) :
    ∃ u, Takes x (copy i d) s u true (copyTime n) ∧ Within n u ∧ u d = s i ∧
      u (d+1) = 0 ∧ ∀ j, j < d → u j = s j := by
  have di := Nat.ne_of_gt p
  have ti := Nat.ne_of_gt (Nat.lt_succ_of_lt p)
  have td := Nat.ne_of_gt (Nat.lt_succ_self d)
  obtain ⟨a,ta,ha,ad,fa⟩ := run_clear x h d
  obtain ⟨b,tb,hb,bt,fb⟩ := run_clear x ha (d+1)
  have bd := (fb d (Ne.symm td)).trans ad
  obtain ⟨c,tc,hc,ci,_,ct,fc⟩ := run_drain x hb di ti td bd bt
  obtain ⟨v,tv,hv,vd,fv⟩ := run_clear x hc d
  have vi := (fv i (Ne.symm di)).trans ci
  obtain ⟨u,tu,hu,ut,ui,ud,fu⟩ := run_drain x hv (Ne.symm ti) (Ne.symm td) di vi vd
  have vt := (fv (d+1) td).trans (ct.trans ((fb i (Ne.symm ti)).trans (fa i (Ne.symm di))))
  refine ⟨u,then_do (then_do (then_do (then_do ta tb) tc) tv) tu,hu,ud.trans vt,ut,?_⟩
  intro j lt
  cases Nat.decEq j i with
  | isTrue eq => exact (congrArg u eq).trans ((ui.trans vt).trans (congrArg s eq.symm))
  | isFalse ne =>
    have jd := Nat.ne_of_lt lt
    have jt := Nat.ne_of_lt (Nat.lt_succ_of_lt lt)
    exact (fu j jt ne jd).trans ((fv j jd).trans
      ((fc j ne jd jt).trans ((fb j jt).trans (fa j jd))))

end PNP.Pure.Tape.Cursor.Counter

#print axioms PNP.Pure.Tape.Cursor.Counter.sum_poly
#print axioms PNP.Pure.Tape.Cursor.Counter.run_clear
#print axioms PNP.Pure.Tape.Cursor.Counter.drain_step
#print axioms PNP.Pure.Tape.Cursor.Counter.run_drain
#print axioms PNP.Pure.Tape.Cursor.Counter.copy_poly
#print axioms PNP.Pure.Tape.Cursor.Counter.run_copy
