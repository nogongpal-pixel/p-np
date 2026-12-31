import PNP.PureAntiClock

/-!
# Distinct snapshots cannot share a row
-/

namespace PNP.Pure.Tape.TraceBound.Anti.Probe

variable {c e : Cfg} {i j n r : Nat} {d f : Color}

theorem unique_second (pair : PairAt c n i d) (hit : c.cells (j+1) = .second f) :
    i = j ∧ d = f := by
  rcases Nat.lt_or_ge (j+1) i with early | late
  · exact Ink.noConfusion ((pair.1.2 _ (Nat.zero_lt_succ _) early).symm.trans hit)
  rcases Nat.lt_or_eq_of_le late with more | eq
  · rcases Nat.lt_or_eq_of_le more with past | same
    · have free := pair.2.2.2 _ past
      rcases Nat.lt_or_ge (j+1) n with bit | blank
      · obtain ⟨_,read⟩ := free.1 bit
        exact Ink.noConfusion (read.symm.trans hit)
      · exact Ink.noConfusion ((free.2 blank).symm.trans hit)
    · have pos := Nat.succ.inj same
      subst j
      exact ⟨rfl,Ink.noConfusion (pair.2.2.1.symm.trans hit) id⟩
  · exact Ink.noConfusion (pair.2.1.symm.trans ((congrArg c.cells eq).trans hit))

abbrev Tag := Nat × Color

def sample (n : Nat) (v : Tag) (c : Cfg) := Snapshot n v.1 v.2 c

theorem tamper (a b : Tag) (h : sample n a c) (other : sample n b e) (ne : a ≠ b) :
    (run (replaceCell c (a.1+1) (e.cells (a.1+1))) (a.1+2)).state = .pass := by
  let changed := replaceCell c (a.1+1) (e.cells (a.1+1))
  have earlier : ∀ k, k ≤ a.1 → changed.cells k = c.cells k :=
    fun _ le => ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le le))
  have strip : Strip changed a.1 := ⟨(earlier _ (Nat.zero_le _)).trans h.2.1.1,
    fun k hk lt => (earlier _ (Nat.le_of_lt lt)).trans (h.2.1.2 k hk lt)⟩
  apply off_color (c := changed) h.1 strip ((earlier _ (Nat.le_refl _)).trans h.2.2.1)
  intro same
  have here : changed.cells (a.1+1) = e.cells (a.1+1) := ite_eq_left rfl
  have info := unique_second other.2 (here.symm.trans same)
  exact ne (Prod.ext info.1.symm info.2.symm)

theorem apart (a b : Tag) (c e : Cfg) (h : sample n a c) (other : sample n b e) :
    a = b ∨ Clash machine c e := by
  if eq : a = b then
    exact .inl eq
  else
    have yes := tamper a b h other eq
    exact .inr ⟨h.1.1.trans other.1.1.symm,h.1.2.trans other.1.2.symm,
      a.1+1,a.1+2,congrArg machine.halted yes,congrArg machine.accept yes⟩

def tags : Nat → List Tag
  | 0 => []
  | k+1 => (k+1,.one) :: (k+1,.two) :: (k+1,.three) :: tags k

theorem tag_count (k : Nat) : (tags k).length = k * 3 := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    rw [Nat.succ_mul]
    exact congrArg (fun j => j+3) ih

theorem tag_position {v : Tag} (mem : v ∈ tags r) : 0 < v.1 ∧ v.1 ≤ r := by
  induction r with
  | zero => nomatch mem
  | succ k ih =>
    cases mem with
    | head => exact ⟨Nat.zero_lt_succ _,Nat.le_refl _⟩
    | tail _ next =>
      cases next with
      | head => exact ⟨Nat.zero_lt_succ _,Nat.le_refl _⟩
      | tail _ last =>
        cases last with
        | head => exact ⟨Nat.zero_lt_succ _,Nat.le_refl _⟩
        | tail _ old =>
          have le := ih old
          exact ⟨le.1,Nat.le_succ_of_le le.2⟩

theorem fresh_tag (r : Nat) (d : Color) (v : Tag) (mem : v ∈ tags r) :
    (r+1,d) ≠ v :=
  fun eq => Nat.not_succ_le_self r
    (Nat.le_trans (Nat.le_of_eq (congrArg Prod.fst eq)) (tag_position mem).2)

theorem distinct_tags (k : Nat) : (tags k).Nodup := by
  induction k with
  | zero => exact .nil
  | succ r ih =>
    refine .cons ?_ (.cons ?_ (.cons (fresh_tag _ _) ih))
    · intro v mem
      cases mem with
      | head => exact fun eq => Color.noConfusion (congrArg Prod.snd eq)
      | tail _ second =>
        cases second with
        | head => exact fun eq => Color.noConfusion (congrArg Prod.snd eq)
        | tail _ old => exact fresh_tag _ _ _ old
    · intro v mem
      cases mem with
      | head => exact fun eq => Color.noConfusion (congrArg Prod.snd eq)
      | tail _ old => exact fresh_tag _ _ _ old

theorem seen_all (x : Word n) (room : r+2 ≤ n) (v : Tag) (mem : v ∈ tags r) :
    ∃ t, sample n v (machine.after x t) :=
  have pos := tag_position mem
  seen x pos.1 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ pos.2)) room) v.2

theorem too_many (long : 8 ≤ n) :
    ∃ k, k+2 ≤ n ∧ n+n+1 < (tags k).length := by
  induction long with
  | refl => exact ⟨6,Nat.le_refl _,Nat.le_of_eq (tag_count 6).symm⟩
  | @step m _ ih =>
    obtain ⟨k,room,more⟩ := ih
    refine ⟨k+1,Nat.succ_le_succ room,?_⟩
    rw [tag_count] at more
    rw [tag_count,Nat.succ_mul,Nat.succ_add]
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_succ_of_le more))

theorem no_brief {R : Nat} (legal : Legal machine R) (lim : R ≤ n+n)
    (long : 8 ≤ n) (x : Word n) : ¬Brief machine x R (n+n) := by
  intro small
  obtain ⟨k,room,many⟩ := too_many long
  have fits : Universal.TableauProof.Fits machine (n+n) R n :=
    ⟨Nat.le_refl _,legal.1,lim,legal.2⟩
  exact Nat.not_lt_of_ge
    (packing machine fits small (distinct_tags k) (sample n) (seen_all x room) apart) many

end PNP.Pure.Tape.TraceBound.Anti.Probe

#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.unique_second
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.tamper
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.apart
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.tag_count
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.tag_position
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.fresh_tag
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.distinct_tags
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.seen_all
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.too_many
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.no_brief
