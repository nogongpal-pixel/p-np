import PNP.PureAntiMotion

/-!
# Three colors at every interior pair
-/

namespace PNP.Pure.Tape.TraceBound.Anti.Probe

variable {c e : Cfg} {i j n : Nat} {a : Ink} {d f : Color}

theorem keeps_strip (stripe : Strip c i) (hi : 0 < i) (le : i ≤ j)
    (delta : Change c e j a) : Strip e i :=
  ⟨(delta.2 _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi le))).trans stripe.1,
   fun k hk lt => (delta.2 _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt le))).trans
     (stripe.2 k hk lt)⟩

theorem keeps_fresh (old : Fresh c i n) (lt : j < i) (delta : Change c e j a) :
    Fresh e i n := by
  intro k hk
  rw [delta.2 _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt hk)).symm]
  exact old k hk

theorem grown_strip (stripe : Strip c i) (clear : c.cells i = .clear) : Strip c (i+1) := by
  refine ⟨stripe.1,?_⟩
  intro j hj lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with low | eq
  · exact stripe.2 j hj low
  · subst j
    exact clear

theorem place_pair (hi : 0 < i) (lt : i+1 < n) (now : Front n i c) :
    Snapshot n i .one (run c (1+(i+1))) := by
  obtain ⟨b,free⟩ := (now.2.2.2 _ (Nat.le_refl _)).1 lt
  obtain ⟨next,delta⟩ := transition now.1 free
    (show rule .fill (.bit b) = ⟨.back,.second .one,.left⟩ from rfl)
  rw [run_add]
  have more : Fresh c (i+2) n :=
    fun _ le => now.2.2.2 _ (Nat.le_trans (Nat.le_succ _) le)
  exact back_home next ⟨keeps_strip now.2.1 hi (Nat.le_succ _) delta,
    (delta.2 i (Nat.ne_of_lt (Nat.lt_succ_self _))).trans now.2.2.1,
    delta.1,keeps_fresh more (Nat.lt_succ_self _) delta⟩

theorem finish_pair (now : Front n i c) (endAt : n ≤ i+1) :
    Done (run c (1+(i+1))) := by
  have free := (now.2.2.2 _ (Nat.le_refl _)).2 endAt
  obtain ⟨next,delta⟩ := transition now.1 free
    (show rule .fill .blank = ⟨.finish,.blank,.left⟩ from rfl)
  have eq := unchanged delta free
  rw [run_add]
  refine done_home next ((eq _).trans now.2.1.1) ?_
  intro j hj le no
  exact clear_track now.2.1 now.2.2.1 j hj le ((eq j).symm.trans no)

theorem recolor (hi : 0 < i) (now : Snapshot n i d c)
    (first : firstOut d = .first f) (good : matched d = ⟨.back,.second f,.left⟩) :
    Snapshot n i f (run c ((i+2)+(i+1))) := by
  obtain ⟨mid,a1⟩ := at_first now.1 now.2.1 now.2.2.1
  have read := (a1.2 _ (Nat.succ_ne_self _)).trans now.2.2.2.1
  obtain ⟨next,a2⟩ := transition mid read ((matched_rule d).trans good)
  rw [run_add]
  have stripe := keeps_strip now.2.1 hi (Nat.le_refl _) a1
  have free := keeps_fresh now.2.2.2.2 (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) a1
  exact back_home next ⟨keeps_strip stripe hi (Nat.le_succ _) a2,
    (a2.2 i (Nat.ne_of_lt (Nat.lt_succ_self _))).trans (a1.1.trans first),
    a2.1,keeps_fresh free (Nat.lt_succ_self _) a2⟩

theorem shift (hi : 0 < i) (now : Snapshot n i .three c) :
    Front n (i+1) (run c (i+2)) := by
  obtain ⟨mid,a1⟩ := at_first now.1 now.2.1 now.2.2.1
  have read := (a1.2 _ (Nat.succ_ne_self _)).trans now.2.2.2.1
  obtain ⟨next,a2⟩ := transition mid read
    (show rule (.expect .three) (.second .three) = ⟨.fill,.first .one,.right⟩ from matched_rule _)
  have stripe := grown_strip (keeps_strip now.2.1 hi (Nat.le_refl _) a1) a1.1
  have free := keeps_fresh now.2.2.2.2 (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) a1
  exact ⟨next,keeps_strip stripe (Nat.zero_lt_succ _) (Nat.le_refl _) a2,
    a2.1,keeps_fresh free (Nat.lt_succ_self _) a2⟩

def enter (i : Nat) := 1+(i+1)
def again (i : Nat) := (i+2)+(i+1)
def span (i : Nat) := enter i + again i + again i + (i+2)

theorem span_poly : Poly span :=
  have x := Poly.variableN
  have y := x.add (.constant 1)
  have z := x.add (.constant 2)
  have b := z.add y
  ((((Poly.constant 1).add y).add b).add b).add z

theorem at_two (hi : 0 < i) (lt : i+1 < n) (now : Front n i c) :
    Snapshot n i .two (run c (enter i + again i)) := by
  rw [run_add]
  exact recolor hi (place_pair hi lt now) rfl rfl

theorem at_three (hi : 0 < i) (lt : i+1 < n) (now : Front n i c) :
    Snapshot n i .three (run c (enter i + again i + again i)) := by
  rw [run_add]
  exact recolor hi (at_two hi lt now) rfl rfl

theorem round (hi : 0 < i) (lt : i+1 < n) (now : Front n i c) :
    Front n (i+1) (run c (span i)) := by
  unfold span
  rw [run_add]
  exact shift hi (at_three hi lt now)

end PNP.Pure.Tape.TraceBound.Anti.Probe

#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.keeps_strip
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.keeps_fresh
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.grown_strip
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.place_pair
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.finish_pair
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.recolor
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.shift
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.span_poly
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.at_two
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.at_three
#print axioms PNP.Pure.Tape.TraceBound.Anti.Probe.round
