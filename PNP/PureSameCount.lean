import PNP.PureSameObservation

/-!
# Simultaneously disjoint collisions

Choose one pair per suffix in a duplicate-free finite list, by
induction on the list. Distinct suffixes force distinct left endpoints
and distinct right endpoints. The two sides are separated by membership
in the language. Distinctness uses pointwise comparison of word bits.
-/

namespace PNP.Pure.Tape.DiagonalTime.Clash

open Balance

variable {F : Family} {d k H n m : Nat}

theorem suffix_same {a b : Word H} {u v : Word m}
    (same : Same (append a u) (append b v)) : Same u v := by
  intro i
  have bound := Nat.add_lt_add_left i.isLt H
  have eq := (Lift.stream_right a u i.isLt).symm.trans
    ((Slice.stream_same same bound).trans (Lift.stream_right b v i.isLt))
  exact (Lift.in_word u i.isLt).symm.trans (eq.trans (Lift.in_word v i.isLt))

theorem agrees (np : InNP F) {x y : Word n} (same : Same x y) (yes : F n x) : F n y := by
  obtain ⟨_, _, check, _, spec⟩ := np
  obtain ⟨w, hit⟩ := (spec n x).mp yes
  exact (spec n y).mpr ⟨w, (Branch.agrees check
    (same_append same (show Same w w from fun _ => rfl))).mp hit⟩

def MatchesAll (F : Family) (d k : Nat) (ps : List (Word n × Word n)) :=
  ∀ p ∈ ps, Opposed F d k p.1 p.2 ∧ Sub p.2 p.1

def Many (F : Family) (d k n amount : Nat) :=
  ∃ ps : List (Word n × Word n), ps.length = amount ∧
    Unique (ps.map Prod.fst ++ ps.map Prod.snd) ∧ MatchesAll F d k ps

def FromList (H : Nat) (ys : List (Word m)) (ps : List (Word (H+m) × Word (H+m))) :=
  ∀ p ∈ ps, ∃ w ∈ ys, ∃ u v : Word H, p = (append u w, append v w)

theorem select_pairs (h : Suffixes F d k H) (ys : List (Word m)) (unique : Unique ys) :
    ∃ ps : List (Word (H+m) × Word (H+m)), ps.length = ys.length ∧
      Unique (ps.map Prod.fst) ∧ Unique (ps.map Prod.snd) ∧
      MatchesAll F d k ps ∧ FromList H ys ps := by
  induction ys with
  | nil =>
    exact ⟨[], rfl, True.intro, True.intro, (fun _ p => nomatch p), (fun _ p => nomatch p)⟩
  | cons w ys ih =>
    obtain ⟨ps, len, left, right, good, src⟩ := ih unique.2
    obtain ⟨u, v, pair⟩ := h m w
    refine ⟨(append u w, append v w)::ps, congrArg Nat.succ len, ⟨?_, left⟩,
      ⟨?_, right⟩, ?_, ?_⟩
    · intro b mem same
      obtain ⟨p, hp, rfl⟩ := map_back _ _ mem
      obtain ⟨z, hz, a, b, rfl⟩ := src p hp
      exact unique.1 z hz (suffix_same same)
    · intro b mem same
      obtain ⟨p, hp, rfl⟩ := map_back _ _ mem
      obtain ⟨z, hz, a, b, rfl⟩ := src p hp
      exact unique.1 z hz (suffix_same same)
    · intro p mem
      cases mem with
      | head => exact pair
      | tail _ old => exact good p old
    · intro p mem
      cases mem with
      | head => exact ⟨w, .head _, u, v, rfl⟩
      | tail _ old =>
        obtain ⟨z, hz, row⟩ := src p old
        exact ⟨z, .tail _ hz, row⟩

theorem separated {ps : List (Word n × Word n)} (np : InNP F) (good : MatchesAll F d k ps) :
    Avoids (ps.map Prod.fst) (ps.map Prod.snd) := by
  intro x hx y hy same
  obtain ⟨p, hp, rfl⟩ := map_back _ _ hx
  obtain ⟨r, hr, rfl⟩ := map_back _ _ hy
  exact (good r hr).1.2.1 (agrees np same (good p hp).1.1)

theorem Suffixes.count (h : Suffixes F d k H) (np : InNP F) (m : Nat) :
    Many F d k (H+m) (2^m) := by
  obtain ⟨ps, len, left, right, good, _⟩ := select_pairs h (words m) (unique_words m)
  exact ⟨ps, len.trans (word_count m), left.join right (separated np good), good⟩

theorem Suffixes.every_length (h : Suffixes F d k H) (long : H ≤ n) :
    ∃ x y : Word n, Opposed F d k x y := by
  obtain ⟨m, rfl⟩ := Nat.le.dest long
  obtain ⟨u, v, pair⟩ := h m (fun _ => false)
  exact ⟨append u _, append v _, pair.1⟩

end PNP.Pure.Tape.DiagonalTime.Clash

#print axioms PNP.Pure.Tape.DiagonalTime.Clash.suffix_same
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.agrees
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.select_pairs
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.separated
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.Suffixes.count
#print axioms PNP.Pure.Tape.DiagonalTime.Clash.Suffixes.every_length
