import PNP.PureWords
import PNP.PureCycle
import PNP.PureBallot

/-!
# Either one layer is easy or two samples on it can alternate
-/

namespace PNP.Pure.Cycle

open Tape

variable {X : Type} {n s i k : Nat} {f : Word n → Prop} {b : Word n → Bool}

def pick (g : X → Bool) : List X → List X
  | [] => []
  | x :: xs => if g x then x :: pick g xs else pick g xs

theorem picked {x : X} {g : X → Bool} {l : List X} (h : x ∈ pick g l) :
    x ∈ l ∧ g x = true := by
  induction l with
  | nil => exact nomatch h
  | cons a l ih =>
    by_cases yes : g a = true
    · have eq : pick g (a :: l) = a :: pick g l := ite_eq_left yes
      have mem : x ∈ a :: pick g l := eq ▸ h
      cases mem with
      | head => exact ⟨.head _, yes⟩
      | tail _ prev => exact ⟨.tail _ (ih prev).1, (ih prev).2⟩
    · have eq : pick g (a :: l) = pick g l := ite_eq_right yes
      have got := ih (eq ▸ h)
      exact ⟨.tail _ got.1, got.2⟩

theorem include_point {x : X} {g : X → Bool} {l : List X} (h : x ∈ l) (hg : g x = true) :
    x ∈ pick g l := by
  induction h with
  | @head tail =>
    have eq : pick g (x :: tail) = x :: pick g tail := ite_eq_left hg
    exact eq.symm ▸ (List.Mem.head (pick g tail))
  | @tail a tail _ ih =>
    by_cases yes : g a = true
    · have eq : pick g (a :: tail) = a :: pick g tail := ite_eq_left yes
      exact eq.symm ▸ (List.Mem.tail a ih)
    · have eq : pick g (a :: tail) = pick g tail := ite_eq_right yes
      exact eq.symm ▸ ih

theorem compact (g : X → Bool) (l : List X) : (pick g l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    by_cases yes : g a = true
    · have eq : pick g (a :: l) = a :: pick g l := ite_eq_left yes
      exact eq.symm ▸ (show (a :: pick g l).length ≤ (a :: l).length from Nat.succ_le_succ ih)
    · have eq : pick g (a :: l) = pick g l := ite_eq_right yes
      exact eq.symm ▸ (show (pick g l).length ≤ (a :: l).length from Nat.le_succ_of_le ih)

def active (i : Nat) (b : Word n → Bool) (v : Bool) (x : Word n) :=
  decide (wt x = i) && decide (b x = v)

def side (i : Nat) (b : Word n → Bool) (v : Bool) :=
  pick (active i b v) (words n)

theorem side_size (i : Nat) (b : Word n → Bool) (v : Bool) :
    (side i b v).length ≤ 2^n :=
  Nat.le_trans (compact _ _) (Nat.le_of_eq (word_count n))

theorem side_spec {v : Bool} {x : Word n} (h : x ∈ side i b v) :
    wt x = i ∧ b x = v :=
  have payload := (and_bit _ _).mpr (picked h).2
  ⟨(truth _).mp payload.1, (truth _).mp payload.2⟩

theorem sub_of_same {x y : Word n} (h : Same x y) : Sub x y :=
  fun j yes => (h j).symm.trans yes

theorem respect {x y : Word n} (mono : Increasing f) (label : ∀ z, f z ↔ b z = true)
    (h : Same x y) : b x = b y :=
  bool_agree <| (label x).symm.trans <| Iff.trans
    ⟨mono x y (sub_of_same h), mono y x (sub_of_same (fun j => (h j).symm))⟩
    (label y)

theorem side_contains (mono : Increasing f) (label : ∀ z, f z ↔ b z = true)
    {x : Word n} (atI : wt x = i) : ∃ y ∈ side i b (b x), Same y x := by
  obtain ⟨y, mem, same⟩ := representatives x
  have eq : wt y = i := (weight_eq (positions n) (fun j _ => same j)).trans atI
  have here : active i b (b x) y = true :=
    (and_bit _ _).mp ⟨(truth _).mpr eq, (truth _).mpr (respect mono label same)⟩
  exact ⟨y, include_point mem here, same⟩

def EasyLayer (i s : Nat) (f : Word n → Prop) :=
  ∃ g, Fits s g ∧ ∀ x, wt x = i → (f x ↔ g x = true)

theorem from_representatives (mono : Increasing f) (label : ∀ z, f z ↔ b z = true)
    {g : Word n → Bool} (fit : Fits s g)
    (yes : ∀ x ∈ side i b true, g x = true)
    (no : ∀ x ∈ side i b false, g x = false) :
    EasyLayer i s f := by
  refine ⟨g, fit, ?_⟩
  intro x hx
  obtain ⟨y, mem, same⟩ := side_contains mono label hx
  have out : g y = b x := by
    cases eq : b x with
    | true => exact yes y (eq ▸ mem)
    | false => exact no y (eq ▸ mem)
  have gy : g y = g x :=
    fit.elim fun _ test => bool_agree
      ⟨test.2.increasing (sub_of_same same),
       test.2.increasing (sub_of_same (fun j => (same j).symm))⟩
  exact (label x).trans (bit_congr (out.symm.trans gy))

def easyCost (n s k : Nat) := countCost (Vote.rounds (k+k) n) (extra n s)

theorem dichotomy (mono : Increasing f) (labelled : Labelled f)
    (hk : 0 < k) (s i : Nat) :
    EasyLayer i (easyCost n s k) f ∨ PairAt s k f := by
  obtain ⟨b, label⟩ := labelled
  have pos : 0 < k+k := Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
  rcases Vote.pair_choice pos (extra n s)
      (side_size i b true) (side_size i b false) with small | close
  · obtain ⟨g, fit, yes, no⟩ := small
    exact .inl (from_representatives mono label fit yes no)
  obtain ⟨B, C, e, src, dst, len, within, budget⟩ := close
  exact .inr (two_way (i := i) (fun x h => (side_spec (src x h)).1)
    (fun x h => (side_spec (dst x h)).1) len
    (fun x h => (label x).mpr (side_spec (src x h)).2)
    (fun x h yes => Bool.noConfusion (((label x).mp yes).symm.trans
      (side_spec (dst x h)).2)) within budget)

end PNP.Pure.Cycle

#print axioms PNP.Pure.Cycle.side_contains
#print axioms PNP.Pure.Cycle.from_representatives
#print axioms PNP.Pure.Cycle.dichotomy
