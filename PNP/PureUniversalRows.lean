import PNP.PureChoice
import PNP.PureSlice
import PNP.PureUniversalThreshold

/-!
# One index fixed before all the windows

A natural number selects both a frame and an entry in its finite
list. Out-of-range indices fail at every window. The certificate for
equality fixes the entry before the quantifier over window sizes.
-/

namespace PNP.Pure.Tape.Universal

open Window Window.Choice Roster

variable {F : Family} {g : (n : Nat) → Word n → Bool}
  {i j a b : Nat} {r s : Frame}

def observe : List Entry → Nat → (Entry → Bool) → Bool
  | [], _, _ => false
  | e::_, 0, f => f e
  | _::es, k+1, f => observe es k f

theorem observe_mem {es : List Entry} {e : Entry} (he : e ∈ es) :
    ∃ k, ∀ f, observe es k f = f e := by
  induction he with
  | head => exact ⟨0,fun _ => rfl⟩
  | tail _ _ ih =>
    obtain ⟨k,ok⟩ := ih
    exact ⟨k+1,ok⟩

theorem observed (es : List Entry) (k : Nat) :
    (∀ f, observe es k f = false) ∨
      ∃ e ∈ es, ∀ f, observe es k f = f e := by
  induction es generalizing k with
  | nil => exact .inl fun _ => rfl
  | cons e es ih =>
    cases k with
    | zero => exact .inr ⟨e,.head _,fun _ => rfl⟩
    | succ k =>
      rcases ih k with no | ⟨d,mem,eq⟩
      · exact .inl no
      · exact .inr ⟨d,.tail _ mem,eq⟩

def row (g : (n : Nat) → Word n → Bool) (j b : Nat) :=
  let (d,k) := Index.unpack j
  observe (entries (budget d).cap) k (fun e => testBit (budget d) g e b)

theorem row_pack (g : (n : Nat) → Word n → Bool) (d k b : Nat) :
    row g (Index.pack d k) b =
      observe (entries (budget d).cap) k (fun e => testBit (budget d) g e b) :=
  congrArg (fun z : Nat × Nat =>
    observe (entries (budget z.1).cap) z.2 (fun e => testBit (budget z.1) g e b))
    (Index.unpack_pack d k)

theorem row_down (lab : Labels F g) (le : a ≤ b) (ok : row g j b = true) :
    row g j a = true := by
  let d := (Index.unpack j).1
  let k := (Index.unpack j).2
  rcases observed (entries (budget d).cap) k with no | ⟨e,_,eq⟩
  · exact (Bool.noConfusion ((no _).symm.trans ok))
  · exact (eq _).trans (test_decreases lab (budget d) e le ((eq _).symm.trans ok))

theorem index_fixed (lab : Labels F g) (all : ∀ b, row g j b = true) :
    Fixed (budget (Index.unpack j).1) F := by
  let d := (Index.unpack j).1
  let k := (Index.unpack j).2
  rcases observed (entries (budget d).cap) k with no | ⟨e,mem,eq⟩
  · exact Bool.noConfusion ((no _).symm.trans (all 0))
  · exact (selected_iff lab).mp ⟨e,mem,fun b => (eq _).symm.trans (all b)⟩

theorem fixed_index (lab : Labels F g) (fixed : Fixed (budget i) F) :
    ∃ j, ∀ b, row g j b = true := by
  obtain ⟨e,mem,all⟩ := (selected_iff lab).mpr fixed
  obtain ⟨k,eq⟩ := observe_mem mem
  exact ⟨Index.pack i k,fun b => (row_pack g i k b).trans ((eq _).trans (all b))⟩

theorem larger (fixed : Fixed r F) (le : Below r s) : Fixed s F := by
  obtain ⟨Q,Γ,M,size,ok⟩ := fixed
  refine ⟨Q,Γ,M,⟨Nat.le_trans size.1 le.1,Nat.le_trans size.2 le.1⟩,?_⟩
  intro n x
  have eq := M.stable x (ok n x).1 (le.2 n)
  exact ⟨(congrArg M.halted eq).trans (ok n x).1,
    (ok n x).2.trans (bit_congr (congrArg M.accept eq).symm)⟩

theorem rows_iff (lab : Labels F g) : InP F ↔ ∃ j, ∀ b, row g j b = true := by
  constructor
  · rintro ⟨Q,Γ,M,p,poly,dec⟩
    let r : Frame := ⟨M.states.length+M.symbols.length,p,poly⟩
    have fixed : Fixed r F := ⟨Q,Γ,M,⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩,dec⟩
    obtain ⟨d,le⟩ := Window.covered r
    exact fixed_index lab (larger fixed le)
  · rintro ⟨_,all⟩
    exact fixed_in_p (index_fixed lab all)

theorem equality_row (u : Complete F) (lab : Labels F g) :
    PeqNP ↔ ∃ j, ∀ b, row g j b = true :=
  u.equality.trans (rows_iff lab)

theorem separation_row (u : Complete F) (lab : Labels F g) :
    ¬PeqNP ↔ ∀ j, ¬ ∀ b, row g j b = true :=
  ⟨fun no j all => no ((equality_row u lab).mpr ⟨j,all⟩),
   fun fail eq => ((equality_row u lab).mp eq).elim fail⟩

end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.observe_mem
#print axioms PNP.Pure.Tape.Universal.observed
#print axioms PNP.Pure.Tape.Universal.row_pack
#print axioms PNP.Pure.Tape.Universal.row_down
#print axioms PNP.Pure.Tape.Universal.index_fixed
#print axioms PNP.Pure.Tape.Universal.fixed_index
#print axioms PNP.Pure.Tape.Universal.larger
#print axioms PNP.Pure.Tape.Universal.rows_iff
#print axioms PNP.Pure.Tape.Universal.equality_row
#print axioms PNP.Pure.Tape.Universal.separation_row
