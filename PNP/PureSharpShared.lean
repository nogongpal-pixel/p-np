import PNP.PureSharpView

/-!
# A linear circuit upper bound at the short address width

A single circuit serves every input word of length n. The three
nonzero tags use a fixed number of order and equality tests.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp.Scan

open Universal Universal.TableauProof

variable {r n j : Nat}

theorem solid_read (b : Bool) (low : j < n+n) :
    uniformWord n b ⟨j,low⟩ = b := by
  if first : j < n then
    exact append_left (solid n b) (solid n b) ⟨j,first⟩
  else
    obtain ⟨k,add⟩ := Nat.le.dest (Nat.le_of_not_lt first)
    subst j
    exact append_right (solid n b) (solid n b) k (Nat.lt_of_add_lt_add_left low)

theorem sample_uniform (pos : 0 < n) (b : Bool) (t j : Nat) :
    (machine.after (uniformWord n b) t).cells j = sample (n+n) t j (machine.code b) := by
  rw [(history (uniformWord n b) (Nat.lt_add_right _ pos) t).2.2]
  if low : j < n+n then
    have eq : (machine.load (uniformWord n b)).cells j = machine.code b :=
      (dite_eq_left low).trans (congrArg machine.code (solid_read b low))
    rw [eq]
  else
    unfold sample
    rw [ite_eq_right low,ite_eq_right low]

theorem slot_cost (labels : 5 ≤ top (r+1)) (len : n+n ≤ top (r+1))
    (pos : 0 < n) (b : Bool) :
    Sized r (pins (r := r)) (fun z => uniform n b 3 z.time z.col z.sym 0 0) 128 := by
  apply (sample_cost labels len (machine.code b)).agree
  intro z
  exact congrArg (fun a => z.sym == Index.symbolIndex machine a)
    (sample_uniform pos b _ _).symm

theorem head_cost (len : n+n ≤ top (r+1)) (pos : 0 < n) :
    Sized r (pins (r := r)) (fun z => uniform n false 2 z.time z.col z.sym 0 0) 46 := by
  apply (position_cost len).agree
  intro z
  exact congrArg (fun i => z.col == i)
    (history (uniformWord n false) (Nat.lt_add_right _ pos) z.time).2.1.symm

theorem state_cost (labels : 5 ≤ top (r+1)) (len : (n+n)*2 ≤ top (r+1)) (pos : 0 < n) :
    Sized r (pins (r := r)) (fun z => uniform n false 1 z.time z.col z.sym 0 0) 114 := by
  apply (status_cost labels len).agree
  intro z
  exact congrArg (fun q => z.col == Index.stateIndex machine q)
    (history (uniformWord n false) (Nat.lt_add_right _ pos) z.time).1.symm

theorem tag_dispatch (n tag t i a : Nat) :
    (if tag = 1 then uniform n false 1 t i a 0 0
     else if tag = 2 then uniform n false 2 t i a 0 0
     else if tag = 3 then uniform n false 3 t i a 0 0 || uniform n true 3 t i a 0 0
     else false) = joined n tag t i a 0 0 := by
  match tag with
  | 0 => exact (empty_stream n t).symm
  | 1 | 2 | 3 | _+4 => rfl

theorem short_shared (labels : 5 ≤ top (r+1)) (len : (n+n)*2 ≤ top (r+1))
    (pos : 0 < n) :
    ∃ p : Program (Pin r), p.size ≤ 519*(r+1) ∧
      ∀ tag t i a, tag < 4 → t ≤ top (r+1) → i ≤ top (r+1) → a ≤ 5 →
        decode p tag t i a 0 0 = joined n tag t i a 0 0 := by
  have moderate := Nat.le_trans (Nat.le_add_right (n+n) (n+n))
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_two _).symm) len)
  have state := state_cost labels len pos
  have head := head_cost moderate pos
  have cell := (slot_cost labels moderate pos false).or (slot_cost labels moderate pos true)
  have d := tag_digits r
  have col := d.branch (Digits.fixed _ (Nat.le_trans (by decide : 3 ≤ 5) labels))
    cell (Sized.literal r _ false)
  have mid := d.branch (Digits.fixed _ (Nat.le_trans (by decide : 2 ≤ 5) labels)) head col
  have all := d.branch (Digits.fixed _ (Nat.le_trans (by decide : 1 ≤ 5) labels)) state mid
  obtain ⟨p,cost,read⟩ := all
  refine ⟨p,cost,?_⟩
  intro tag t i a ht he hi ha
  have bound := Nat.le_trans (Nat.le_of_lt_succ ht) (Nat.le_trans (by decide : 3 ≤ 5) labels)
  let z : View r := ⟨tag,t,i,a,bound,he,hi,Nat.le_trans ha labels⟩
  exact (read z).trans (tag_dispatch _ _ _ _ _)

end PNP.Pure.Tape.TraceBound.Sharp.Scan

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.solid_read
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.sample_uniform
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.slot_cost
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.head_cost
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.state_cost
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.tag_dispatch
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.short_shared
