import PNP.PurePeakParse

/-!
# Building a record by remembering completed gates
-/

namespace PNP.Pure.Tape.Peak.Count

open TraceBound Lift

variable {n m d k i j a b : Nat}

variable {x y t : Form} {pool seen temp rest last : Bank} {u v w : List Bool}


def Safe (pool seen : Bank) :=
  List.Pairwise (fun a b => a ≠ b) seen ∧ ∀ t ∈ seen, t ∈ pool

theorem within {l : Bank} (unique : List.Pairwise (fun a b => a ≠ b) l) (pool : Bank)
    (cover : ∀ t ∈ l, t ∈ pool) : l.length ≤ pool.length := by
  induction unique generalizing pool with
  | nil => exact Nat.zero_le _
  | @cons h tail diff _ ih =>
    obtain ⟨rest,sz,all⟩ := CrossCount.remove_one (cover h (.head _))
    have small := ih rest (fun t ht => all t (cover t (.tail _ ht)) (diff _ ht))
    exact Nat.le_trans (Nat.succ_le_succ small) (Nat.le_of_eq sz)

theorem Safe.size (h : Safe pool seen) : seen.length ≤ pool.length := within h.1 _ h.2

theorem Safe.cons (h : Safe pool seen) (member : x ∈ pool) (fresh : x ∉ seen) :
    Safe pool (x::seen) := by
  refine ⟨.cons (fun _ ht e => fresh (e.symm ▸ ht)) h.1,?_⟩
  intro y sy
  cases sy with
  | head => exact member
  | tail _ t => exact h.2 _ t

theorem found (x : Form) (seen : Bank) : x ∈ seen ∨ x ∉ seen := by
  induction seen with
  | nil => exact .inr fun h => by cases h
  | cons y ys ih =>
    cases decEq x y with
    | isTrue e => subst y; exact .inl (.head _)
    | isFalse ne =>
      rcases ih with yes | no
      · exact .inl (.tail _ yes)
      · refine .inr ?_
        intro mem
        cases mem with
        | head => exact ne rfl
        | tail _ h => exact no h

theorem Packed.recent (h : Packed n d seen x rest u) :
    ∀ t ∈ rest, t ∈ seen ∨ height t ≤ height x := by
  induction h with
  | ref _ _ => exact fun _ hit => .inl hit
  | @fork b c e p q g o l r _ _ left right =>
    intro t hit
    cases hit with
    | head => exact .inr (Nat.le_refl _)
    | tail _ old =>
      rcases right t old with before | lo
      · rcases left t before with first | hi
        · exact .inl first
        · exact .inr (Nat.le_succ_of_le (Nat.le_trans hi (Nat.le_add_right _ _)))
      · exact .inr (Nat.le_succ_of_le (Nat.le_trans lo (Nat.le_add_left _ _)))

theorem build (width : n+2+pool.length ≤ 2^d) (valid : Valid n pool x) (safe : Safe pool seen) :
    ∃ (out : Bank) (code : List Bool), Packed n d seen x out code ∧ Safe pool out := by
  induction x generalizing seen with
  | pin i =>
    have pin : i < n+2 := valid
    have lt := Nat.lt_of_lt_of_le pin (Nat.le_trans (Nat.le_add_right _ _) width)
    exact ⟨_,_,.ref (.direct pin) lt,safe⟩
  | gate g o a b left right =>
    let z := Form.gate g o a b
    rcases found z seen with before | fresh
    · obtain ⟨i,small,index⟩ := locate before
      have lt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le small safe.size) _) width
      exact ⟨_,_,.ref (.old index) lt,safe⟩
    · obtain ⟨mid,l,c,good⟩ := left valid.2.1 safe
      obtain ⟨out,r,e,done⟩ := right valid.2.2 good
      have new : z ∉ out := by
        intro hit
        rcases e.recent z hit with old | low
        · rcases c.recent z old with same | small
          · exact fresh same
          · exact Nat.not_lt_of_ge small (Nat.lt_succ_of_le (Nat.le_add_right _ _))
        · exact Nat.not_lt_of_ge low (Nat.lt_succ_of_le (Nat.le_add_left _ _))
      exact ⟨_,_,.fork (g := g) (o := o) c e,done.cons valid.1 new⟩

def space (d k : Nat) := (d+4)*k+(d+1)

theorem space_fork (d k j : Nat) :
    space d k + space d j + 3 = space d (k+j+1) := by
  unfold space
  rw [Nat.mul_succ,Nat.mul_add]
  have move (a b : Nat) : a+(d+1)+(b+(d+1))+3 = a+b+(d+4)+(d+1) := by
    rw [Nat.add_assoc (a+(d+1)) (b+(d+1)) 3]
    change a+(d+1)+(b+(d+4)) = _
    rw [Nat.add_assoc a (d+1),Nat.add_comm (d+1) (b+(d+4)),
      ← Nat.add_assoc a _ (d+1),← Nat.add_assoc a b]
  exact move _ _

theorem Packed.measure (h : Packed n d seen t rest u) :
    ∃ k, rest.length = seen.length+k ∧ u.length = space d k := by
  induction h with
  | @ref b i t _ _ =>
    exact ⟨0,rfl,(congrArg Nat.succ (field_length (dig i) d)).trans (Nat.zero_add (d+1)).symm⟩
  | @fork b c e p q g o l r _ _ left right =>
    obtain ⟨k,used,len⟩ := left
    obtain ⟨j,extra,more⟩ := right
    refine ⟨k+j+1,congrArg Nat.succ (extra.trans ?_),?_⟩
    · exact (congrArg (fun a => a+j) used).trans (Nat.add_assoc _ _ _)
    · change (l++r).length+3 = _
      rw [append_size,len,more,space_fork]

theorem compression (p : Program (Fin n)) (small : p.size ≤ k)
    (room : n+2+k ≤ 2^d) :
    ∃ f out u, Packed n d [] f out u ∧ u.length ≤ space d k ∧
      ∀ x : Word n, run x f = output p x := by
  obtain ⟨pool,f,sz,graph,ok⟩ := graph p
  have fit := Nat.le_trans (Nat.le_of_eq sz) small
  have width := Nat.le_trans (Nat.add_le_add_left fit _) room
  obtain ⟨rest,u,c,safe⟩ := build width graph (seen := []) ⟨.nil,fun _ hit => by cases hit⟩
  obtain ⟨j,bound,exactSize⟩ := c.measure
  have cap := Nat.le_trans (Nat.le_of_eq (bound.trans (Nat.zero_add _)).symm)
    (Nat.le_trans safe.size fit)
  exact ⟨f,rest,u,c,Nat.le_trans (Nat.le_of_eq exactSize)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _),ok⟩

end PNP.Pure.Tape.Peak.Count

#print axioms PNP.Pure.Tape.Peak.Count.within
#print axioms PNP.Pure.Tape.Peak.Count.Safe.size
#print axioms PNP.Pure.Tape.Peak.Count.Safe.cons
#print axioms PNP.Pure.Tape.Peak.Count.found
#print axioms PNP.Pure.Tape.Peak.Count.Packed.recent
#print axioms PNP.Pure.Tape.Peak.Count.build
#print axioms PNP.Pure.Tape.Peak.Count.space_fork
#print axioms PNP.Pure.Tape.Peak.Count.Packed.measure
#print axioms PNP.Pure.Tape.Peak.Count.compression
