import PNP.PurePeakPack

/-!
# Counting compressed programs

There are exactly two choices per bit of a fixed-length string.
Different functions require different strings, even after extending
a short record by arbitrary trailing bits.
-/

namespace PNP.Pure.Tape.Peak.Count

open TraceBound Lift

variable {n m d k i j a b : Nat}

variable {u : List Bool}


def tapes : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (tapes k).map (List.cons false) ++ (tapes k).map (List.cons true)

theorem number_tapes (k : Nat) : (tapes k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (append_size _ _).trans ((add_eq ((mapped_length _ _).trans ih)
      ((mapped_length _ _).trans ih)).trans (Nat.mul_two _).symm)

theorem push_tape (b : Bool) (mem : u ∈ tapes k) : b::u ∈ tapes (k+1) := by
  cases b
  · exact List.mem_append_left _ (mapped_mem _ mem)
  · exact List.mem_append_right _ (mapped_mem _ mem)

theorem tapes_exist (k : Nat) : ∃ v, v ∈ tapes k := by
  induction k with
  | zero => exact ⟨[],.head _⟩
  | succ _ ih => exact ih.elim fun _ mem => ⟨_,push_tape false mem⟩

theorem pad (le : u.length ≤ k) : ∃ t, u ++ t ∈ tapes k := by
  induction u generalizing k with
  | nil => exact tapes_exist _
  | cons b u ih =>
    cases k with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ k =>
      obtain ⟨t,hit⟩ := ih (Nat.le_of_succ_le_succ le)
      exact ⟨t,push_tape b hit⟩

def Represents (n d : Nat) (x : Word (2^n)) (tape : List Bool) :=
  ∃ f out u tail, Packed n d [] f out u ∧ tape = u ++ tail ∧
    ∀ y : Word n, run y f = stream x (value y)

theorem Represents.same {x y : Word (2^n)} (a : Represents n d x u) (b : Represents n d y u) :
    Same x y := by
  obtain ⟨f,_,_,_,p,e,read⟩ := a
  obtain ⟨g,_,_,_,q,h,other⟩ := b
  have same := (p.unique q (e.symm.trans h)).1
  subst g
  intro i
  let z : Word n := fun j => dig i.val j.val
  have kv : value z = i.val := Binary.value_dig n i.val i.isLt
  have eq := (read z).symm.trans (other z)
  rw [kv] at eq
  exact (in_word x i.isLt).symm.trans (eq.trans (in_word y i.isLt))

theorem records {x : Word (2^n)} (width : n+2+k ≤ 2^d) (small : Fits n (stream x) k) :
    ∃ t ∈ tapes (space d k), Represents n d x t := by
  obtain ⟨p,low,same⟩ := small
  obtain ⟨f,out,u,h,le,read⟩ := compression p low width
  obtain ⟨v,mem⟩ := pad le
  exact ⟨_,mem,f,out,u,v,h,rfl,fun y => (read y).trans (same y)⟩

def Missing (n k : Nat) (x : Word (2^n)) := ¬Fits n (stream x) k

theorem exceptions (width : n+2+k ≤ 2^d) : CrossCount.Exceptions (Missing n k) (2^(space d k)) :=
  ⟨_,tapes (space d k),Represents n d,Nat.le_of_eq (number_tapes _),
    fun x => (fits_cases n (stream x) k).elim (fun h => .inr (records width h)) .inl,
    fun _ _ _ => Represents.same⟩

theorem many_hard (width : n+2+k ≤ 2^d) :
    ∃ good : List (Word (2^n)), CrossCount.Distinct good ∧
      (∀ x ∈ good, Missing n k x) ∧ 2^(2^n) ≤ good.length+2^(space d k) := by
  obtain ⟨l,nodup,all,size⟩ := CrossCount.many (exceptions width)
  exact ⟨l,nodup,fun x h => (all x h).2,size⟩

theorem powers (lo : i < j) : 2^i < 2^j := by
  have step : 2^i < 2^(i+1) := by
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.lt_add_of_pos_right (Nat.pow_pos (Nat.zero_lt_succ 1))
  exact Nat.lt_of_lt_of_le step (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) lo)

theorem some_hard (width : n+2+k ≤ 2^d) (gap : space d k < 2^n) :
    ∃ x : Word (2^n), Missing n k x := by
  obtain ⟨x,_,miss⟩ := CrossCount.exists_word (exceptions width)
    (powers gap)
  exact ⟨x,miss⟩

theorem lower {F : Family} (top : Hardest F n) {p : Program (Fin n)}
    (ok : Solves p (F n)) (width : n+2+p.size ≤ 2^d) :
    2^n ≤ space d p.size := by
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨x,miss⟩ := some_hard width small
  exact miss (top p ok (stream x))

end PNP.Pure.Tape.Peak.Count

#print axioms PNP.Pure.Tape.Peak.Count.number_tapes
#print axioms PNP.Pure.Tape.Peak.Count.push_tape
#print axioms PNP.Pure.Tape.Peak.Count.tapes_exist
#print axioms PNP.Pure.Tape.Peak.Count.pad
#print axioms PNP.Pure.Tape.Peak.Count.Represents.same
#print axioms PNP.Pure.Tape.Peak.Count.records
#print axioms PNP.Pure.Tape.Peak.Count.exceptions
#print axioms PNP.Pure.Tape.Peak.Count.many_hard
#print axioms PNP.Pure.Tape.Peak.Count.powers
#print axioms PNP.Pure.Tape.Peak.Count.some_hard
#print axioms PNP.Pure.Tape.Peak.Count.lower
