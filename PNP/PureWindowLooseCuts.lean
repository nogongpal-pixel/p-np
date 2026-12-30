import PNP.PureWindowLooseReader

/-!
# Short distinguishing words for two finite readers

For a shortest distinguishing word, each suffix separates the current
pair of states but no earlier pair. Identifying the two endpoints of
the first pair leaves all later separations intact. Counting the remaining
vertices gives an additive bound in the two state counts.
-/

namespace PNP.Pure.Tape.Window.Loose

section Contraction

variable {S : Type} [DecidableEq S]

def omitState (q : S) : List S → List S
  | [] => []
  | a :: l => if a = q then l else a :: omitState q l

theorem omit_length {q : S} {l : List S} (h : q ∈ l) :
    (omitState q l).length + 1 = l.length := by
  induction l with
  | nil => exact nomatch h
  | cons a l ih =>
    by_cases eq : a = q
    · have cut : omitState q (a :: l) = l := ite_eq_left eq
      exact congrArg (fun r => r.length+1) cut
    · have cut : omitState q (a :: l) = a :: omitState q l := ite_eq_right eq
      exact (congrArg (fun r => r.length+1) cut).trans
        (congrArg Nat.succ (ih (Uniform.tail h (Ne.symm eq))))

theorem omit_keeps {q a : S} {l : List S} (ne : a ≠ q) (h : a ∈ l) :
    a ∈ omitState q l := by
  induction l with
  | nil => exact nomatch h
  | cons b l ih =>
    by_cases eq : b = q
    · have cut : omitState q (b :: l) = l := ite_eq_left eq
      exact cut.symm ▸ Uniform.tail h (fun same => ne (same.trans eq))
    · have cut : omitState q (b :: l) = b :: omitState q l := ite_eq_right eq
      rw [cut]
      cases h with
      | head => exact .head _
      | tail _ m => exact .tail _ (ih m)

def Splits (l : List S) (a d : Nat → S) (n : Nat) :=
  ∀ i, i < n → a i ∈ l ∧ d i ∈ l ∧
    ∃ test : S → Bool, test (a i) ≠ test (d i) ∧ ∀ j, j < i → test (a j) = test (d j)

theorem cut_bound : ∀ n, ∀ (l : List S) (a d : Nat → S) (root : S),
    root ∈ l → Splits l a d n → n+1 ≤ l.length := by
  intro n
  induction n with
  | zero =>
    intro l _ _ _ mem _
    cases l with
    | nil => exact nomatch mem
    | cons => exact Nat.succ_le_succ (Nat.zero_le _)
  | succ n ih =>
    intro l a d _ _ split
    obtain ⟨first,next,check,ne,_⟩ := split 0 (Nat.zero_lt_succ _)
    have diff : a 0 ≠ d 0 := fun eq => ne (congrArg check eq)
    let merge := fun z : S => if z = d 0 then a 0 else z
    have kept := omit_keeps diff first
    have inside : ∀ z ∈ l, merge z ∈ omitState (d 0) l := by
      intro z mem
      by_cases eq : z = d 0
      · exact (show merge z = a 0 from ite_eq_left eq).symm ▸ kept
      · exact (show merge z = z from ite_eq_right eq).symm ▸ omit_keeps eq mem
    have rest : Splits (omitState (d 0) l)
        (fun i => merge (a (i+1))) (fun i => merge (d (i+1))) n := by
      intro i hi
      obtain ⟨p,q,f,sep,old⟩ := split (i+1) (Nat.succ_lt_succ hi)
      have preserve : ∀ z, f (merge z) = f z := by
        intro z
        by_cases eq : z = d 0
        · exact (congrArg f (show merge z = a 0 from ite_eq_left eq)).trans
            ((old 0 (Nat.zero_lt_succ i)).trans (congrArg f eq.symm))
        · exact congrArg f (ite_eq_right eq)
      exact ⟨inside _ p,inside _ q,f,fun eq =>
        sep ((preserve _).symm.trans (eq.trans (preserve _))),
        fun j hj => (preserve _).trans ((old _ (Nat.succ_lt_succ hj)).trans (preserve _).symm)⟩
    exact Nat.le_trans (Nat.succ_le_succ (ih _ _ _ _ kept rest)) (Nat.le_of_eq (omit_length next))

end Contraction

def splice (x : Bits) (j : Nat) (y : Bits) : Bits :=
  fun r => if r < j then x r else y (r-j)

def suffix (x : Bits) (j : Nat) : Bits := fun i => x (j+i)

theorem splice_at (x y : Bits) (j k : Nat) : splice x j y (j+k) = y k := by
  have sub : j+k-j = k := by
    induction j with
    | zero => exact Nat.zero_add _
    | succ j ih =>
      exact (congrArg (fun z => z-(j+1)) (Nat.succ_add _ _)).trans
        ((Nat.succ_sub_succ_eq_sub _ _).trans ih)
  exact (ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right _ _))).trans (congrArg y sub)

variable {R S : Type} (A : Reader R) (B : Reader S)

theorem Reader.spliced (x y : Bits) (j k : Nat) :
    A.walk A.first (splice x j y) (j+k) = A.walk (A.walk A.first x j) y k := by
  induction k with
  | zero => exact A.walk_agree _ (fun _ lt => ite_eq_left lt)
  | succ k ih =>
    change A.next (A.walk A.first (splice x j y) (j+k)) (splice x j y (j+k)) =
      A.next (A.walk (A.walk A.first x j) y k) (y k)
    exact congr (congrArg A.next ih) (splice_at x y j k)

theorem Reader.after_prefix (x : Bits) (j k : Nat) :
    A.walk A.first x (j+k) = A.walk (A.walk A.first x j) (suffix x j) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun q => A.next q (x (j+k))) ih

def joint : List (Sum R S) :=
  A.states.map Sum.inl ++ B.states.map Sum.inr

theorem joint_length :
    (joint A B).length = A.states.length + B.states.length :=
  (append_size _ _).trans (add_eq (mapped_length _ _) (mapped_length _ _))

theorem joint_contains : ∀ q, q ∈ joint A B
  | .inl q => List.mem_append_left _ (mapped_mem _ (A.all q))
  | .inr q => List.mem_append_right _ (mapped_mem _ (B.all q))

def testTail (x : Bits) (k : Nat) : Sum R S → Bool
  | .inl q => A.out (A.walk q x k)
  | .inr q => B.out (B.walk q x k)

theorem distinguish {n : Nat} {x : Bits} (diff : A.value x n ≠ B.value x n)
    (earlier : ∀ j, j < n → ∀ y, A.value y j = B.value y j) :
    n + 2 ≤ A.states.length + B.states.length := by
  let l := joint A B
  let a := fun j => (Sum.inl (A.walk A.first x j) : Sum R S)
  let d := fun j => (Sum.inr (B.walk B.first x j) : Sum R S)
  letI := A.eq
  letI := B.eq
  refine Nat.le_trans (cut_bound (n+1) l a d _ (joint_contains A B (a 0)) ?_)
    (Nat.le_of_eq (joint_length A B))
  intro i low
  have rest : ∃ k, i+k = n := by
    have le := Nat.le_of_lt_succ low
    clear low diff earlier
    induction le with
    | refl => exact ⟨0,rfl⟩
    | step _ ih => exact ih.elim fun k eq => ⟨k+1,congrArg Nat.succ eq⟩
  obtain ⟨k,eq⟩ := rest
  refine ⟨joint_contains A B _,joint_contains A B _,testTail A B (suffix x i) k,?_,?_⟩
  · intro same
    have pair : A.value x (i+k) = B.value x (i+k) :=
      (congrArg A.out (A.after_prefix x i k)).trans (same.trans
        (congrArg B.out (B.after_prefix x i k)).symm)
    exact diff (eq ▸ pair)
  · intro j lt
    have short : j+k < n := Nat.lt_of_lt_of_le (Nat.add_lt_add_right lt k) (Nat.le_of_eq eq)
    exact (congrArg A.out (A.spliced x (suffix x i) j k)).symm.trans
      ((earlier _ short (splice x j (suffix x i))).trans
        (congrArg B.out (B.spliced x (suffix x i) j k)))

theorem Reader.extend {F : Family} {b : Nat} (ha : A.Fits F b) (hb : B.Fits F b)
    (size : A.states.length + B.states.length ≤ b+2) :
    ∀ n x, A.value x n = B.value x n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x
    by_cases le : n ≤ b
    · exact (A.initial_value x n).symm.trans <|
        (bool_agree ((ha n le (initial x n)).symm.trans (hb n le _))).trans (B.initial_value x n)
    · exact match Bool.decEq (A.value x n) (B.value x n) with
      | .isTrue same => same
      | .isFalse diff => False.elim (Nat.not_lt_of_ge
          (Nat.le_trans (distinguish A B diff ih) size)
          (Nat.add_lt_add_right (Nat.lt_of_not_le le) 2))

end PNP.Pure.Tape.Window.Loose

#print axioms PNP.Pure.Tape.Window.Loose.omit_length
#print axioms PNP.Pure.Tape.Window.Loose.omit_keeps
#print axioms PNP.Pure.Tape.Window.Loose.cut_bound
#print axioms PNP.Pure.Tape.Window.Loose.splice_at
#print axioms PNP.Pure.Tape.Window.Loose.Reader.spliced
#print axioms PNP.Pure.Tape.Window.Loose.Reader.after_prefix
#print axioms PNP.Pure.Tape.Window.Loose.joint_length
#print axioms PNP.Pure.Tape.Window.Loose.joint_contains
#print axioms PNP.Pure.Tape.Window.Loose.distinguish
#print axioms PNP.Pure.Tape.Window.Loose.Reader.extend
