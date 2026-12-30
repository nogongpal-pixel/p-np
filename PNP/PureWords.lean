import PNP.PureVerifier

/-!
# A finite family of representatives for binary inputs

Function equality is unnecessary. Every word has a pointwise-equal
representative and programs respect that relation.
-/

namespace PNP.Pure.Tape

variable {n m : Nat} {W : Type}

def Same (x y : Input W) := ∀ i, x i = y i

theorem same_extend {x y : Input W} {b c : Bool} (h : Same x y) (e : b = c) :
    Same (extend x b) (extend y c) :=
  fun | none => e | some i => h i

theorem program_respects (p : Program W) {x y : Input W} (h : Same x y) :
    output p x = output p y := by
  induction p with
  | output i => exact h i
  | const _ _ ih => exact ih (same_extend h rfl)
  | gate op i j _ ih =>
    exact ih (same_extend h (congr (congrArg (combine op) (h i)) (h j)))
  | inv i _ ih => exact ih (same_extend h (congrArg Bool.not (h i)))

theorem same_snoc {x y : Word n} {b c : Bool} (h : Same x y) (eq : b = c) :
    Same (snoc x b) (snoc y c) :=
  fun i => by
    by_cases lt : i.val < n
    · exact (dite_eq_left lt).trans ((h ⟨i.val,lt⟩).trans (snoc_start y c _ lt).symm)
    · have out : snoc y c i = c := dite_eq_right lt
      exact (dite_eq_right lt).trans (eq.trans out.symm)

theorem same_append {x x' : Word n} {y y' : Word m} (h : Same x x') (hy : Same y y') :
    Same (append x y) (append x' y') := by
  induction m with
  | zero => exact h
  | succ m ih =>
    exact same_snoc (ih (y := initWord y) (y' := initWord y')
      (fun i => hy ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (hy (last m))

def words : (n : Nat) → Batch (Fin n)
  | 0 => [fun _ => false]
  | n+1 => (words n).map (fun x => snoc x false) ++ (words n).map (fun x => snoc x true)

theorem word_count (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (append_size _ _).trans <|
      (add_eq ((mapped_length _ _).trans ih) ((mapped_length _ _).trans ih)).trans
        (Nat.mul_two _).symm

theorem contains_snoc (b : Bool) {x : Word n} (h : x ∈ words n) : snoc x b ∈ words (n+1) :=
  match b with
  | false => List.mem_append_left _ (mapped_mem (fun y => snoc y false) h)
  | true => List.mem_append_right _ (mapped_mem (fun y => snoc y true) h)

theorem representatives (x : Word n) : ∃ y ∈ words n, Same y x := by
  induction n with
  | zero => exact ⟨_, .head _, fun i => False.elim (Nat.not_lt_zero _ i.isLt)⟩
  | succ n ih =>
    obtain ⟨y, mem, eq⟩ := ih (initWord x)
    refine ⟨snoc y (x (last n)), contains_snoc _ mem, ?_⟩
    intro i
    by_cases lt : i.val < n
    · exact (dite_eq_left lt).trans (eq ⟨i.val,lt⟩)
    · have same : last n = i := Fin.ext
        (Nat.le_antisymm (Nat.le_of_not_lt lt) (Nat.le_of_lt_succ i.isLt))
      exact (dite_eq_right lt).trans (congrArg x same)

def Labelled (f : Word n → Prop) :=
  ∃ b : Word n → Bool, ∀ x, f x ↔ b x = true

theorem verifier_labels {F : Family} (h : InNP F) (n : Nat) : Labelled (F n) := by
  obtain ⟨V, q, verifier, _, spec⟩ := h
  obtain ⟨_, _, small⟩ := p_subset_small verifier
  obtain ⟨p, _, hp⟩ := small (n + q n)
  let label (x : Word n) (y : Word (q n)) := output p (append x y)
  refine ⟨fun x => Pure.any (label x) (words (q n)), fun x =>
    (spec n x).trans (Iff.trans ?_ (any_iff _ _).symm)⟩
  exact ⟨fun yes => yes.elim fun y hy =>
     (representatives y).elim fun z hz =>
       ⟨z, hz.1, (program_respects p (same_append (x := x) (x' := x) (fun _ => rfl)
         hz.2)).trans ((hp _).mp hy)⟩,
   fun yes => yes.elim fun z hz => ⟨z, (hp _).mpr hz.2⟩⟩

end PNP.Pure.Tape

#print axioms PNP.Pure.Tape.program_respects
#print axioms PNP.Pure.Tape.same_append
#print axioms PNP.Pure.Tape.word_count
#print axioms PNP.Pure.Tape.representatives
#print axioms PNP.Pure.Tape.verifier_labels
