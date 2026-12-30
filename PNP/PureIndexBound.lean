import PNP.PureIndex

/-!
# An explicit bound for all descriptions of a fixed control size

The state and symbol types may vary. Only their exhaustive list lengths
enter the bound. Each state or symbol index is bounded by its list length.
A transition stores those two indices and one of three directions. Two
further tables store one Boolean flag for each state.

The machine number is separate from the clock code. The bound for a
pair with a clock therefore takes that clock code as a further parameter.
-/

namespace PNP.Pure.Tape.Index

variable {s a b c : Nat} {A Q Γ : Type}

theorem diagonal_mono (h : a ≤ b) : diagonal a ≤ diagonal b :=
  Nat.le.rec (motive := fun t _ => diagonal a ≤ diagonal t) (Nat.le_refl _)
    (fun {t} _ ih => Nat.le_trans ih (Nat.le.step (Nat.le_add_right _ t))) h

theorem pack_mono {d : Nat} (h : a ≤ b) (k : c ≤ d) : pack a c ≤ pack b d :=
  Nat.add_le_add (diagonal_mono (Nat.add_le_add h k)) k

theorem following_bound : ∀ p : Nat × Nat,
    (following p).1 + (following p).2 ≤ p.1 + p.2 + 1
  | (0,y) => Nat.le_of_eq (congrArg Nat.succ (Nat.zero_add y).symm)
  | (x+1,y) => Nat.le.step (Nat.le_of_eq (Nat.succ_add x y).symm)

theorem unpack_bound : ∀ i, (unpack i).1 + (unpack i).2 ≤ i
  | 0 => Nat.le_refl _
  | i+1 => Nat.le_trans (following_bound (unpack i)) (Nat.succ_le_succ (unpack_bound i))

theorem field_bound : ∀ i j, field i j ≤ i
  | i, 0 => Nat.le_trans (Nat.le_add_right _ _) (unpack_bound i)
  | i, j+1 => Nat.le_trans (field_bound (unpack i).2 j)
      (Nat.le_trans (Nat.le_add_left _ _) (unpack_bound i))

theorem address_bound [DecidableEq A] (x : A) :
    ∀ l : List A, address x l ≤ l.length
  | [] => Nat.le_refl _
  | y::ys =>
    match decEq x y with
    | .isTrue eq =>
      have first : address x (y::ys) = 0 := ite_eq_left eq
      Nat.le_trans (Nat.le_of_eq first) (Nat.zero_le _)
    | .isFalse ne =>
      have rest : address x (y::ys) = address x ys + 1 := ite_eq_right ne
      Nat.le_trans (Nat.le_of_eq rest) (Nat.succ_le_succ (address_bound x ys))

/-- Maximum allowed entry first, then the number of available slots. -/
def tableBound (entry : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => pack entry (tableBound entry k)

theorem table_bound (f : A → Nat) (entry : ∀ x, f x ≤ b) :
    ∀ k (l : List A), l.length ≤ k → table f l ≤ tableBound b k
  | _, [], _ => Nat.zero_le _
  | 0, _::_, bad => False.elim (Nat.not_lt_zero _ bad)
  | k+1, x::xs, size =>
    pack_mono (entry x) (table_bound f entry k xs (Nat.le_of_succ_le_succ size))

theorem direction_bound : ∀ m, direction m ≤ 2
  | .left => Nat.zero_le _
  | .stay => Nat.le_succ _
  | .right => Nat.le_refl _

theorem bit_bound : ∀ x, bit x ≤ 1
  | false => Nat.zero_le _
  | true => Nat.le_refl _

/-- A state limit s and a possibly different alphabet limit a. -/
def machineBound (s a : Nat) :=
  let instr := pack s (pack a 2)
  let rows := tableBound (tableBound instr a) s
  let flags := tableBound 1 s
  pack s (pack a (pack a (pack a (pack rows (pack flags flags)))))

theorem machine_code_bound (M : Machine Q Γ)
    (states : M.states.length ≤ s) (symbols : M.symbols.length ≤ a) :
    machineCode M ≤ machineBound s a :=
  have st : ∀ q, stateIndex M q ≤ s :=
    fun q => Nat.le_trans (@address_bound Q M.stateEq q M.states) states
  have sym : ∀ x, symbolIndex M x ≤ a :=
    fun x => Nat.le_trans (@address_bound Γ M.symbolEq x M.symbols) symbols
  have instr : ∀ r, instruction M r ≤ pack s (pack a 2) :=
    fun r => pack_mono (st r.next) (pack_mono (sym r.write) (direction_bound r.move))
  have single : ∀ q, row M q ≤ tableBound (pack s (pack a 2)) a :=
    fun q => table_bound (fun x => instruction M (M.rule q x))
      (fun x => instr (M.rule q x)) a M.symbols symbols
  have rows := table_bound (row M) single s M.states states
  have flags : ∀ f : Q → Bool, table (fun q => bit (f q)) M.states ≤ tableBound 1 s :=
    fun f => table_bound (fun q => bit (f q)) (fun q => bit_bound (f q)) s M.states states
  pack_mono (st M.start) <| pack_mono (sym M.blank) <|
    pack_mono (sym (M.code false)) <| pack_mono (sym (M.code true)) <|
      pack_mono rows (pack_mono (flags M.accept) (flags M.halted))

theorem machine_bound (C : Nat) :
    ∃ B, ∀ (Q Γ : Type) (M : Machine Q Γ),
      M.states.length ≤ C → M.symbols.length ≤ C → machineCode M ≤ B :=
  ⟨machineBound C C,fun _ _ M => machine_code_bound M⟩

theorem fixed_clock_bound (C k : Nat) :
    ∃ B, ∀ (Q Γ : Type) (M : Machine Q Γ),
      M.states.length ≤ C → M.symbols.length ≤ C → pack (machineCode M) k ≤ B :=
  ⟨pack (machineBound C C) k,fun _ _ M states symbols =>
    pack_mono (machine_code_bound M states symbols) (Nat.le_refl _)⟩

end PNP.Pure.Tape.Index

#print axioms PNP.Pure.Tape.Index.diagonal_mono
#print axioms PNP.Pure.Tape.Index.pack_mono
#print axioms PNP.Pure.Tape.Index.following_bound
#print axioms PNP.Pure.Tape.Index.unpack_bound
#print axioms PNP.Pure.Tape.Index.field_bound
#print axioms PNP.Pure.Tape.Index.address_bound
#print axioms PNP.Pure.Tape.Index.table_bound
#print axioms PNP.Pure.Tape.Index.direction_bound
#print axioms PNP.Pure.Tape.Index.bit_bound
#print axioms PNP.Pure.Tape.Index.machine_code_bound
#print axioms PNP.Pure.Tape.Index.machine_bound
#print axioms PNP.Pure.Tape.Index.fixed_clock_bound
