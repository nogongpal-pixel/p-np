import PNP.PureWords

/-!
# Arbitrary Boolean labels on a finite prefix of lengths

At each finite bound b one transition table can represent all requested
labels through length b. There is a new table for each label family and
bound. Prefixes are stored as products of bits, since no function equality
principle is needed to enumerate those products. A separate overflow state
continues to the first blank and rejects longer inputs.
-/

namespace PNP.Pure.Tape.Lookup

abbrev Labels := (n : Nat) → Word n → Bool

def Respects (g : Labels) := ∀ n (x y : Word n), Same x y → g n x = g n y

def Bits : Nat → Type
  | 0 => Unit
  | i+1 => Bits i × Bool

def bitsEq : (n : Nat) → DecidableEq (Bits n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 =>
      letI := bitsEq n
      inferInstanceAs (DecidableEq (Bits n × Bool))

abbrev Buffer (b : Nat) := Σ i : Fin (b+1), Bits i.val
abbrev State (b : Nat) := Sum (Option (Buffer b)) Bool
abbrev Letter := Option Bool

variable {n t b : Nat} {g : Labels}

def stateEq (b : Nat) : DecidableEq (State b) :=
  letI : ∀ i : Fin (b+1), DecidableEq (Bits i.val) := fun i => bitsEq i.val
  inferInstance

def codes : (n : Nat) → List (Bits n)
  | 0 => [()]
  | n+1 => cross Prod.mk [false,true] (codes n)

theorem codes_all (n : Nat) : ∀ z : Bits n, z ∈ codes n :=
  Nat.rec (motive := fun k => ∀ z : Bits k, z ∈ codes k)
    (fun _ => .head _)
    (fun k ih z =>
      have bit_mem : ∀ bit, bit ∈ [false,true] :=
        fun bit => match bit with
        | false => .head _
        | true => .tail _ (.head _)
      cross_has Prod.mk (ih (z : Bits k × Bool).1) (bit_mem (z : Bits k × Bool).2)) n

theorem codes_length (n : Nat) : (codes n).length = 2^n :=
  Nat.rec (motive := fun k => (codes k).length = 2^k)
    rfl (fun k ih =>
      (cross_size Prod.mk [false,true] (codes k)).trans
        (congrArg (fun i => i*2) ih)) n

def pack (h : t ≤ b) (z : Bits t) : Buffer b := ⟨⟨t,Nat.lt_succ_of_le h⟩,z⟩

def buffers (b : Nat) : (t : Nat) → t ≤ b → List (Buffer b)
  | 0, h => [pack h ()]
  | t+1, h => buffers b t (Nat.le_of_succ_le h) ++ (codes (t+1)).map (pack h)

theorem last_block (h : t ≤ b) (z : Bits t) : pack h z ∈ buffers b t h :=
  match t, h, z with
  | 0, _, _ => .head _
  | i+1, hi, a => List.mem_append_right _ (mapped_mem (pack hi) (codes_all (i+1) a))

theorem block_mem (h : t ≤ b) (z : Bits t) {k : Nat} (le : t ≤ k) :
    ∀ hk : k ≤ b, pack h z ∈ buffers b k hk :=
  Nat.le.rec (motive := fun j _ => ∀ hj : j ≤ b, pack h z ∈ buffers b j hj)
    (fun _ => last_block h z)
    (fun _ ih hj => List.mem_append_left _ (ih (Nat.le_of_succ_le hj))) le

def allBuffers (b : Nat) := buffers b b (Nat.le_refl b)

theorem buffers_all (v : Buffer b) : v ∈ allBuffers b :=
  block_mem (Nat.le_of_lt_succ v.1.isLt) v.2 (Nat.le_of_lt_succ v.1.isLt) (Nat.le_refl b)

theorem buffers_length (h : t ≤ b) : (buffers b t h).length + 1 = 2^(t+1) :=
  Nat.rec (motive := fun k => ∀ e : k ≤ b, (buffers b k e).length + 1 = 2^(k+1))
    (fun _ => rfl)
    (fun k ih e =>
      let prev := buffers b k (Nat.le_of_succ_le e)
      have lens := (mapped_length (pack e) (codes (k+1))).trans (codes_length _)
      have add := append_size prev ((codes (k+1)).map (pack e))
      (congrArg Nat.succ add).trans <|
        (Nat.add_right_comm prev.length _ 1).trans <|
          (add_eq (ih _) lens).trans (Nat.mul_two _).symm) t h

def decode : {n : Nat} → Bits n → Word n
  | 0, _ => fun _ => false
  | i+1, z => snoc (decode (z : Bits i × Bool).1) (z : Bits i × Bool).2

def digit (x : Word n) (j : Nat) := if h : j < n then x ⟨j,h⟩ else false

def copy (x : Word n) : (t : Nat) → Bits t
  | 0 => ()
  | k+1 => (copy x k,digit x k)

theorem prefix_bit (x : Word n) (t : Nat) :
    ∀ i : Fin t, decode (copy x t) i = digit x i.val :=
  Nat.rec (motive := fun k => ∀ i : Fin k, decode (copy x k) i = digit x i.val)
    (fun i => False.elim (Nat.not_lt_zero _ i.isLt))
    (fun k ih i =>
      if lt : i.val < k then
        (snoc_start (decode (copy x k)) (digit x k) i.val lt).trans (ih ⟨i.val,lt⟩)
      else
        have eq : k = i.val :=
          Nat.le_antisymm (Nat.le_of_not_lt lt) (Nat.le_of_lt_succ i.isLt)
        (dite_eq_right lt).trans (congrArg (digit x) eq)) t

theorem recovered (x : Word n) : Same (decode (copy x n)) x :=
  fun i => (prefix_bit x n i).trans (dite_eq_left i.isLt)

def snapshot (b : Nat) (z : Bits t) : Option (Buffer b) :=
  if h : t ≤ b then some (pack h z) else none

def extendBuffer (a : Bool) : Option (Buffer b) → Option (Buffer b)
  | none => none
  | some v => snapshot (t := v.1.val+1) b (v.2,a)

def finish (g : Labels) : Option (Buffer b) → Bool
  | none => false
  | some v => g v.1.val (decode v.2)

def tick (g : Labels) : State b → Letter → Instruction (State b) Letter
  | .inl r, none => ⟨.inr (finish g r),none,.stay⟩
  | .inl r, some a => ⟨.inl (extendBuffer a r),some a,.right⟩
  | .inr z, a => ⟨.inr z,a,.stay⟩

def scanning (v : Buffer b) : State b := .inl (some v)

def machine (g : Labels) (b : Nat) : Machine (State b) Letter where
  states := .inr false :: .inr true :: .inl none :: (allBuffers b).map scanning
  symbols := [none,some false,some true]
  allStates
    | .inr false => .head _
    | .inr true => .tail _ (.head _)
    | .inl none => .tail _ (.tail _ (.head _))
    | .inl (some v) => .tail _ (.tail _ (.tail _ (mapped_mem scanning (buffers_all v))))
  allSymbols
    | none => .head _
    | some false => .tail _ (.head _)
    | some true => .tail _ (.tail _ (.head _))
  stateEq := stateEq b
  symbolEq := inferInstance
  start := .inl (snapshot (t := 0) b ())
  blank := none
  code := some
  distinct h := nomatch h
  nonblank _ h := nomatch h
  rule := tick g
  accept
    | .inl _ => false
    | .inr answer => answer
  halted
    | .inl _ => false
    | .inr _ => true
  absorbing
    | .inl _, h, _ => nomatch h
    | .inr _, _, _ => rfl

theorem state_count (g : Labels) (b : Nat) :
    (machine g b).states.length = 2^(b+1)+2 :=
  (congrArg (fun k => k+3) (mapped_length scanning (allBuffers b))).trans
    (congrArg (fun k => k+2) (buffers_length (Nat.le_refl b)))

theorem symbol_count (g : Labels) (b : Nat) : (machine g b).symbols.length = 3 := rfl

theorem table_agrees {f : Labels} (same : ∀ k, k ≤ b → ∀ x, g k x = f k x) :
    ∀ q a, (machine g b).rule q a = (machine f b).rule q a
  | .inl (some v), none =>
      congrArg (fun z => (⟨.inr z,none,.stay⟩ : Instruction (State b) Letter))
        (same v.1.val (Nat.le_of_lt_succ v.1.isLt) (decode v.2))
  | .inl none, none => rfl
  | .inl _, some _ => rfl
  | .inr _, _ => rfl

theorem extend_snapshot (b : Nat) (z : Bits t) (a : Bool) :
    extendBuffer a (snapshot b z) = snapshot (t := t+1) b (z,a) :=
  if h : t ≤ b then
    congrArg (extendBuffer a) (show snapshot b z = some (pack h z) from dite_eq_left h)
  else
    (congrArg (extendBuffer a) (show snapshot b z = none from dite_eq_right h)).trans
      (show snapshot (t := t+1) b (z,a) = none from
        dite_eq_right (fun e => h (Nat.le_of_succ_le e))).symm

def Live (g : Labels) (b : Nat) (x : Word n) (t : Nat) :=
  let z := (machine g b).after x t
  z.state = .inl (snapshot b (copy x t)) ∧ z.head = t ∧
    ∀ j, t ≤ j → z.cells j = ((machine g b).load x).cells j

variable {x : Word n}

theorem rule_at {a : Letter} (h : Live g b x t) (letter : ((machine g b).load x).cells t = a) :
    (machine g b).rule ((machine g b).after x t).state
      (((machine g b).after x t).cells ((machine g b).after x t).head) =
      tick g (.inl (snapshot b (copy x t))) a :=
  congr (congrArg (tick g) h.1) ((congrArg ((machine g b).after x t).cells h.2.1).trans
    ((h.2.2 t (Nat.le_refl _)).trans letter))

theorem forward (h : Live g b x t) (lt : t < n) : Live g b x (t+1) :=
  let z := (machine g b).after x t
  have cell : ((machine g b).load x).cells t = some (x ⟨t,lt⟩) := dite_eq_left lt
  have eq := rule_at h cell
  have val : digit x t = x ⟨t,lt⟩ := dite_eq_left lt
  have inc := (congrArg (fun a => extendBuffer a (snapshot b (copy x t))) val.symm).trans
    (extend_snapshot b (copy x t) _)
  ⟨(congrArg Instruction.next eq).trans (congrArg Sum.inl inc),
    congr (congrArg advance h.2.1) (congrArg Instruction.move eq),
    fun j le => (ite_eq_right (show j ≠ z.head from fun e =>
      Nat.not_lt_of_ge le (Nat.lt_succ_of_le (Nat.le_of_eq (e.trans h.2.1))))).trans
        (h.2.2 j (Nat.le_of_succ_le le))⟩

theorem run (g : Labels) (b : Nat) (x : Word n) (le : t ≤ n) : Live g b x t :=
  Nat.rec (motive := fun k => k ≤ n → Live g b x k)
    (fun _ => ⟨rfl,rfl,fun _ _ => rfl⟩)
    (fun _ ih e => forward (ih (Nat.le_of_succ_le e)) e) t le

theorem final_state (g : Labels) (b : Nat) (x : Word n) :
    ((machine g b).after x (n+1)).state = .inr (finish g (snapshot b (copy x n))) :=
  have blank : ((machine g b).load x).cells n = none := dite_eq_right (Nat.lt_irrefl n)
  congrArg Instruction.next (rule_at (run g b x (Nat.le_refl _)) blank)

theorem exact_time (g : Labels) (b : Nat) (x : Word n) :
    (∀ t, t < n+1 → (machine g b).halted ((machine g b).after x t).state = false) ∧
    (machine g b).halted ((machine g b).after x (n+1)).state = true :=
  ⟨fun _ lt => congrArg (machine g b).halted (run g b x (Nat.le_of_lt_succ lt)).1,
    congrArg (machine g b).halted (final_state g b x)⟩

theorem result (g : Labels) (b : Nat) (x : Word n) :
    (machine g b).result x (n+1) = finish g (snapshot b (copy x n)) :=
  congrArg (machine g b).accept (final_state g b x)

theorem agrees (h : Respects g) (le : n ≤ b) (x : Word n) :
    (machine g b).result x (n+1) = g n x :=
  have seen : snapshot b (copy x n) = some (pack le (copy x n)) := dite_eq_left le
  (result g b x).trans ((congrArg (finish g) seen).trans (h _ _ _ (recovered x)))

theorem rejects (g : Labels) (lt : b < n) (x : Word n) :
    (machine g b).result x (n+1) = false :=
  have extra : snapshot b (copy x n) = none := dite_eq_right (Nat.not_le_of_lt lt)
  (result g b x).trans (congrArg (finish g) extra)

def bounded (g : Labels) (b : Nat) : Family := fun n x => n ≤ b ∧ g n x = true

theorem decides (h : Respects g) (b : Nat) :
    (machine g b).Decides (fun n => n+1) (bounded g b) :=
  fun n x => ⟨(exact_time g b x).2,
    ⟨fun yes => (agrees h yes.1 x).trans yes.2,fun out =>
      (Nat.lt_or_ge b n).elim
        (fun lt => False.elim (Bool.false_ne_true ((rejects g lt x).symm.trans out)))
        (fun le => ⟨le,(agrees h le x).symm.trans out⟩)⟩⟩

theorem in_p (h : Respects g) (b : Nat) : InP (bounded g b) :=
  ⟨_,_,machine g b,_,Poly.variableN.add (.constant 1),decides h b⟩

/-- One bound chosen before the labels. The table still depends on the labels. -/
theorem lookup (b : Nat) :
    ∃ C : Nat, ∀ g : (n : Nat) → Word n → Bool,
      (∀ n (x y : Word n), Same x y → g n x = g n y) →
      ∃ (Q Γ : Type) (M : Machine Q Γ),
        M.states.length ≤ C ∧ M.symbols.length ≤ C ∧
        ∀ n, n ≤ b → ∀ x : Word n, M.halted (M.after x (n+1)).state = true ∧
          M.result x (n+1) = g n x :=
  ⟨2^(b+1)+2,fun f ok =>
    ⟨_,_,machine f b,Nat.le_of_eq (state_count _ _),
     Nat.add_le_add_right (Nat.one_le_pow (b+1) 2 (Nat.zero_lt_succ 1)) 2,
     fun _ le z => ⟨(exact_time f b z).2,agrees ok le z⟩⟩⟩

/-- Pointwise equality of words is necessary as well as sufficient for these
finite agreements. No selection of one machine for all b is asserted. -/
theorem local_iff (g : Labels) :
    Respects g ↔ ∀ b, ∃ (Q Γ : Type) (M : Machine Q Γ),
      M.states.length = 2^(b+1)+2 ∧ M.symbols.length = 3 ∧
      ∀ n, n ≤ b → ∀ x : Word n, M.halted (M.after x (n+1)).state = true ∧
        M.result x (n+1) = g n x :=
  ⟨fun ok b => ⟨_,_,machine g b,state_count g b,symbol_count g b,
    fun _ le z => ⟨(exact_time g b z).2,agrees ok le z⟩⟩,
   fun localTables n a d same =>
    (localTables n).elim fun _ hq => hq.elim fun _ hg => hg.elim fun M h =>
      have agree := h.2.2 n (Nat.le_refl n)
      (M.compile n (n+1)).elim fun p hp =>
        ((hp.2 a).trans (agree a).2).symm.trans <|
          (program_respects p same).trans ((hp.2 d).trans (agree d).2)⟩

end PNP.Pure.Tape.Lookup

#print axioms PNP.Pure.Tape.Lookup.codes_all
#print axioms PNP.Pure.Tape.Lookup.codes_length
#print axioms PNP.Pure.Tape.Lookup.last_block
#print axioms PNP.Pure.Tape.Lookup.block_mem
#print axioms PNP.Pure.Tape.Lookup.buffers_all
#print axioms PNP.Pure.Tape.Lookup.buffers_length
#print axioms PNP.Pure.Tape.Lookup.prefix_bit
#print axioms PNP.Pure.Tape.Lookup.recovered
#print axioms PNP.Pure.Tape.Lookup.state_count
#print axioms PNP.Pure.Tape.Lookup.symbol_count
#print axioms PNP.Pure.Tape.Lookup.table_agrees
#print axioms PNP.Pure.Tape.Lookup.extend_snapshot
#print axioms PNP.Pure.Tape.Lookup.rule_at
#print axioms PNP.Pure.Tape.Lookup.forward
#print axioms PNP.Pure.Tape.Lookup.run
#print axioms PNP.Pure.Tape.Lookup.final_state
#print axioms PNP.Pure.Tape.Lookup.exact_time
#print axioms PNP.Pure.Tape.Lookup.result
#print axioms PNP.Pure.Tape.Lookup.agrees
#print axioms PNP.Pure.Tape.Lookup.rejects
#print axioms PNP.Pure.Tape.Lookup.decides
#print axioms PNP.Pure.Tape.Lookup.in_p
#print axioms PNP.Pure.Tape.Lookup.lookup
#print axioms PNP.Pure.Tape.Lookup.local_iff
