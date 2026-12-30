import PNP.PureRosterRun

/-!
# Finite rosters of legal machines at fixed control size

For C below three the roster is empty immediately. Otherwise it scans
raw natural numbers up to the explicit bound, retaining
descriptions with valid headers and normalizing their rules. Entries are
legal machines. An original machine has one representative working at all
input lengths and all times, even when its exhaustive lists have repeats.

The construction concerns finiteness. Distinct codes may give identical
behaviors, and the explicit bound can be extremely large.
-/

namespace PNP.Pure.Tape.Roster

open PNP.Pure.Tape.Index

variable {C : Nat} {d : Description} {l : List Entry} {e : Entry}

def put (C : Nat) (d : Description) (l : List Entry) : List Entry :=
  if ok : Legal C d then entry ok :: l else l

def gather (C : Nat) : List Description → List Entry
  | [] => []
  | d::ds => put C d (gather C ds)

def entries (C : Nat) : List Entry :=
  if C ≤ 2 then [] else gather C ((window (machineBound C C)).map parse)

theorem put_valid (ok : Legal C d) (l : List Entry) : put C d l = entry ok :: l :=
  dite_eq_left ok

theorem put_invalid (bad : ¬Legal C d) (l : List Entry) : put C d l = l :=
  dite_eq_right bad

theorem put_here (ok : Legal C d) (l : List Entry) : entry ok ∈ put C d l :=
  (put_valid ok l).symm ▸ (show entry ok ∈ entry ok :: l from .head _)

theorem retained (C : Nat) (d : Description) (h : e ∈ l) : e ∈ put C d l :=
  if ok : Legal C d then
    (put_valid ok l).symm ▸ (show e ∈ entry ok :: l from .tail _ h)
  else
    (put_invalid ok l).symm ▸ h

theorem found {ds : List Description} (ok : Legal C d) (mem : d ∈ ds) :
    entry ok ∈ gather C ds :=
  List.Mem.rec (motive := fun ds _ => entry ok ∈ gather C ds)
    (fun rest => put_here ok (gather C rest)) (fun a {_} _ ih => retained C a ih) mem

theorem head_or_mem {a : Entry} (mem : e ∈ a :: l) : e = a ∨ e ∈ l :=
  match mem with
  | .head _ => .inl rfl
  | .tail _ prev => .inr prev

def Sized (C : Nat) (l : List Entry) := ∀ e ∈ l, ExactSize C e

theorem size_preserved (d : Description) (h : Sized C l) : Sized C (put C d l) :=
  if ok : Legal C d then
    have safe : Sized C (entry ok :: l) :=
      fun e mem => (head_or_mem mem).elim (fun eq => eq.symm ▸ entry_size ok) (h e)
    (put_valid ok l).symm ▸ safe
  else
    (put_invalid ok l).symm ▸ h

theorem sized (C : Nat) : ∀ ds : List Description, Sized C (gather C ds)
  | [] => fun _ bad => nomatch bad
  | d::ds => size_preserved d (sized C ds)

/-- Three different input or blank symbols force at least three slots. -/
theorem two_slots {a : Nat} (h : a < 2) : a = 0 ∨ a = 1 :=
  (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim
    (fun lt => .inl (Nat.le_antisymm (Nat.le_of_lt_succ lt) (Nat.zero_le _))) Or.inr

theorem other_slot {a b : Nat} (ha : a < 2) (hb : b < 2) (diff : a ≠ b) :
    b = if a = 0 then 1 else 0 :=
  if eq : a = 0 then
    have val : b = 1 := (two_slots hb).elim (fun h => False.elim (diff (eq.trans h.symm))) id
    val.trans (ite_eq_left eq).symm
  else
    have one : a = 1 := (two_slots ha).elim (fun h => False.elim (eq h)) id
    have val : b = 0 := (two_slots hb).elim id (fun h => False.elim (diff (one.trans h.symm)))
    val.trans (ite_eq_right eq).symm

theorem small_illegal (small : C ≤ 2) (d : Description) : ¬Legal C d :=
  fun ok =>
    have a := Nat.lt_of_lt_of_le (legal_letter ok false) small
    have b := Nat.lt_of_lt_of_le (legal_letter ok true) small
    have blank := Nat.lt_of_lt_of_le ok.2.1 small
    legal_nonblank ok true <| (other_slot a b ok.2.2.2.2.1).trans
      (other_slot a blank (legal_nonblank ok false)).symm

theorem gather_small (small : C ≤ 2) : ∀ ds : List Description, gather C ds = []
  | [] => rfl
  | d::ds => (put_invalid (small_illegal small d) _).trans (gather_small small ds)

theorem entries_eq (C : Nat) :
    entries C = gather C ((window (machineBound C C)).map parse) :=
  if small : C ≤ 2 then
    have eq : entries C = [] := ite_eq_left small
    eq.trans (gather_small small _).symm
  else
    ite_eq_right small

theorem exact_size (h : e ∈ entries C) : ExactSize C e :=
  sized C _ _ (entries_eq C ▸ h)

theorem sound {C : Nat} {e : Entry} (h : e ∈ entries C) :
    e.machine.states.length ≤ C ∧ e.machine.symbols.length ≤ C :=
  ⟨Nat.le_of_eq (exact_size h).1,Nat.le_of_eq (exact_size h).2⟩

theorem represented {Q Γ : Type} (M : Machine Q Γ) {C : Nat}
    (hs : M.states.length ≤ C) (ha : M.symbols.length ≤ C) :
    entry (legal_description M hs ha) ∈ entries C :=
  have address := window_mem (machine_code_bound M hs ha)
  have mem : describe M ∈ (window (machineBound C C)).map parse :=
    parse_machine M ▸ mapped_mem parse address
  (entries_eq C).symm ▸ found (legal_description M hs ha) mem

theorem complete {Q Γ : Type} (M : Machine Q Γ) {C : Nat}
    (hs : M.states.length ≤ C) (ha : M.symbols.length ≤ C) :
    ∃ e ∈ entries C, ∀ n (x : Word n) (t : Nat),
      e.machine.halted (e.machine.after x t).state = M.halted (M.after x t).state ∧
      e.machine.result x t = M.result x t :=
  ⟨entry (legal_description M hs ha),represented M hs ha,
    fun _ x t => copy_flags M hs ha x t⟩

theorem put_length (C : Nat) (d : Description) (l : List Entry) :
    (put C d l).length ≤ l.length + 1 :=
  if ok : Legal C d then
    Nat.le_of_eq (congrArg List.length (put_valid ok l))
  else
    Nat.le_trans (Nat.le_of_eq (congrArg List.length (put_invalid ok l))) (Nat.le_succ _)

theorem gather_length (C : Nat) : ∀ ds : List Description, (gather C ds).length ≤ ds.length
  | [] => Nat.le_refl _
  | d::ds => Nat.le_trans (put_length C d _) (Nat.succ_le_succ (gather_length C ds))

theorem entries_bound (C : Nat) : (entries C).length ≤ machineBound C C + 1 :=
  Nat.le_trans (Nat.le_of_eq (congrArg List.length (entries_eq C))) <|
    Nat.le_trans (gather_length C _) (Nat.le_of_eq ((mapped_length _ _).trans (window_length _)))

theorem entries_small (small : C ≤ 2) : entries C = [] := ite_eq_left small

theorem entries_zero : entries 0 = [] := entries_small (Nat.zero_le _)

theorem entries_nonempty (room : 3 ≤ C) : ∃ e, e ∈ entries C :=
  have off : 0 < C := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) room
  have on : 1 < C := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ 1)) room
  have ok : Legal C ⟨0,2,0,1,0,0,0⟩ :=
    ⟨off,room,off,on,Nat.ne_of_lt (Nat.zero_lt_succ 0),Nat.ne_of_lt (Nat.zero_lt_succ 1),
      Nat.ne_of_lt (Nat.lt_succ_self 1)⟩
  have size := Nat.le_of_eq (positions_length C)
  ⟨_,represented (realize ok) size size⟩

theorem entries_nonempty_iff (C : Nat) : (∃ e, e ∈ entries C) ↔ 3 ≤ C :=
  ⟨fun h => h.elim fun e mem => Nat.le_of_not_lt fun small =>
    have bad : e ∈ ([] : List Entry) := entries_small (Nat.le_of_lt_succ small) ▸ mem
    (nomatch bad),
   entries_nonempty⟩

end PNP.Pure.Tape.Roster

#print axioms PNP.Pure.Tape.Roster.put_valid
#print axioms PNP.Pure.Tape.Roster.put_invalid
#print axioms PNP.Pure.Tape.Roster.put_here
#print axioms PNP.Pure.Tape.Roster.retained
#print axioms PNP.Pure.Tape.Roster.found
#print axioms PNP.Pure.Tape.Roster.head_or_mem
#print axioms PNP.Pure.Tape.Roster.size_preserved
#print axioms PNP.Pure.Tape.Roster.sized
#print axioms PNP.Pure.Tape.Roster.two_slots
#print axioms PNP.Pure.Tape.Roster.other_slot
#print axioms PNP.Pure.Tape.Roster.small_illegal
#print axioms PNP.Pure.Tape.Roster.gather_small
#print axioms PNP.Pure.Tape.Roster.entries_eq
#print axioms PNP.Pure.Tape.Roster.exact_size
#print axioms PNP.Pure.Tape.Roster.sound
#print axioms PNP.Pure.Tape.Roster.represented
#print axioms PNP.Pure.Tape.Roster.complete
#print axioms PNP.Pure.Tape.Roster.put_length
#print axioms PNP.Pure.Tape.Roster.gather_length
#print axioms PNP.Pure.Tape.Roster.entries_bound
#print axioms PNP.Pure.Tape.Roster.entries_small
#print axioms PNP.Pure.Tape.Roster.entries_zero
#print axioms PNP.Pure.Tape.Roster.entries_nonempty
#print axioms PNP.Pure.Tape.Roster.entries_nonempty_iff
