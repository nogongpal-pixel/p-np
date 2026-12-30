import PNP.PureWindow

/-!
# Boolean predicates for a fixed machine on a finite input window

Witness and input words are represented up to pointwise equality.
Output agreement and halting are separate tests, just as in DFit.
None of these statements bounds the cost of checking a window.
-/

namespace PNP.Pure.Tape.Window

variable {Q Γ : Type}

theorem output_same (M : Machine Q Γ) {n : Nat} {x y : Word n} (same : Same x y) (t : Nat) :
    M.result x t = M.result y t :=
  (Index.result_ok M x t).symm.trans <|
    (Index.result_same (Index.describe M) same t).trans (Index.result_ok M y t)

theorem halted_same (M : Machine Q Γ) {n : Nat} {x y : Word n} (same : Same x y) (t : Nat) :
    M.halted (M.after x t).state = M.halted (M.after y t).state :=
  (Index.stopped_ok M x t).symm.trans <|
    (congrArg (Index.describe M).halted (Index.after_same (Index.describe M) same t).1).trans
      (Index.stopped_ok M y t)

def verifyBit (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) (n : Nat) (x : Word n) : Bool :=
  Pure.any (fun y => M.result (append x y) (r.time (n+q n))) (words (q n))

theorem verify_iff (M : Machine Q Γ) (r : Frame) (q : Nat → Nat) (n : Nat) (x : Word n) :
    verifyBit M r q n x = true ↔
      ∃ y : Word (q n), M.result (append x y) (r.time (n+q n)) = true :=
  (any_iff _ _).trans
    ⟨fun h => h.elim fun y hy => ⟨y,hy.2⟩,
     fun h => h.elim fun y hy => (representatives y).elim fun z hz =>
       ⟨z,hz.1,(output_same M (same_append (x := x) (x' := x) (fun _ => rfl) hz.2) _).trans hy⟩⟩

theorem verify_same (M : Machine Q Γ) (r : Frame) (q : Nat → Nat)
    {n : Nat} {x y : Word n} (same : Same x y) :
    verifyBit M r q n x = verifyBit M r q n y :=
  have agree : ∀ z : Word (q n), M.result (append x z) (r.time (n+q n)) =
      M.result (append y z) (r.time (n+q n)) :=
    fun _ => output_same M (same_append same (fun _ => rfl)) _
  bool_agree <| (verify_iff M r q n x).trans <| Iff.trans
    ⟨fun h => h.elim fun z hz => ⟨z,(agree z).symm.trans hz⟩,
     fun h => h.elim fun z hz => ⟨z,(agree z).trans hz⟩⟩ (verify_iff M r q n y).symm

theorem all_iff {A : Type} (p : A → Bool) (xs : List A) :
    xs.all p = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => exact ⟨fun _ _ m => (nomatch m),fun _ => rfl⟩
  | cons x xs ih =>
    exact (and_bit _ _).symm.trans
      ⟨fun h _ m => match m with
        | .head _ => h.1
        | .tail _ mem => ih.mp h.2 _ mem,
       fun h => ⟨h x (.head _),ih.mpr (fun _ m => h _ (.tail _ m))⟩⟩

theorem in_window {n b : Nat} (mem : n ∈ window b) : n ≤ b := by
  induction b with
  | zero =>
    change n ∈ [0] at mem
    cases mem with
    | head => exact Nat.le_refl _
    | tail _ m => exact nomatch m
  | succ b ih =>
    change n ∈ (b+1) :: window b at mem
    cases mem with
    | head => exact Nat.le_refl _
    | tail _ m => exact Nat.le_succ_of_le (ih m)

def allInputs (b : Nat) (g : (n : Nat) → Word n → Bool) : Bool :=
  (window b).all (fun n => (words n).all (g n))

theorem allInputs_iff (b : Nat) (g : (n : Nat) → Word n → Bool)
    (same : ∀ n (x y : Word n), Same x y → g n x = g n y) :
    allInputs b g = true ↔ ∀ n, n ≤ b → ∀ x : Word n, g n x = true :=
  (all_iff _ _).trans
    ⟨fun ok n le x => (representatives x).elim fun y hy =>
       (same n y x hy.2).symm.trans
         ((all_iff _ _).mp (ok n (window_mem le)) y hy.1),
     fun ok n mem => (all_iff _ _).mpr fun x _ => ok n (in_window mem) x⟩

def stopsBit (M : Machine Q Γ) (r : Frame) (b : Nat) : Bool :=
  allInputs b (fun n x => M.halted (M.after x (r.time n)).state)

theorem stops_iff (M : Machine Q Γ) (r : Frame) (b : Nat) :
    stopsBit M r b = true ↔ Stops M r b :=
  allInputs_iff b _ (fun _ _ _ same => halted_same M same _)

def agreesBit (M : Machine Q Γ) (s : Frame) (b : Nat)
    (g : (n : Nat) → Word n → Bool) : Bool :=
  allInputs b (fun n x => decide (g n x = M.result x (s.time n)))

theorem agrees_iff (M : Machine Q Γ) (s : Frame) (b : Nat)
    (g : (n : Nat) → Word n → Bool) (same : ∀ n (x y : Word n), Same x y → g n x = g n y) :
    agreesBit M s b g = true ↔ Decides M s b (fun n x => g n x = true) :=
  (allInputs_iff b _ (fun n x y h =>
    congr (congrArg (fun a b : Bool => decide (a = b)) (same n x y h))
      (output_same M h (s.time n)))).trans
    ⟨fun ok n le x => bit_congr ((truth _).mp (ok n le x)),
     fun ok n le x => (truth _).mpr (bool_agree (ok n le x))⟩

end PNP.Pure.Tape.Window

#print axioms PNP.Pure.Tape.Window.output_same
#print axioms PNP.Pure.Tape.Window.halted_same
#print axioms PNP.Pure.Tape.Window.verify_iff
#print axioms PNP.Pure.Tape.Window.verify_same
#print axioms PNP.Pure.Tape.Window.all_iff
#print axioms PNP.Pure.Tape.Window.in_window
#print axioms PNP.Pure.Tape.Window.allInputs_iff
#print axioms PNP.Pure.Tape.Window.stops_iff
#print axioms PNP.Pure.Tape.Window.agrees_iff
