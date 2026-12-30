import PNP.PureBalanceAgreement
import PNP.PureLiftProgram

/-!
# A finite catalogue including existential projections

Start with both polarities of every input and certificate pin. A monotone
program can use the positive pins directly. A general program is simulated
by at most twice its size in monotone gates. Existential quantification
maps each listed signal to just one Boolean function of the input.
-/

namespace PNP.Pure.Hostile

open Tape

variable {n q m s : Nat}

def bipolar (x : Word n) : Input (Fin n × Bool) :=
  fun k => if k.2 then x k.1 else !(x k.1)

def initial (n : Nat) : Catalogue.Signals (Word n) :=
  Catalogue.initial n ++ (positions n).map (fun i x => !(x i))

theorem positive_pins (n : Nat) :
    Catalogue.Includes (initial n) (fun x => x) :=
  have extend : ∀ g, Catalogue.Has (Catalogue.initial n) g → Catalogue.Has (initial n) g :=
    fun _ h => h.elim fun f hf => ⟨f, List.mem_append_left _ hf.1, hf.2⟩
  ⟨fun b => extend _ ((Catalogue.pins n).1 b),
   fun i => extend _ ((Catalogue.pins n).2 i)⟩

theorem all_pins (n : Nat) : Catalogue.Includes (initial n) bipolar :=
  ⟨(positive_pins n).1, fun
    | (i, true) => (positive_pins n).2 i
    | (i, false) => ⟨_, List.mem_append_right _ (mapped_mem
        (fun (j : Fin n) (x : Word n) => !(x j)) (positions_all n i)), fun _ => rfl⟩⟩

theorem free (n : Nat) : Ready (bipolar (n := n)) (fun x => x) :=
  fun i => ⟨Real.pin bipolar (i,true), Real.pin bipolar (i,false)⟩

theorem enumerated (p : Program (Fin n)) (cost : 2*p.size ≤ s) :
    Catalogue.Has (Catalogue.gates s (initial n)) (output p) :=
  ((simulate p (free n)).weaken cost).elim fun f hf =>
    ((Test.exact_model f s).mp hf.1).elim fun r hr =>
      (Catalogue.covers r hr.2.1 hr.1 (all_pins n)).elim fun g hg =>
        ⟨g, hg.1, fun x => (hg.2 x).trans ((hr.2.2 _).trans (hf.2 x))⟩

def shorten (h : q ≤ m) (y : Word m) : Word q :=
  fun i => y ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩

theorem padding (h : q ≤ m) (y : Word q) :
    ∃ z ∈ words m, Same (shorten h z) y :=
  let w : Word m := fun i => if lt : i.val < q then y ⟨i.val,lt⟩ else false
  (representatives w).elim fun z hz =>
    ⟨z, hz.1, fun i =>
      (hz.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩).trans (dite_eq_left i.isLt)⟩

def widen (h : q ≤ m) (i : Fin (n+q)) : Fin (n+m) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_left h n)⟩

theorem agrees (h : q ≤ m) (x : Word n) (y : Word m) (i : Fin (n+q)) :
    append x y (widen h i) = append x (shorten h y) i :=
  (Nat.lt_or_ge i.val n).elim
    (fun lt => (append_left x y ⟨i.val,lt⟩).trans
       (append_left x (shorten h y) ⟨i.val,lt⟩).symm)
    (fun ge => (difference ge).elim fun j idx =>
      have jq : j < q := Nat.lt_of_add_lt_add_left
        (Nat.lt_of_le_of_lt (Nat.le_of_eq idx.symm) i.isLt)
      have jm := Nat.lt_of_lt_of_le jq h
      have src : widen h i = ⟨n+j,Nat.add_lt_add_left jm _⟩ := Fin.ext idx
      have dst : i = ⟨n+j,Nat.add_lt_add_left jq _⟩ := Fin.ext idx
      (congrArg (append x y) src).trans <| (append_right x y j jm).trans <|
        (append_right x (shorten h y) j jq).symm.trans
          (congrArg (append x (shorten h y)) dst.symm))

def project (n m : Nat) (g : Word (n+m) → Bool) (x : Word n) :=
  Pure.any (fun y => g (append x y)) (words m)

def tests (n m s : Nat) : Catalogue.Signals (Word n) :=
  (Catalogue.gates s (initial (n+m))).map (project n m)

def Checks (p : Program (Fin (n+q))) (f : Word n → Prop) :=
  ∀ x, f x ↔ ∃ y : Word q, output p (append x y) = true

def Listed (n m s : Nat) (f : Word n → Prop) :=
  ∃ g ∈ tests n m s, ∀ x, f x ↔ g x = true

variable {f : Word n → Prop}

theorem introduce (h : q ≤ m) (p : Program (Fin (n+q))) (spec : Checks p f)
    (src : Catalogue.Has (Catalogue.gates s (initial (n+m)))
      (output (reindex p (widen (n := n) h)))) : Listed n m s f :=
  src.elim fun g hg =>
    have val : ∀ x y, g (append x y) = output p (append x (shorten h y)) :=
      fun x y => (hg.2 _).trans (reindex_eval p _ _ _ (agrees h x y))
    ⟨project n m g, mapped_mem (project n m) hg.1, fun x =>
      (spec x).trans <| Iff.trans (b := ∃ z ∈ words m, g (append x z) = true)
        ⟨fun yes => yes.elim fun y hit => (padding h y).elim fun z hz =>
           ⟨z, hz.1, (val x z).trans ((program_respects p (same_append
             (x := x) (x' := x) (fun _ => rfl) hz.2)).trans hit)⟩,
         fun yes => yes.elim fun z hz => ⟨shorten h z, (val x z).symm.trans hz.2⟩⟩
        (any_iff _ _).symm⟩

theorem verified (h : q ≤ m) (p : Program (Fin (n+q))) (spec : Checks p f)
    (cost : 2*p.size ≤ s) : Listed n m s f :=
  have eq := reindex_size p (widen (n := n) h)
  introduce h p spec (enumerated _ (Nat.le_trans (Nat.le_of_eq (congrArg (2*·) eq)) cost))

theorem no_witness {p : Program (Fin n)} (sol : Solves p f) :
    Checks (q := 0) p f :=
  fun x => (sol x).trans
    ⟨fun hit => ⟨fun _ => false, hit⟩, fun yes => yes.elim fun _ hit => hit⟩

theorem deterministic (p : Program (Fin n)) (cost : 2*p.size ≤ s) :
    Listed n m s (fun x => output p x = true) :=
  verified (q := 0) (Nat.zero_le _) p (no_witness (fun _ => Iff.rfl)) cost

theorem monotone {g : Word n → Bool} (fit : Fits s g) :
    Listed n m s (fun x => g x = true) :=
  ((Test.exact_model g s).mp fit).elim fun p hp =>
    let inc := widen (n := n) (Nat.zero_le m)
    have sol : Solves p (fun x => g x = true) := fun x => bit_congr (hp.2.2 x).symm
    introduce (Nat.zero_le m) p (no_witness sol) <|
      Catalogue.covers (reindex p inc) ((reindex_negs p inc).trans hp.2.1)
        (Nat.le_trans (Nat.le_of_eq (reindex_size p inc)) hp.1)
        (positive_pins _)

end PNP.Pure.Hostile

#print axioms PNP.Pure.Hostile.positive_pins
#print axioms PNP.Pure.Hostile.all_pins
#print axioms PNP.Pure.Hostile.free
#print axioms PNP.Pure.Hostile.enumerated
#print axioms PNP.Pure.Hostile.padding
#print axioms PNP.Pure.Hostile.agrees
#print axioms PNP.Pure.Hostile.introduce
#print axioms PNP.Pure.Hostile.verified
#print axioms PNP.Pure.Hostile.no_witness
#print axioms PNP.Pure.Hostile.deterministic
#print axioms PNP.Pure.Hostile.monotone
