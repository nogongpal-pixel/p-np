import PNP.PureSharing

/-!
# Two signals per wire

Given the two polarities of each input at zero extra cost, every internal
binary gate needs at most two monotone gates. NOT gates exchange the two
representations. Correctness is required only on the specified family X.
-/

namespace PNP.Pure

variable {W V X : Type} {e : X → Input V} {word : X → Input W}

def Ready (e : X → Input V) (word : X → Input W) :=
  ∀ i, Real e (fun x => word x i) 0 ∧ Real e (fun x => !(word x i)) 0

def dual : Bin → Bin
  | .both => .either
  | .either => .both

theorem deMorgan (op : Bin) (u v : Bool) :
    combine (dual op) (!u) (!v) = !(combine op u v) :=
  match op, u, v with
  | .both, true, true | .both, true, false | .both, false, true | .both, false, false
  | .either, true, true | .either, true, false | .either, false, true | .either, false, false => rfl

theorem involution (b : Bool) : b = !!b :=
  match b with
  | false => rfl
  | true => rfl

theorem Ready.constant (r : Ready e word) (b : Bool) :
    Ready e (supply word (fun _ => b)) :=
  fun
  | none => ⟨.lit e b, .lit e (!b)⟩
  | some i => r i

theorem Ready.flip (r : Ready e word) (i : W) :
    Ready e (supply word (fun x => !(word x i))) :=
  fun
  | none => ⟨(r i).2, (r i).1.agree fun _ => involution _⟩
  | some j => r j

theorem Ready.push (r : Ready e word) (u : X → Bool) :
    Ready (supply (supply e u) (fun x => !(u x))) (supply word u) :=
  fun
  | none => ⟨.pin _ (some none), .pin _ none⟩
  | some i => ⟨((r i).1.lift u).lift _, ((r i).2.lift u).lift _⟩

theorem simulate (p : Program W) (r : Ready e word) :
    Real e (fun x => output p (word x)) (2 * p.size) := by
  induction p generalizing V with
  | output i => exact (r i).1
  | const b p ih => exact ih (r.constant b)
  | inv i p ih =>
    exact (ih (r.flip i)).weaken (Nat.le_add_right (2*p.size) 2)
  | gate op i j p ih =>
    let u := fun x => combine op (word x i) (word x j)
    have pos : Real e u 1 := Real.gate op (r i).1 (r j).1
    have neg : Real e (fun x => !(u x)) 1 :=
      (Real.gate (dual op) (r i).2 (r j).2).agree fun _ => deMorgan _ _ _
    exact pos.bind ((neg.lift u).bind (ih (r.push u)))

theorem simulate_on {k : Nat} (p : Program W) (xs : List W)
    (all : ∀ i, i ∈ xs) (input : X → Input W)
    (neg : ∀ i, Real input (fun x => !(input x i)) k) :
    Real input (fun x => output p (input x)) (2 * p.size + k * xs.length) :=
  Real.list xs (fun i x => !(input x i)) (fun i _ => neg i)
    (fun _ lift inv => simulate p fun i => ⟨lift (.pin input i), inv i (all i)⟩)

end PNP.Pure

#print axioms PNP.Pure.simulate
#print axioms PNP.Pure.simulate_on
