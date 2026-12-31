import PNP.PurePadRounds

/-!
# Every polynomial prefix can be constructed before a simulation

A finite list of coefficients, beginning with the constant term,
reduces the prefix construction to multiplication by input length
and addition of a fixed number of cells. Equality between lengths
is needed only at the particular input under consideration.
-/

namespace PNP.Pure.Tape.Pad.Prefix

variable {p : Nat → Nat}

theorem target_poly (h : Poly p) (single : Bool) :
    Poly (fun n => target single n (p n)) :=
  match single with
  | true => h.add (.constant 1)
  | false => Poly.variableN.mul h

theorem Ready.expand (ready : Ready p) (single : Bool) :
    Ready (fun n => target single n (p n)) :=
  ⟨target_poly ready.1 single, fun {_ _} M mark {_ _} clock ok =>
    ready.2 (machine M mark single) (tagged M mark single)
      ((expense_poly ready.1 single).add clock) (fun n x =>
        (prepared M mark x (p n) single).elim fun _ hi =>
          simulate (implements M mark single) (fun _ => rfl) (fun _ => rfl)
            hi.2 hi.1 (ok n x))⟩

theorem Ready.extra (ready : Ready p) : ∀ c, Ready (fun n => p n + c)
  | 0 => ready
  | c+1 => (extra ready c).expand true

def eval : List Nat → Nat → Nat
  | [], _ => 0
  | a :: s, n => n * eval s n + a

def plus : List Nat → List Nat → List Nat
  | [], t => t
  | a :: s, [] => a :: s
  | a :: s, b :: t => (a+b) :: plus s t

def scale (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: t => (a*b) :: scale a t

def times : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: s, t => plus (0 :: times s t) (scale a t)

theorem eval_plus (n : Nat) : ∀ s t, eval (plus s t) n = eval s n + eval t n
  | [], _ => (Nat.zero_add _).symm
  | _ :: _, [] => rfl
  | a :: s, b :: t =>
    have high := (congrArg (Nat.mul n) (eval_plus n s t)).trans (Nat.mul_add _ _ _)
    (add_eq high (rfl : a+b = a+b)).trans (Nat.add_add_add_comm _ _ _ _)

theorem eval_scale (n a : Nat) : ∀ t, eval (scale a t) n = a * eval t n
  | [] => rfl
  | b :: t =>
    have high := (congrArg (Nat.mul n) (eval_scale n a t)).trans (Vote.swap_left _ _ _)
    (add_eq high (rfl : a*b = a*b)).trans (Nat.mul_add _ _ _).symm

theorem factor (a b k : Nat) : a*k+b*k = (a+b)*k :=
  (add_eq (Nat.mul_comm a k) (Nat.mul_comm b k)).trans
    ((Nat.mul_add _ _ _).symm.trans (Nat.mul_comm _ _))

theorem eval_times (n : Nat) : ∀ s t, eval (times s t) n = eval s n * eval t n
  | [], _ => (Nat.zero_mul _).symm
  | a :: s, t =>
    have high := (congrArg (Nat.mul n) (eval_times n s t)).trans (reassociate _ _ _).symm
    (eval_plus n (0 :: times s t) (scale a t)).trans
      ((add_eq high (eval_scale n a t)).trans (factor _ _ _))

def Represented (p : Nat → Nat) := ∃ s, ∀ n, eval s n = p n

theorem coefficients (h : Poly p) : Represented p :=
  Poly.rec (motive := fun f _ => Represented f)
    (fun a => ⟨[a],fun _ => Nat.zero_add _⟩)
    ⟨[0,1],fun n => Nat.mul_one n⟩
    (fun _ _ h1 h2 => h1.elim fun s hs => h2.elim fun t ht =>
      ⟨plus s t,fun n => (eval_plus n s t).trans (add_eq (hs n) (ht n))⟩)
    (fun _ _ h1 h2 => h1.elim fun s hs => h2.elim fun t ht =>
      ⟨times s t,fun n => (eval_times n s t).trans
        (congr (congrArg Nat.mul (hs n)) (ht n))⟩) h

theorem eval_ready : ∀ s, Ready (eval s)
  | [] => zero_ready
  | a :: s => ((eval_ready s).expand false).extra a

theorem polynomial_ready (h : Poly p) : Ready p :=
  (coefficients h).elim fun s same =>
    ⟨h,fun {_ _} M mark {t F} clock ok =>
      (eval_ready s).2 M mark clock fun n x =>
        (congrArg (fun m => Outcome M (march M (seed M mark x m) (t n)) (F n x))
          (same n)).mpr (ok n x)⟩

end PNP.Pure.Tape.Pad.Prefix

#print axioms PNP.Pure.Tape.Pad.Prefix.target_poly
#print axioms PNP.Pure.Tape.Pad.Prefix.Ready.expand
#print axioms PNP.Pure.Tape.Pad.Prefix.Ready.extra
#print axioms PNP.Pure.Tape.Pad.Prefix.eval_plus
#print axioms PNP.Pure.Tape.Pad.Prefix.eval_scale
#print axioms PNP.Pure.Tape.Pad.Prefix.factor
#print axioms PNP.Pure.Tape.Pad.Prefix.eval_times
#print axioms PNP.Pure.Tape.Pad.Prefix.coefficients
#print axioms PNP.Pure.Tape.Pad.Prefix.eval_ready
#print axioms PNP.Pure.Tape.Pad.Prefix.polynomial_ready
