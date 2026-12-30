import Std

/-!
# Monotone cuts of a circuit transcript

Named wires allow unrestricted fan-out. A let-binding keeps the cost of
an intermediate signal independent of how often it is used afterwards.
-/

namespace PNP

abbrev Val (W : Type) := W → Prop

def push {W : Type} (v : Val W) (b : Prop) : Val (Option W)
  | none => b
  | some i => v i

inductive Bin
  | both
  | either

def Bin.eval : Bin → Prop → Prop → Prop
  | .both => And
  | .either => Or

inductive Program : Type → Type 1 where
  | output {W} (i : W) : Program W
  | const {W} (b : Bool) : Program (Option W) → Program W
  | gate {W} (op : Bin) (i j : W) : Program (Option W) → Program W
  | inv {W} (i : W) : Program (Option W) → Program W

variable {W : Type}

/-- Existence of a monotone computation costing at most the given budget.
    `bind` introduces a reusable wire whose computation is billed once. -/
inductive Mono : {W : Type} → Nat → (Val W → Prop) → Prop where
  | pin {W : Type} (i : W) : Mono 0 (fun v => v i)
  | lit {W : Type} (b : Bool) : Mono (W := W) 0 (fun _ => b = true)
  | gate {W : Type} {g h : Val W → Prop} {a b : Nat} (op : Bin) :
      Mono a g → Mono b h → Mono (a + b + 1) (fun v => op.eval (g v) (h v))
  | bind {W : Type} {g : Val W → Prop} {h : Val (Option W) → Prop} {a b : Nat} :
      Mono a g → Mono b h → Mono (a + b) (fun v => h (push v (g v)))

theorem Mono.agree {s : Nat} {g h : Val W → Prop} (p : Mono s g)
    (eq : ∀ v, g v ↔ h v) : Mono s h :=
  (funext fun v => propext (eq v) : g = h) ▸ p

namespace Program

def size {W : Type} : Program W → Nat
  | .output _ => 0
  | .const _ p => p.size
  | .gate _ _ _ p | .inv _ p => p.size + 1

def negs {W : Type} : Program W → Nat
  | .output _ => 0
  | .const _ p | .gate _ _ _ p => p.negs
  | .inv _ p => p.negs + 1

def eval {W : Type} : Program W → Val W → Prop
  | .output i, v => v i
  | .const b p, v => p.eval (push v (b = true))
  | .gate op i j p, v => p.eval (push v (op.eval (v i) (v j)))
  | .inv i p, v => p.eval (push v (¬ v i))

open Classical in
noncomputable def code {W : Type} : Program W → Val W → Nat
  | .output i, v => if v i then 1 else 0
  | .const b p, v => p.code (push v (b = true))
  | .gate op i j p, v => p.code (push v (op.eval (v i) (v j)))
  | .inv i p, v => (if v i then 2 ^ p.negs * 2 else 0) + p.code (push v (¬ v i))

theorem code_bound (p : Program W) (v : Val W) : p.code v < 2 ^ p.negs * 2 := by
  induction p with
  | inv i p ih =>
    have hi := ih (push v (¬ v i))
    simp only [code, negs, Nat.pow_succ]
    grind
  | output i => grind [code, negs]
  | const b p ih => exact ih (push v (b = true))
  | gate op i j p ih => exact ih (push v (op.eval (v i) (v j)))

theorem freeze {s : Nat} {f : Val (Option W) → Prop} (b : Bool)
    (hf : Mono s f) : Mono s (fun v => f (push v (b = true))) :=
  Nat.zero_add s ▸ Mono.bind (Mono.lit b) hf

theorem cut (p : Program W) (t : Nat) :
    Mono p.size (fun v => t < p.code v) := by
  induction p generalizing t with
  | inv i p ih =>
    by_cases ht : t < 2 ^ p.negs * 2
    · refine (Mono.gate .either (freeze true (ih t)) (Mono.pin i)).agree fun v => ?_
      simp [code, Bin.eval]
      grind
    · refine (Mono.gate .both (freeze false (ih (t - 2 ^ p.negs * 2))) (Mono.pin i)).agree
        fun v => ?_
      have hv := p.code_bound (push v (¬ v i))
      simp [code, Bin.eval]
      grind
  | output i =>
    cases t with
    | zero => exact (Mono.pin i).agree fun v => by grind [code]
    | succ t => exact (Mono.lit false).agree fun v => by grind [code]
  | const b p ih => exact freeze b (ih t)
  | gate op i j p ih =>
    simpa only [size, code, Nat.add_comm 1 p.size] using
      Mono.bind (Mono.gate op (.pin i) (.pin j)) (ih t)

theorem output_parity (p : Program W) (v : Val W) :
    p.code v % 2 = 1 ↔ p.eval v := by
  induction p with
  | inv i p ih =>
    have hi := ih (push v (¬ v i))
    simp only [code, eval]
    grind
  | output i => grind [code, eval]
  | const b p ih => exact ih (push v (b = true))
  | gate op i j p ih => exact ih (push v (op.eval (v i) (v j)))

end Program

theorem Mono.increasing {s : Nat} {g : Val W → Prop} (c : Mono s g)
    {x y : Val W} (h : ∀ i, x i → y i) : g x → g y := by
  induction c with
  | bind _ _ ih₁ ih₂ => exact ih₂ fun | none => ih₁ h | some i => h i
  | pin i => exact h i
  | lit _ => exact id
  | gate op _ _ ihl ihr =>
    cases op with
    | both => exact And.imp (ihl h) (ihr h)
    | either => exact Or.imp (ihl h) (ihr h)

#print axioms Program.code_bound
#print axioms Program.cut
#print axioms Program.output_parity
#print axioms Mono.increasing

end PNP
