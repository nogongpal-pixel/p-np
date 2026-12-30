import PNP.PureMachine

/-!
# Circuits for one machine transition

All Boolean wires are indicators of states, head positions or tape
symbols. Each next indicator is an OR over possible state, head and
scanned-symbol triples. Exactly the actual triple is enabled.
-/

namespace PNP.Pure.Tape

variable {Q Γ W : Type} {n t : Nat}

def raw (n : Nat) (x : Word n) := x

theorem selector (z : Bool) (h : Bool → Bool) :
    ((!z && h false) || (z && h true)) = h z :=
  have finish : ∀ b : Bool, (b || false) = b := fun
    | true => rfl
    | false => rfl
  match z with
  | false => finish (h false)
  | true => rfl

theorem unary (h : Bool → Bool) (i : Fin n) : Run (raw n) (fun x => h (x i)) 4 :=
  have bit := Run.pin (k := 0) (raw n) i
  (Run.gate .either (Run.gate .both bit.negate (Run.lit (k := 0) _ (h false)))
    (Run.gate .both bit (Run.lit (k := 0) _ (h true)))).agree fun _ => selector _ h

namespace Machine

variable (M : Machine Q Γ) {c : Word n → Config Q Γ} {e : Word n → Input W}

/-- All queried flags have already been computed and can be freely reused. -/
def Stored (t : Nat) (c : Word n → Config Q Γ) (e : Word n → Input W) :=
  ∀ q ∈ M.queries t, Run e (fun x => M.flag (c x) q) 0

theorem initial (q : Query Q Γ) :
    Run (raw n) (fun x => M.flag (M.load x) q) 4 :=
  match q with
  | .state z => .lit _ (@decide (M.start = z) (M.stateEq _ _))
  | .head j => .lit _ (decide (0 = j))
  | .cell i a =>
    match Nat.decLt i n with
    | .isTrue lt =>
      (unary (fun b => @decide (M.code b = a) (M.symbolEq _ _)) ⟨i,lt⟩).agree fun x =>
        have eq : (M.load x).cells i = M.code (x ⟨i,lt⟩) := dite_eq_left lt
        congrArg (fun z => @decide (z = a) (M.symbolEq _ _)) eq.symm
    | .isFalse ge =>
      (Run.lit (raw n) (@decide (M.blank = a) (M.symbolEq _ _))).agree fun x =>
        have eq : (M.load x).cells i = M.blank := dite_eq_right ge
        congrArg (fun z => @decide (z = a) (M.symbolEq _ _)) eq.symm

theorem effect (store : M.Stored t c e) (r : Scan Q Γ)
    (q : Query Q Γ) (mem : q ∈ M.queries t) :
    Run e (fun x => M.flag (M.applyRule (c x) r) q) 0 :=
  match q with
  | .state z => .lit _ (@decide ((M.rule r.state r.symbol).next = z) (M.stateEq _ _))
  | .head j => .lit _ (decide (advance r.head (M.rule r.state r.symbol).move = j))
  | .cell i a =>
    match decEq i r.head with
    | .isTrue here =>
      (Run.lit e (@decide ((M.rule r.state r.symbol).write = a) (M.symbolEq _ _))).agree fun x =>
        have eq : (M.applyRule (c x) r).cells i = (M.rule r.state r.symbol).write :=
          ite_eq_left here
        congrArg (fun z => @decide (z = a) (M.symbolEq _ _)) eq.symm
    | .isFalse elsewhere =>
      (store (.cell i a) mem).agree fun x =>
        have eq : (M.applyRule (c x) r).cells i = (c x).cells i := ite_eq_right elsewhere
        congrArg (fun z => @decide (z = a) (M.symbolEq _ _)) eq.symm

theorem hot (store : M.Stored t c e) (bound : ∀ x, (c x).head ≤ t) (r : Scan Q Γ) :
    Run e (fun x => M.active (c x) r) 2 :=
  (Nat.lt_or_ge t r.head).elim
    (fun large => (Run.lit e false).agree fun x =>
      (Bool.eq_false_iff.mpr fun h =>
        have eq := congrArg Scan.head ((M.scan_correct (c x) r).mp h)
        Nat.not_le_of_lt large (Nat.le_trans (Nat.le_of_eq eq.symm) (bound x))).symm)
    (fun small => Run.gate .both
      (Run.gate .both (store _ (M.q_state t r.state)) (store _ (M.q_head small)))
      (store _ (M.q_cell small r.symbol)))

def term (q : Query Q Γ) (r : Scan Q Γ) (c : Config Q Γ) :=
  M.active c r && M.flag (M.applyRule c r) q

theorem mux (c : Config Q Γ) (q : Query Q Γ) (bound : c.head ≤ t) :
    Pure.any (fun r => M.term q r c) (M.scans t) = M.flag (M.step c) q :=
  bool_agree <| (any_iff _ _).trans <| Iff.intro
    (fun h => h.elim fun r hr =>
      have pair := (and_bit _ _).mpr hr.2
      have eq := (M.scan_correct c r).mp pair.1
      show M.flag (M.applyRule c (view c)) q = true from eq.symm ▸ pair.2)
    (fun hit => ⟨view c, M.scan_has c bound, (and_bit _ _).mp
      ⟨(M.scan_correct c (view c)).mpr rfl, hit⟩⟩)

theorem transition (store : M.Stored t c e) (bound : ∀ x, (c x).head ≤ t)
    (q : Query Q Γ) (mem : q ∈ M.queries t) :
    Run e (fun x => M.flag (M.step (c x)) q) (4 * (M.scans t).length) :=
  (Run.any (k := 3) (M.scans t) (fun r x => M.term q r (c x))
    (fun r _ => Run.gate .both (M.hot store bound r) (M.effect store r q mem))).agree
      fun x => M.mux (c x) q (bound x)

theorem readout (store : M.Stored t c e) :
    Run e (fun x => M.accept (c x).state) (2 * M.states.length) :=
  (Run.any (k := 1) M.states (fun q x => M.flag (c x) (.state q) && M.accept q)
    (fun q _ => Run.gate .both (store _ (M.q_state t q)) (Run.lit (k := 0) _ (M.accept q)))).agree
    fun x => bool_agree <| (any_iff _ _).trans <| Iff.intro
      (fun h => h.elim fun q hq =>
        have pair := (and_bit _ _).mpr hq.2
        have eq := (@truth _ (M.stateEq (c x).state q)).mp pair.1
        (congrArg M.accept eq).trans pair.2)
      (fun yes => ⟨_, M.allStates (c x).state, (and_bit _ _).mp
        ⟨(@truth _ (M.stateEq _ _)).mpr rfl, yes⟩⟩)

end Machine
end PNP.Pure.Tape

#print axioms PNP.Pure.Tape.Machine.initial
#print axioms PNP.Pure.Tape.Machine.transition
#print axioms PNP.Pure.Tape.Machine.readout
