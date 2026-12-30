import PNP.PureBalanceWitnesses

/-!
# Uniform separation through final states

The time bound applies to one fixed transition table at every length.
In a collision the two lengths may differ. The universal conditions
below retain double negation, without a search bound or a choice principle.
-/

namespace PNP.Pure.Tape.Uniform

variable {Q Γ : Type} {F : Family}

def Stops (M : Machine Q Γ) (time : Nat → Nat) :=
  ∀ n (x : Word n), M.halted (M.after x (time n)).state = true

def Ambiguous (F : Family) (M : Machine Q Γ) (time : Nat → Nat) :=
  ∃ (n m : Nat) (x : Word n) (y : Word m), F n x ∧ ¬ F m y ∧
    (M.after x (time n)).state = (M.after y (time m)).state

def Collisions (F : Family) :=
  ∀ {Q Γ : Type} (M : Machine Q Γ) (p : Nat → Nat), Poly p → Stops M p →
    ¬ ¬ Ambiguous F M p

theorem tail {q r : Q} {l : List Q} (h : r ∈ q :: l) : r ≠ q → r ∈ l :=
  match h with
  | .head _ => fun ne => False.elim (ne rfl)
  | .tail _ z => fun _ => z

theorem table {P : Q → Prop} (eq : DecidableEq Q) (states : List Q) :
    ¬ ¬ ∃ a : Q → Bool, ∀ q ∈ states, P q ↔ a q = true :=
  letI := eq
  List.rec (motive := fun l =>
    ¬ ¬ ∃ a : Q → Bool, ∀ q ∈ l, P q ↔ a q = true)
    (fun k => k ⟨fun _ => false, fun _ h => nomatch h⟩)
    (fun q _ ih k => ih fun w => w.elim fun a ok =>
      let step : ∀ b : Bool, (P q ↔ b = true) → False :=
        fun b hb => k ⟨fun r => if r = q then b else a r, fun r h =>
          match eq r q with
          | .isTrue e => (show P r ↔ b = true from e.symm ▸ hb).trans (bit_congr (ite_eq_left e).symm)
          | .isFalse ne => (ok r (tail h ne)).trans
              (bit_congr (ite_eq_right ne).symm)⟩
      step false ⟨fun h => False.elim (step true ⟨fun _ => rfl, fun _ => h⟩),
                  fun e => False.elim (Bool.false_ne_true e)⟩) states

theorem relabel (M : Machine Q Γ) (a : Q → Bool) {n : Nat} (x : Word n) (t : Nat) :
    ({M with accept := a} : Machine Q Γ).after x t = M.after x t :=
  Nat.rec (motive := fun i => ({M with accept := a} : Machine Q Γ).after x i = M.after x i)
    rfl (fun _ ih => congrArg M.step ih) t

theorem stable_label {n : Nat} (lab : Labelled (F n)) (x : Word n)
    (h : ¬ ¬ F n x) : F n x :=
  lab.elim fun b hb => (hb x).mpr <|
    match Bool.decEq (b x) true with
    | .isTrue e => e
    | .isFalse ne => False.elim (h fun y => ne ((hb x).mp y))

theorem excludes (h : Collisions F) : ¬ InP F :=
  fun dec => dec.elim fun _ hq => hq.elim fun _ hg => hg.elim fun M hm =>
    hm.elim fun time spec =>
      h M time spec.1 (fun n x => (spec.2 n x).1) fun w =>
        w.elim fun n wn => wn.elim fun m wm => wm.elim fun x wx => wx.elim fun y pair =>
          pair.2.1 ((spec.2 m y).2.mpr
            ((congrArg M.accept pair.2.2).symm.trans ((spec.2 n x).2.mp pair.1)))

theorem collisions_iff (lab : ∀ n, Labelled (F n)) : Collisions F ↔ ¬ InP F :=
  ⟨excludes, fun outside _ _ M time hp stop no =>
    let pos := fun q =>
      ∃ (n : Nat) (x : Word n), F n x ∧ (M.after x (time n)).state = q
    have read : ∀ n (x : Word n), F n x ↔ pos (M.after x (time n)).state :=
      fun n x => ⟨fun hx => ⟨n,x,hx,rfl⟩, fun w => stable_label (lab n) x fun bad =>
        w.elim fun m wm => wm.elim fun y pair => no ⟨m,n,y,x,pair.1,bad,pair.2⟩⟩
    table (P := pos) M.stateEq M.states fun tab => tab.elim fun a ok =>
      outside ⟨_, _, {M with accept := a}, time, hp, fun n x =>
        have eq := congrArg Config.state (relabel M a x (time n))
        ⟨(congrArg M.halted eq).trans (stop n x), (read n x).trans
          ((ok _ (M.allStates _)).trans (bit_congr (congrArg a eq).symm))⟩⟩⟩

theorem uniform_iff :
    (∃ F, InNP F ∧ Collisions F) ↔ ∃ F, InNP F ∧ ¬InP F :=
  ⟨fun w => w.elim fun F h => ⟨F,h.1,excludes h.2⟩,
   fun w => w.elim fun F h => ⟨F,h.1,(collisions_iff (verifier_labels h.1)).mpr h.2⟩⟩

theorem sufficient (w : ∃ F, InNP F ∧ Collisions F) : ¬PeqNP :=
  fun eq => w.elim fun F h => excludes h.2 ((eq F).mpr h.1)


/-- One certificate per length suffices for all positive inputs. -/
def Shared (F : Family) :=
  ∃ (V : Family) (q : Nat → Nat), InP V ∧ Poly q ∧
    (∀ n (x : Word n) (y : Word (q n)), V (n+q n) (append x y) → F n x) ∧
    ∀ n, ∃ y : Word (q n), ∀ x, F n x → V (n+q n) (append x y)

theorem p_shared (h : InP F) : Shared F :=
  ⟨F, fun _ => 0, h, .constant 0, fun _ _ _ e => e, fun _ => ⟨fun _ => false, fun _ e => e⟩⟩

theorem shared_np (h : Shared F) : InNP F :=
  h.elim fun V hv => hv.elim fun q spec =>
    ⟨V, q, spec.1, spec.2.1, fun n x =>
      ⟨fun e => (spec.2.2.2 n).elim fun y ok => ⟨y,ok x e⟩,
       fun w => w.elim fun y => spec.2.2.1 n x y⟩⟩

theorem shared_small (h : Shared F) : Small F :=
  h.elim fun _ hv => hv.elim fun q spec =>
    (p_subset_small spec.1).elim fun _ hp =>
      ⟨_, hp.1.compose (Poly.variableN.add spec.2.1), fun n =>
        (spec.2.2.2 n).elim fun y ok => (hp.2 (n+q n)).elim fun a ha =>
          (Available.substitute a (Balance.fixed_pins n y)).elim fun b hb =>
            ⟨b,Nat.le_trans hb.1 ha.1,fun x =>
              Iff.trans ⟨ok x,spec.2.2.1 n x y⟩
                ((ha.2 _).trans (bit_congr (hb.2 x).symm))⟩⟩

theorem shared_split : PeqNP ↔
    (∀ F, InNP F → Shared F) ∧ (∀ F, Shared F → InP F) :=
  ⟨fun eq => ⟨fun F h => p_shared ((eq F).mpr h), fun F h => (eq F).mpr (shared_np h)⟩,
   fun h F => ⟨p_subset_np,fun w => h.2 F (h.1 F w)⟩⟩

theorem shared_route (w : ∃ F, Shared F ∧ Collisions F) :
    (∃ F, InNP F ∧ Small F ∧ ¬InP F) ∧ ¬ PeqNP :=
  w.elim fun F h =>
    ⟨⟨F,shared_np h.1,shared_small h.1,excludes h.2⟩, sufficient ⟨F,shared_np h.1,h.2⟩⟩


/-- No halting guarantee is required in a trial. -/
structure Trial where
  Q : Type
  Γ : Type
  machine : Machine Q Γ
  time : Nat → Nat
  bound : Poly time

/-- A clock misses an input, or a terminal readout cannot separate two labels. -/
def Fails (F : Family) (t : Trial) (b : Nat) :=
  (∃ (n : Nat) (x : Word n), n ≤ b ∧
    t.machine.halted (t.machine.after x (t.time n)).state ≠ true) ∨
  (∃ (n m : Nat) (x : Word n) (y : Word m), n ≤ b ∧ m ≤ b ∧ F n x ∧ ¬ F m y ∧
    (t.machine.after x (t.time n)).state = (t.machine.after y (t.time m)).state)

def FiniteObstructions (F : Family) :=
  ∀ L : List Trial, ¬ ¬ ∃ b, ∀ t ∈ L, Fails F t b

theorem more {t : Trial} {a b : Nat} (h : Fails F t a) (le : a ≤ b) : Fails F t b :=
  h.elim (fun u => u.elim fun n hn => hn.elim fun x bad =>
    .inl ⟨n,x,Nat.le_trans bad.1 le,bad.2⟩)
    (fun v => v.elim fun n hn => hn.elim fun m hm => hm.elim fun x hx => hx.elim fun y bad =>
      .inr ⟨n,m,x,y,Nat.le_trans bad.1 le,Nat.le_trans bad.2.1 le,bad.2.2⟩)

theorem obstruction (h : Collisions F) (t : Trial) : ¬ ¬ ∃ b, Fails F t b :=
  fun no =>
    have stop : Stops t.machine t.time :=
      fun n x =>
        match Bool.decEq (t.machine.halted (t.machine.after x (t.time n)).state) true with
        | .isTrue e => e
        | .isFalse ne => False.elim (no ⟨n,.inl ⟨n,x,Nat.le_refl _,ne⟩⟩)
    h t.machine t.time t.bound stop fun w =>
      w.elim fun n hn => hn.elim fun m hm => hm.elim fun x hx => hx.elim fun y bad =>
        no ⟨n+m,.inr ⟨n,m,x,y,Nat.le_add_right _ _,Nat.le_add_left _ _,bad⟩⟩

theorem simultaneous (h : Collisions F) : FiniteObstructions F :=
  List.rec (motive := fun L => ¬ ¬ ∃ b, ∀ t ∈ L, Fails F t b)
    (fun no => no ⟨0,fun _ e => nomatch e⟩)
    (fun t _ ih no => obstruction h t fun one => one.elim fun a ha =>
      ih fun all => all.elim fun b hb =>
        no ⟨a+b,fun _ e =>
          match e with
          | .head _ => more ha (Nat.le_add_right _ _)
          | .tail _ mem => more (hb _ mem) (Nat.le_add_left _ _)⟩)

theorem from_finite (h : FiniteObstructions F) : Collisions F :=
  fun {_ _} M time hp stop bad =>
    let t : Trial := ⟨_,_,M,time,hp⟩
    h [t] fun all => all.elim fun _ fail =>
      (fail t (.head _)).elim
        (fun u => u.elim fun n hn => hn.elim fun x hx => hx.2 (stop n x))
        (fun v => v.elim fun n hn => hn.elim fun m hm => hm.elim fun x hx =>
          hx.elim fun y hy => bad ⟨n,m,x,y,hy.2.2⟩)

theorem finite_iff (h : InNP F) : FiniteObstructions F ↔ ¬InP F :=
  (Iff.intro from_finite simultaneous).trans (collisions_iff (verifier_labels h))

end PNP.Pure.Tape.Uniform

#print axioms PNP.Pure.Tape.Uniform.tail
#print axioms PNP.Pure.Tape.Uniform.table
#print axioms PNP.Pure.Tape.Uniform.relabel
#print axioms PNP.Pure.Tape.Uniform.stable_label
#print axioms PNP.Pure.Tape.Uniform.excludes
#print axioms PNP.Pure.Tape.Uniform.collisions_iff
#print axioms PNP.Pure.Tape.Uniform.uniform_iff
#print axioms PNP.Pure.Tape.Uniform.sufficient
#print axioms PNP.Pure.Tape.Uniform.p_shared
#print axioms PNP.Pure.Tape.Uniform.shared_np
#print axioms PNP.Pure.Tape.Uniform.shared_small
#print axioms PNP.Pure.Tape.Uniform.shared_split
#print axioms PNP.Pure.Tape.Uniform.shared_route
#print axioms PNP.Pure.Tape.Uniform.more
#print axioms PNP.Pure.Tape.Uniform.obstruction
#print axioms PNP.Pure.Tape.Uniform.simultaneous
#print axioms PNP.Pure.Tape.Uniform.from_finite
#print axioms PNP.Pure.Tape.Uniform.finite_iff

namespace PNP.Pure.Tape.Uniform.Threshold

abbrev State (k : Nat) := Fin (k+1) × Bool

variable {n s t : Nat}

def tick (s : Nat) (q : State s) (a : Option Bool) : Instruction (State s) (Option Bool) :=
  if h : q.1.val < s then ⟨(⟨q.1.val+1,Nat.succ_lt_succ h⟩,a.isSome),a,.right⟩
  else ⟨q,a,.stay⟩

def machine (s : Nat) : Machine (State s) (Option Bool) where
  states := cross Prod.mk Lift.bits (positions (s+1))
  symbols := [none, some false, some true]
  allStates q := cross_has Prod.mk (positions_all _ q.1) (Lift.allBits q.2)
  allSymbols
    | none => .head _
    | some false => .tail _ (.head _)
    | some true => .tail _ (.tail _ (.head _))
  stateEq := inferInstance
  symbolEq := inferInstance
  start := (⟨0,Nat.zero_lt_succ s⟩,true)
  blank := none
  code := some
  distinct h := nomatch h
  nonblank _ h := nomatch h
  rule := tick s
  accept := Prod.snd
  halted q := decide (s ≤ q.1.val)
  absorbing _ h _ := dite_eq_right (Nat.not_lt_of_ge ((truth _).mp h))

def Inv (s : Nat) (x : Word n) (t : Nat) :=
  let z := (machine s).after x t
  z.state.1.val = t ∧ z.head = t ∧
    ∀ j, t ≤ j → z.cells j = ((machine s).load x).cells j

theorem step {x : Word n} (h : Inv s x t) (lt : t < s) :
    Inv s x (t+1) ∧ ((machine s).after x (t+1)).state.2 =
      (((machine s).load x).cells t).isSome :=
  let z := (machine s).after x t
  have b : z.state.1.val < s := Nat.lt_of_le_of_lt (Nat.le_of_eq h.1) lt
  have e : tick s z.state (z.cells z.head) =
      ⟨(⟨z.state.1.val+1,Nat.succ_lt_succ b⟩,(z.cells z.head).isSome),z.cells z.head,.right⟩ :=
    dite_eq_left b
  ⟨⟨(congrArg (fun a : Instruction (State s) (Option Bool) => a.next.1.val) e).trans (congrArg Nat.succ h.1),
     (congrArg (fun a : Instruction (State s) (Option Bool) => advance z.head a.move) e).trans (congrArg Nat.succ h.2.1),
     fun j le => (ite_eq_right (show j ≠ z.head from fun eq =>
       Nat.not_lt_of_ge le (Nat.lt_succ_of_le (Nat.le_of_eq (eq.trans h.2.1))))).trans
         (h.2.2 j (Nat.le_of_succ_le le))⟩,
   (congrArg (fun a : Instruction (State s) (Option Bool) => a.next.2) e).trans (congrArg Option.isSome
     ((congrArg z.cells h.2.1).trans (h.2.2 t (Nat.le_refl _))))⟩

theorem run (x : Word n) (h : t ≤ s) : Inv s x t :=
  Nat.rec (motive := fun i => i ≤ s → Inv s x i)
    (fun _ => ⟨rfl,rfl,fun _ _ => rfl⟩)
    (fun _ ih hi => (step (ih (Nat.le_of_succ_le hi)) hi).1) t h

def language (k : Nat) : Family := fun n _ => k < n

theorem in_p (k : Nat) : InP (language k) :=
  ⟨_,_,machine (k+1),_,Poly.constant (k+1),fun _ x =>
    have reached := run x (Nat.le_refl (k+1))
    have answer := (step (run x (Nat.le_succ k)) (Nat.lt_succ_self k)).2
    ⟨(truth _).mpr (Nat.le_of_eq reached.1.symm),
     Iff.trans (b := (((machine (k+1)).load x).cells k).isSome = true)
       ⟨fun h => congrArg Option.isSome (show ((machine (k+1)).load x).cells k =
           some (x ⟨k,h⟩) from dite_eq_left h),
        fun yes => Nat.lt_of_not_ge fun ge =>
          Bool.false_ne_true ((congrArg Option.isSome (show
            ((machine (k+1)).load x).cells k = none from dite_eq_right
              (Nat.not_lt_of_ge ge))).symm.trans yes)⟩ (bit_congr answer.symm)⟩⟩

theorem free (k n : Nat) : ∃ p : Program (Fin n), p.size = 0 ∧ Solves p (language k n) :=
  ⟨.const (decide (k < n)) (.output none),rfl,fun _ => (truth (k < n)).symm⟩

end PNP.Pure.Tape.Uniform.Threshold

namespace PNP.Pure.Tape.Uniform

variable {A : Type}

theorem shrink {x : A} {L : List A} (h : x ∈ L) :
    ∃ R : List A, R.length+1 = L.length ∧ ∀ y ∈ L, y ≠ x → y ∈ R :=
  List.Mem.rec (motive := fun l _ =>
      ∃ r : List A, r.length+1 = l.length ∧ ∀ y ∈ l, y ≠ x → y ∈ r)
    (fun l => ⟨l,rfl,fun _ m => tail m⟩)
    (fun a {_} _ ih => ih.elim fun r ok =>
      ⟨a::r, congrArg Nat.succ ok.1, fun _ m =>
        match m with
        | .head _ => fun _ => .head _
        | .tail _ z => fun ne => .tail _ (ok.2 _ z ne)⟩) h

theorem first_pair (eq : DecidableEq A) (f : Nat → A) (n : Nat) :
    (∃ i, i ≤ n ∧ f (i+1) = f 0) ∨ (∀ i, i ≤ n → f (i+1) ≠ f 0) :=
  Nat.rec (motive := fun j =>
    (∃ i, i ≤ j ∧ f (i+1) = f 0) ∨ (∀ i, i ≤ j → f (i+1) ≠ f 0))
    (match eq (f 1) (f 0) with
      | .isTrue h => .inl ⟨0,Nat.le_refl _,h⟩
      | .isFalse ne => .inr fun _ hi e => ne
          ((congrArg (fun j => f (j+1)) (Nat.eq_zero_of_le_zero hi)).symm.trans e))
    (fun j ih => ih.elim
      (fun w => w.elim fun i e => .inl ⟨i,Nat.le_succ_of_le e.1,e.2⟩)
      (fun no =>
        match eq (f (j+1+1)) (f 0) with
        | .isTrue h => .inl ⟨j+1,Nat.le_refl _,h⟩
        | .isFalse ne => .inr fun i hi e => (Nat.lt_or_eq_of_le hi).elim
          (fun lt => no i (Nat.le_of_lt_succ lt) e)
          (fun same => ne ((congrArg (fun k => f (k+1)) same).symm.trans e)))) n

theorem repeat_pair (eq : DecidableEq A) (n : Nat) :
    ∀ (L : List A), L.length = n → ∀ f : Nat → A, (∀ i, i ≤ n → f i ∈ L) →
      ∃ i j, i < j ∧ j ≤ n ∧ f i = f j :=
  Nat.rec (motive := fun k =>
    ∀ (L : List A), L.length = k → ∀ f : Nat → A, (∀ i, i ≤ k → f i ∈ L) →
      ∃ i j, i < j ∧ j ≤ k ∧ f i = f j)
    (fun _ len _ all => (shrink (all 0 (Nat.le_refl _))).elim fun _ small =>
      False.elim (Nat.noConfusion (small.1.trans len)))
    (fun k ih _ len f all =>
      (first_pair eq f k).elim
        (fun w => w.elim fun i hi =>
          ⟨0,i+1,Nat.zero_lt_succ _,Nat.succ_le_succ hi.1,hi.2.symm⟩)
        (fun no => (shrink (all 0 (Nat.zero_le _))).elim fun r small =>
          (ih r (Nat.succ.inj (small.1.trans len)) (fun i => f (i+1))
            (fun i hi => small.2 _ (all _ (Nat.succ_le_succ hi)) (no i hi))).elim
            fun i xi => xi.elim fun j xj =>
              ⟨i+1,j+1,Nat.succ_lt_succ xj.1,Nat.succ_le_succ xj.2.1,xj.2.2⟩)) n

/-- Duplicates in state lists cause a harmless overestimate. -/
def capacity : List Trial → Nat
  | [] => 1
  | t :: L => t.machine.states.length * capacity L

def zeros (n : Nat) : Word n := fun _ => false

def observe (t : Trial) (n : Nat) := (t.machine.after (zeros n) (t.time n)).state

def Recorded (L : List Trial) :=
  ∃ (A : Type) (_ : DecidableEq A) (l : List A) (f : Nat → A),
    l.length = capacity L ∧ (∀ i, f i ∈ l) ∧
    ∀ i j, f i = f j → ∀ t ∈ L, observe t i = observe t j

theorem recorded (L : List Trial) : Recorded L :=
  List.rec (motive := Recorded)
    ⟨Unit,inferInstance,[()],fun _ => (),rfl,fun _ => .head _,fun _ _ _ _ e => nomatch e⟩
    (fun t _ ih => ih.elim fun B d => d.elim fun eq w =>
      w.elim fun l u => u.elim fun f desc =>
        letI := t.machine.stateEq
        letI := eq
        ⟨t.Q × B,inferInstance,cross Prod.mk l t.machine.states,
         fun i => (observe t i,f i),
         (cross_size _ _ _).trans (congrArg (Nat.mul _) desc.1),
         fun i => cross_has Prod.mk (t.machine.allStates _) (desc.2.1 i),
         fun i j e _ mem =>
           match mem with
           | .head _ => congrArg Prod.fst e
           | .tail _ tail_mem => desc.2.2 i j (congrArg Prod.snd e) _ tail_mem⟩) L

theorem common_pair (L : List Trial) :
    ∃ i j, i < j ∧ j ≤ capacity L ∧ ∀ t ∈ L, observe t i = observe t j :=
  (recorded L).elim fun _ d => d.elim fun eq w => w.elim fun l u =>
    u.elim fun f desc =>
      (repeat_pair eq _ l desc.1 f (fun i _ => desc.2.1 i)).elim fun i wi =>
        wi.elim fun j wj => ⟨i,j,wj.1,wj.2.1,desc.2.2 _ _ wj.2.2⟩

/-- Even a language in P can fool any list selected before the language. -/
theorem changing_language (L : List Trial) :
    ∃ F : Family, InP F ∧ Shared F ∧ (∀ n, Increasing (F n)) ∧
      (∀ n, ∃ p : Program (Fin n), p.size = 0 ∧ Solves p (F n)) ∧
      ∀ t ∈ L, Fails F t (capacity L) :=
  (common_pair L).elim fun i wi => wi.elim fun j wj =>
    ⟨Threshold.language i,Threshold.in_p i,p_shared (Threshold.in_p i),
      fun _ _ _ _ h => h,Threshold.free i,fun t ht =>
        .inr ⟨j,i,zeros j,zeros i,wj.2.1,Nat.le_trans (Nat.le_of_lt wj.1) wj.2.1,
          wj.1,Nat.lt_irrefl i,(wj.2.2 t ht).symm⟩⟩

end PNP.Pure.Tape.Uniform

#print axioms PNP.Pure.Tape.Uniform.Threshold.step
#print axioms PNP.Pure.Tape.Uniform.Threshold.run
#print axioms PNP.Pure.Tape.Uniform.Threshold.in_p
#print axioms PNP.Pure.Tape.Uniform.Threshold.free
#print axioms PNP.Pure.Tape.Uniform.shrink
#print axioms PNP.Pure.Tape.Uniform.first_pair
#print axioms PNP.Pure.Tape.Uniform.repeat_pair
#print axioms PNP.Pure.Tape.Uniform.recorded
#print axioms PNP.Pure.Tape.Uniform.common_pair
#print axioms PNP.Pure.Tape.Uniform.changing_language
