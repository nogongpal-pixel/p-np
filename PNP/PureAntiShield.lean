import PNP.PureAntiAfter
import PNP.PureAntiBarrier

/-!
# A per-implementation restriction, independent of any resource exponent

One program prefix may be selected by the machine. If it rejects the
whole prefix, some word with that prefix should have a protected checkpoint.
The requirement mentions neither a target language nor its verifier.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

open Universal

variable {Q Γ : Type} {n L u t R : Nat} {x : Word n} {M : Machine Q Γ}
  {J : List Nat} {p : Nat → Nat}

theorem after_lower (sz : TableauProof.Fits M L R n)
    (lower : ¬Brief M x R L) (stop : M.halted (M.after x t).state = true)
    (no : M.result x t = false) (unseen : L ∉ J)
    (bound : u + M.symbols.length ^ J.length ≤ L) :
    AnomalyAt M (M.after x u) L J := by
  obtain ⟨A,⟨W⟩⟩ := cache_exists M J
  let c := M.after x u
  let S := track W x unseen
  have lim := Nat.le_trans (M.drift x u) (Nat.le_trans (Nat.le_add_right _ _) bound)
  have room : u+W.entries.length ≤ L := by rw [W.count]; exact bound
  letI := W.eq
  letI := M.stateEq
  have split := reach_or_barrier (nodes S) (nodes_all S) (Edge S) (edge_known S)
    (entry W c lim) (Breach S) (breach_known S)
  rw [nodes_length] at split
  rcases split with bad | good
  · exact from_escape W unseen (x := x) (c := c) (hc := lim) bad
  obtain ⟨piece⟩ := barrier_segment S (W.encode c.cells) lim
    (fun i _ mem => (W.law c.cells i mem).symm) good
  obtain ⟨_,all⟩ := extend_segment stop no room piece
  exact (excludes_region sz lower all).elim

def Shield (M : Machine Q Γ) (x : Word n) :=
  ∃ u, ∃ J : List Nat, (∀ i, i ∈ J → i < n+n) ∧
    u + M.symbols.length ^ J.length ≤ n+n ∧
    ¬AnomalyAt M (M.after x u) (n+n) J

def Rejects (M : Machine Q Γ) (x : Word n) :=
  ∃ t, M.halted (M.after x t).state = true ∧ M.result x t = false

def RejectPrefix (M : Machine Q Γ) (R : Nat) :=
  ∀ n, ∀ x : Word n, Starts (code M R) x → Rejects M x

def Local (M : Machine Q Γ) :=
  ∃ R, Legal M R ∧ (RejectPrefix M R →
    ∃ n, ∃ x : Word n, Starts (code M R) x ∧ Shield M x)

theorem excludes_shield (legal : Legal M R) (read : Starts (code M R) x)
    (rejects : Rejects M x) (hard : ¬Brief M x R (n+n)) : ¬Shield M x := by
  obtain ⟨t,stop,no⟩ := rejects
  rintro ⟨u,J,room,le,safe⟩
  exact safe (after_lower (fixed_size legal read) hard stop no
    (fun mem => Nat.lt_irrefl _ (room _ mem)) le)

theorem rejects_prefix (legal : Legal M R) (ok : M.Decides p fixed) :
    RejectPrefix M R :=
  fun _ _ start => ⟨_,(ok _ _).1,(fixed_lower M legal start (ok _ _)).1⟩

theorem no_local (ok : M.Decides p fixed) : ¬Local M := by
  rintro ⟨R,legal,one⟩
  have all := rejects_prefix legal ok
  obtain ⟨n,x,read,shield⟩ := one all
  exact excludes_shield legal read (all n x read)
    (fixed_lower M legal read (ok n x)).2 shield

theorem legal_long (legal : Legal M R) (read : Starts (code M R) x) : 8 ≤ n :=
  have poly : Poly headSize := Poly.add (.add .variableN (.constant 1)) certSize_poly
  Nat.le_trans (by decide : 8 ≤ headSize 2)
    (Nat.le_trans (lengths_increase poly legal.1) read.1)

theorem never_shielded (bad : Wrap.Everywhere M)
    (legal : Legal M R) (read : Starts (code M R) x)
    (reject : Rejects M x) : ¬Shield M x :=
  excludes_shield legal read reject
    (bad _ (legal_long legal read) x R legal (fixed_size legal read).2.2.1)

theorem hard_empty : Probe.machine.Decides Probe.clock (fun _ _ => False) ∧
    Poly Probe.clock ∧ ¬Local Probe.machine := by
  refine ⟨Probe.decides_empty,Probe.clock_poly,?_⟩
  rintro ⟨R,legal,one⟩
  have all : RejectPrefix Probe.machine R := by
    intro n x _
    exact ⟨Probe.clock n,(Probe.decides_empty n x).1,
      congrArg Probe.machine.accept (Probe.done x).1⟩
  obtain ⟨n,x,read,shield⟩ := one all
  exact never_shielded (fun _ long x _ size lim => Probe.no_brief size lim long x)
    legal read (all n x read) shield

theorem any_language {F : Family} (fast : InP F) :
    ∃ (U V : Type) (B : Machine U V) (q : Nat → Nat), Poly q ∧ B.Decides q F ∧
      ∀ R, Legal B R → ∀ n, ∀ x : Word n, Starts (code B R) x →
        Rejects B x → ¬Shield B x := by
  obtain ⟨U,V,B,q,poly,ok,bad⟩ := Wrap.counterexample fast
  exact ⟨U,V,B,q,poly,ok,fun _ size _ _ start => never_shielded bad size start⟩

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.after_lower
#print axioms PNP.Pure.Tape.TraceBound.Anti.excludes_shield
#print axioms PNP.Pure.Tape.TraceBound.Anti.rejects_prefix
#print axioms PNP.Pure.Tape.TraceBound.Anti.no_local
#print axioms PNP.Pure.Tape.TraceBound.Anti.legal_long
#print axioms PNP.Pure.Tape.TraceBound.Anti.never_shielded
#print axioms PNP.Pure.Tape.TraceBound.Anti.hard_empty
#print axioms PNP.Pure.Tape.TraceBound.Anti.any_language
