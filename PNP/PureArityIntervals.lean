import PNP.PureArityCones

/-!
# The certificate example computes the actual linear-clock language

The first non-one position is either an input zero or the end of the
word. On even lengths its parity is odd precisely when the input lies
above an odd prefix but not above the next even prefix.
-/

namespace PNP.Pure.Arity

open Tape Alternating

variable {n m t : Nat} {x : Word n}

def FirstStop (x : Word n) (t : Nat) :=
  t ≤ n ∧ Sub (prefixWord n t) x ∧ ∀ lt : t < n, x ⟨t,lt⟩ ≠ true

theorem extend_run (up : Sub (prefixWord n t) x)
    (lt : t < n) (hit : x ⟨t,lt⟩ = true) : Sub (prefixWord n (t+1)) x :=
  fun i hi =>
    have le : i.val ≤ t := Nat.le_of_lt_succ ((truth _).mp hi)
    (Nat.lt_or_eq_of_le le).elim
      (fun h => up i ((truth _).mpr h))
      (fun eq => (congrArg x (show i = ⟨t,lt⟩ from Fin.ext eq)).trans hit)

theorem run_or_stop (x : Word n) : ∀ t, t ≤ n →
    Sub (prefixWord n t) x ∨ ∃ j, FirstStop x j
  | 0, _ => .inl fun i hi => False.elim (Nat.not_lt_zero i.val ((truth _).mp hi))
  | t+1, lt =>
    (run_or_stop x t (Nat.le_of_succ_le lt)).elim
      (fun up =>
        if h : x ⟨t,lt⟩ = true then .inl (extend_run up lt h)
        else .inr ⟨t, Nat.le_of_succ_le lt, up, fun _ => h⟩)
      .inr

theorem has_stop (x : Word n) : ∃ j, FirstStop x j :=
  (run_or_stop x n (Nat.le_refl _)).elim
    (fun up => ⟨n,Nat.le_refl _,up,fun lt => False.elim (Nat.lt_irrefl _ lt)⟩) id

theorem reading (x : Word n) : ∀ t, t ≤ n → Sub (prefixWord n t) x → Running x t
  | 0, _, _ => start x
  | t+1, lt, up =>
    have old := reading x t (Nat.le_of_succ_le lt)
      (fun i hit => up i (prefix_order _ (Nat.le_succ _) i hit))
    have cell : (machine.load x).cells t = some (x ⟨t,lt⟩) := dite_eq_left lt
    advance_one old (cell.trans
      (congrArg some (up ⟨t,lt⟩ ((truth _).mpr (Nat.lt_succ_self t)))))

theorem result_at_stop (h : FirstStop x t) : machine.result x (n+1) = toggle t :=
  have stop : (machine.load x).cells t ≠ some true :=
    fun yes =>
      if lt : t < n then
        have cell : (machine.load x).cells t = some (x ⟨t,lt⟩) := dite_eq_left lt
        h.2.2 lt (Option.some.inj (cell.symm.trans yes))
      else
        have blank : (machine.load x).cells t = none := dite_eq_right lt
        nomatch blank.symm.trans yes
  have last := end_of_run (reading x t h.1 h.2.1) stop
  have done : Done x (t+1) := congrArg Prod.fst last
  congrArg Prod.snd ((machine.stable _ done (Nat.succ_le_succ h.1)).trans last)

theorem toggle_odd : ∀ t, toggle t = true → ∃ j, t = j+j+1
  | 0, h => nomatch h
  | 1, _ => ⟨0,rfl⟩
  | t+2, h => (toggle_odd t ((involution _).trans h)).elim fun j eq =>
    ⟨j+1, (congrArg (fun u => u+2) eq).trans (congrArg Nat.succ (twice_step j).symm)⟩

theorem at_odd (x : Word (m+m)) : Alternating.language (m+m) x ↔ OddStop m x :=
  ⟨fun yes => (has_stop x).elim fun t stop =>
    (toggle_odd t ((result_at_stop stop).symm.trans yes)).elim fun j eq =>
      have bound : j+j < m+m :=
        Nat.le_trans (Nat.le_of_eq eq.symm) stop.1
      have lt : j < m := Nat.lt_of_not_ge fun ge =>
        Nat.not_le_of_lt bound (Nat.add_le_add ge ge)
      have next : j+j+1 < m+m :=
        Nat.le_trans (Nat.le_of_eq (twice_step j).symm) (Nat.add_le_add lt lt)
      have here : FirstStop x (j+j+1) := eq ▸ stop
      ⟨⟨j,lt⟩, here.2.1, fun up => here.2.2 next
        (up ⟨_,next⟩ ((truth _).mpr (Nat.lt_succ_self _)))⟩,
   fun yes => yes.elim fun i hi =>
    have next : i.val+i.val+1 < m+m :=
      Nat.le_trans (Nat.le_of_eq (twice_step i.val).symm) (Nat.add_le_add i.isLt i.isLt)
    have here : FirstStop x (i.val+i.val+1) :=
      ⟨Nat.le_of_lt next, hi.1, fun lt hit => hi.2 (extend_run hi.1 lt hit)⟩
    (result_at_stop here).trans (congrArg Bool.not (even i.val))⟩

end PNP.Pure.Arity

#print axioms PNP.Pure.Arity.extend_run
#print axioms PNP.Pure.Arity.run_or_stop
#print axioms PNP.Pure.Arity.has_stop
#print axioms PNP.Pure.Arity.reading
#print axioms PNP.Pure.Arity.result_at_stop
#print axioms PNP.Pure.Arity.toggle_odd
#print axioms PNP.Pure.Arity.at_odd
