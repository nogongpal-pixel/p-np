import PNP.PureCrossCountWords

/-!
# Adding finite exception bounds

The sum type records which condition failed. Its two sides need
not use the same type of entries. Iteration gives a union bound
for finitely many conditions with different individual bounds.
-/

namespace PNP.Pure.Tape.CrossCount

variable {k a b : Nat} {P R : Word k → Prop}

theorem weaken (h : Exceptions P a) (le : a ≤ b) (step : ∀ x, P x → R x) :
    Exceptions R b :=
  h.elim fun W hw => hw.elim fun entries he => he.elim fun test ht =>
    ⟨W,entries,test,Nat.le_trans ht.1 le,
      fun x => (ht.2.1 x).elim (fun yes => .inl (step x yes)) .inr,ht.2.2⟩

theorem no_exceptions (all : ∀ x, P x) : Exceptions P 0 :=
  ⟨Unit,[],fun _ _ => False,Nat.le_refl _,
    fun x => .inl (all x),fun _ _ _ bad => False.elim bad⟩

theorem both (first : Exceptions P a) (second : Exceptions R b) :
    Exceptions (fun x => P x ∧ R x) (a+b) :=
  first.elim fun U h => h.elim fun l hl => hl.elim fun f hf =>
  second.elim fun V g => g.elim fun r hr => hr.elim fun t ht =>
    let left : U → U ⊕ V := Sum.inl
    let right : V → U ⊕ V := Sum.inr
    let entries := l.map left ++ r.map right
    let test := fun x => Sum.elim (f x) (t x)
    have size : entries.length = l.length + r.length :=
      (append_size _ _).trans (add_eq (mapped_length _ _) (mapped_length _ _))
    have cover : ∀ x, (P x ∧ R x) ∨ ∃ u ∈ entries, test x u :=
      fun x => (hf.2.1 x).elim
        (fun yes => (ht.2.1 x).elim (fun also => .inl ⟨yes,also⟩)
          (fun bad => .inr <| bad.elim fun v hv =>
            ⟨right v,List.mem_append_right _ (mapped_mem right hv.1),hv.2⟩))
        (fun bad => .inr <| bad.elim fun u hu =>
          ⟨left u,List.mem_append_left _ (mapped_mem left hu.1),hu.2⟩)
    ⟨_,entries,test,Nat.le_trans (Nat.le_of_eq size) (Nat.add_le_add hf.1 ht.1),cover,
      fun x y => fun
        | .inl u => hf.2.2 x y u
        | .inr v => ht.2.2 x y v⟩

def costSum (cost : Nat → Nat) (n : Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j prev => prev + cost j) n

theorem cost_constant (c : Nat) : ∀ n, costSum (fun _ => c) n = n*c
  | 0 => (Nat.zero_mul c).symm
  | n+1 => (congrArg (· + c) (cost_constant c n)).trans (Nat.succ_mul n c).symm

theorem simultaneous (test : Nat → Word k → Prop) (cost : Nat → Nat) :
    ∀ n, (∀ j, j < n → Exceptions (test j) (cost j)) →
      Exceptions (fun x => ∀ j, j < n → test j x) (costSum cost n)
  | 0, _ => no_exceptions (fun _ j hj => False.elim (Nat.not_lt_zero j hj))
  | n+1, each =>
    have prior := simultaneous test cost n (fun j lt => each j (Nat.lt_succ_of_lt lt))
    weaken (both prior (each n (Nat.lt_succ_self _))) (Nat.le_refl _) fun _ h j lt =>
      (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt)).elim (h.1 j)
        (fun eq => eq.symm ▸ h.2)

theorem uniform (test : Nat → Word k → Prop) (c n : Nat)
    (each : ∀ j, j < n → Exceptions (test j) c) :
    Exceptions (fun x => ∀ j, j < n → test j x) (n*c) :=
  weaken (simultaneous test (fun _ => c) n each) (Nat.le_of_eq (cost_constant _ _))
    (fun _ hit => hit)

end PNP.Pure.Tape.CrossCount

#print axioms PNP.Pure.Tape.CrossCount.weaken
#print axioms PNP.Pure.Tape.CrossCount.no_exceptions
#print axioms PNP.Pure.Tape.CrossCount.both
#print axioms PNP.Pure.Tape.CrossCount.cost_constant
#print axioms PNP.Pure.Tape.CrossCount.simultaneous
#print axioms PNP.Pure.Tape.CrossCount.uniform
