import PNP.PureFamily

/-!
# Composition of ordinary programs

Reindex wires, then bind the output of one program at a fresh wire of
another. Both the gate count and the inversion count are additive.
-/

namespace PNP.Pure

def reindex {W V : Type} : Program W → (W → V) → Program V
  | .output i, r => .output (r i)
  | .const b p, r => .const b (reindex p (Option.map r))
  | .gate op i j p, r => .gate op (r i) (r j) (reindex p (Option.map r))
  | .inv i p, r => .inv (r i) (reindex p (Option.map r))

variable {W V : Type}

theorem reindex_size (p : Program W) (r : W → V) :
    (reindex p r).size = p.size := by
  induction p generalizing V with
  | output _ => rfl
  | const _ _ ih => exact ih _
  | inv _ _ ih | gate _ _ _ _ ih => exact congrArg Nat.succ (ih _)

theorem reindex_negs (p : Program W) (r : W → V) :
    (reindex p r).negs = p.negs := by
  induction p generalizing V with
  | output _ => rfl
  | const _ _ ih | gate _ _ _ _ ih => exact ih _
  | inv _ _ ih => exact congrArg Nat.succ (ih _)

theorem reindex_eval (p : Program W) (r : W → V) (x : Input W) (y : Input V)
    (copy : ∀ i, y (r i) = x i) :
    output (reindex p r) y = output p x := by
  induction p generalizing V with
  | output i => exact copy i
  | const b p ih =>
    exact ih (Option.map r) (extend x b) (extend y b)
      fun | none => rfl | some i => copy i
  | inv i p ih =>
    exact ih (Option.map r) (extend x (!x i)) (extend y (!y (r i)))
      fun | none => congrArg Bool.not (copy i) | some j => copy j
  | gate op i j p ih =>
    exact ih (Option.map r) (extend x (combine op (x i) (x j)))
      (extend y (combine op (y (r i)) (y (r j)))) fun
        | none => congr (congrArg (combine op) (copy i)) (copy j)
        | some l => copy l

def stitch {W : Type} : Program W → Program (Option W) → Program W
  | .output i, q => reindex q (fun | none => i | some j => j)
  | .const b p, q => .const b (stitch p (reindex q (Option.map some)))
  | .inv i p, q => .inv i (stitch p (reindex q (Option.map some)))
  | .gate op i j p, q => .gate op i j (stitch p (reindex q (Option.map some)))

theorem stitch_size (p : Program W) (q : Program (Option W)) :
    (stitch p q).size = q.size + p.size := by
  induction p with
  | output _ => exact reindex_size _ _
  | const _ p ih => exact (ih _).trans (add_eq (reindex_size q _) rfl)
  | inv _ p ih | gate _ _ _ p ih =>
    exact congrArg Nat.succ ((ih _).trans (add_eq (reindex_size q _) rfl))

theorem stitch_negs (p : Program W) (q : Program (Option W)) :
    (stitch p q).negs = q.negs + p.negs := by
  induction p with
  | output _ => exact reindex_negs _ _
  | const _ p ih | gate _ _ _ p ih =>
    exact (ih _).trans (add_eq (reindex_negs q _) rfl)
  | inv _ p ih => exact congrArg Nat.succ ((ih _).trans (add_eq (reindex_negs q _) rfl))

theorem stitch_step (p : Program (Option W)) (q : Program (Option W))
    (x : Input W) (b : Bool)
    (ih : ∀ q y, output (stitch p q) y = output q (extend y (output p y))) :
    output (stitch p (reindex q (Option.map some))) (extend x b) =
      output q (extend x (output p (extend x b))) :=
  (ih _ (extend x b)).trans
    (reindex_eval q (Option.map some) _ _ fun | none => rfl | some _ => rfl)

theorem stitch_eval (p : Program W) (q : Program (Option W)) (x : Input W) :
    output (stitch p q) x = output q (extend x (output p x)) := by
  induction p with
  | output i =>
    exact reindex_eval q (fun | none => i | some j => j) (extend x (x i)) x fun | none => rfl | some _ => rfl
  | const b p ih => exact stitch_step p q x b ih
  | inv i p ih => exact stitch_step p q x (!x i) ih
  | gate op i j p ih => exact stitch_step p q x (combine op (x i) (x j)) ih

def joint (op : Bin) (p q : Program W) :=
  stitch p (stitch (reindex q some) (.gate op (some none) none (.output none)))

theorem joint_eval (op : Bin) (p q : Program W) (x : Input W) :
    output (joint op p q) x = combine op (output p x) (output q x) :=
  have copy := reindex_eval q some x (extend x (output p x)) (fun _ => rfl)
  (stitch_eval p _ x).trans <| (stitch_eval (reindex q some) _ _).trans <|
    congrArg (combine op (output p x)) copy

theorem joint_size (op : Bin) (p q : Program W) :
    (joint op p q).size = p.size + q.size + 1 :=
  have reordered : 1 + q.size + p.size = p.size + q.size + 1 :=
    (Nat.add_comm (1 + q.size) _).trans <|
      (congrArg (Nat.add p.size) (Nat.add_comm 1 q.size)).trans
        (Nat.add_assoc p.size q.size 1).symm
  (stitch_size p _).trans <| (add_eq
    ((stitch_size (reindex q some) _).trans (add_eq rfl (reindex_size q some))) rfl).trans
     reordered

theorem joint_negs (op : Bin) (p q : Program W) :
    (joint op p q).negs = q.negs + p.negs :=
  (stitch_negs p _).trans <| add_eq
    ((stitch_negs (reindex q some) _).trans
      ((add_eq rfl (reindex_negs q some)).trans (Nat.zero_add q.negs))) rfl

theorem bit_congr {a b : Bool} (h : a = b) : a = true ↔ b = true :=
  ⟨fun f => h.symm.trans f, fun f => h.trans f⟩

/-- A semantic Test compiles to an ordinary program without inversions.
    Every bind is charged just once and the cost is preserved exactly. -/
theorem Test.compile {P : Input W → Prop} {k : Nat} (h : Test k P) :
    ∃ p : Program W, p.size = k ∧ p.negs = 0 ∧ Solves p P := by
  induction h with
  | pin i => exact ⟨.output i, rfl, rfl, fun _ => Iff.rfl⟩
  | lit b => exact ⟨.const b (.output none), rfl, rfl, fun _ => Iff.rfl⟩
  | agree _ eq ih =>
    exact ih.elim fun p hp =>
      ⟨p, hp.1, hp.2.1, fun x => (eq x).symm.trans (hp.2.2 x)⟩
  | both _ _ ih ih' =>
    exact ih.elim fun p hp => ih'.elim fun q hq =>
      ⟨joint .both p q, (joint_size _ _ _).trans (add_eq (add_eq hp.1 hq.1) rfl),
        (joint_negs _ _ _).trans (add_eq hq.2.1 hp.2.1), fun x =>
          (Iff.intro (And.imp (hp.2.2 x).mp (hq.2.2 x).mp)
            (And.imp (hp.2.2 x).mpr (hq.2.2 x).mpr)).trans
            ((and_bit _ _).trans (bit_congr (joint_eval .both p q x).symm))⟩
  | either _ _ ih ih' =>
    exact ih.elim fun p hp => ih'.elim fun q hq =>
      ⟨joint .either p q, (joint_size _ _ _).trans (add_eq (add_eq hp.1 hq.1) rfl),
        (joint_negs _ _ _).trans (add_eq hq.2.1 hp.2.1), fun x =>
          (Iff.intro (Or.imp (hp.2.2 x).mp (hq.2.2 x).mp)
            (Or.imp (hp.2.2 x).mpr (hq.2.2 x).mpr)).trans
            ((or_bit _ _).trans (bit_congr (joint_eval .either p q x).symm))⟩
  | @bind W g H a b _ _ ih ih' =>
    exact ih.elim fun p hp => ih'.elim fun q hq =>
      ⟨stitch p q, (stitch_size _ _).trans (add_eq hq.1 hp.1),
       (stitch_negs _ _).trans (add_eq hq.2.1 hp.2.1), fun x =>
          have eq := bool_agree (hp.2.2 x)
          (hq.2.2 (extend x (g x))).trans <| bit_congr <|
            (congrArg (fun b => output q (extend x b)) eq).trans (stitch_eval p q x).symm⟩

theorem Test.exact_model (g : Input W → Bool) (k : Nat) :
    Fits k g ↔ ∃ p : Program W, p.size ≤ k ∧ p.negs = 0 ∧ ∀ x, output p x = g x :=
  ⟨fun hg => hg.elim fun _ c => c.2.compile.elim fun p hp =>
     ⟨p, Nat.le_trans (Nat.le_of_eq hp.1) c.1, hp.2.1,
       fun x => bool_agree (hp.2.2 x).symm⟩,
   fun h => h.elim fun p hp =>
    ⟨p.size, hp.1, (compare p 0 false).agree fun x =>
      have zero : rank p x < 1 :=
        Nat.lt_of_lt_of_le (rank_bound p x) (Nat.le_of_eq (congrArg (fun q => 2^q) hp.2.1))
      have not_pos : ¬0 < rank p x := Nat.not_lt_of_ge (Nat.le_of_lt_succ zero)
      ⟨fun yes => yes.elim (fun h => False.elim (not_pos h))
          (fun pair => pair.2.elim (fun e => nomatch e) (bit_congr (hp.2.2 x)).mp),
       fun hit => .inr ⟨Nat.zero_le _, .inr ((bit_congr (hp.2.2 x)).mpr hit)⟩⟩⟩⟩

end PNP.Pure

#print axioms PNP.Pure.stitch_eval
#print axioms PNP.Pure.Test.compile
#print axioms PNP.Pure.Test.exact_model
