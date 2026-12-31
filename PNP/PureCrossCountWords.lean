import PNP.PureWords

/-!
# Finite exception counts for binary words

Each excluded word is associated with an entry in a finite list.
If an entry determines the word pointwise, fewer than 2^k entries
cannot cover all canonical k-bit words. The proof needs no equality
test on entries and no equality of functions.
-/

namespace PNP.Pure.Tape.CrossCount

variable {k : Nat} {l r : List (Word k)} {x y : Word k} {W : Type}

def Distinct (l : List (Word k)) :=
  l.Pairwise (fun x y => ¬Same x y)

theorem split {w : W} {a b : List W} (h : w ∈ a ++ b) : w ∈ a ∨ w ∈ b := by
  induction a with
  | nil => exact .inr h
  | cons u t ih =>
    cases h with
    | head => exact .inl (.head _)
    | tail _ h => exact (ih h).elim (fun old => .inl (.tail _ old)) .inr

theorem append_distinct (left : Distinct l) (right : Distinct r)
    (different : ∀ a ∈ l, ∀ b ∈ r, ¬Same a b) : Distinct (l ++ r) :=
  List.Pairwise.rec (motive := fun t _ =>
      (∀ a ∈ t, ∀ b ∈ r, ¬Same a b) → Distinct (t ++ r))
    (fun _ => right)
    (fun first _ ih guard =>
      .cons (fun b mem => (split mem).elim (first b) (guard _ (.head _) b))
        (ih (fun a ha => guard a (.tail _ ha)))) left different

theorem heads_same {p q : Bool} (agree : Same (snoc x p) (snoc y q)) :
    Same x y :=
  fun i => (snoc_start x p i.val i.isLt).symm.trans
    ((agree _).trans (snoc_start y q i.val i.isLt))

theorem add_bit (h : Distinct l) (p : Bool) :
    Distinct (l.map (fun x => snoc x p)) :=
  List.Pairwise.rec (R := fun a b : Word k => ¬Same a b)
    (motive := fun t _ => Distinct (t.map (fun x => snoc x p)))
    .nil (fun first _ ih =>
      .cons (fun _ mem agree => (map_back _ _ mem).elim fun z hz =>
        first z hz.1 (heads_same (hz.2.symm ▸ agree))) ih) h

theorem bits_differ (l : List (Word k)) :
    ∀ a ∈ l.map (fun x => snoc x false), ∀ b ∈ l.map (fun x => snoc x true), ¬Same a b :=
  fun _ ha _ hb agree =>
    (map_back _ _ ha).elim fun u hu => (map_back _ _ hb).elim fun v hv =>
      have direct : Same (snoc u false) (snoc v true) := hu.2.symm ▸ hv.2.symm ▸ agree
      Bool.noConfusion ((snoc_end u false).symm.trans
        ((direct _).trans (snoc_end v true)))

theorem words_distinct : ∀ k, Distinct (words k)
  | 0 => .cons (fun _ h => nomatch h) .nil
  | k+1 =>
    have prev := words_distinct k
    append_distinct (add_bit prev false) (add_bit prev true) (bits_differ _)

theorem remove_one {b : W} {entries : List W} (hit : b ∈ entries) :
    ∃ spare : List W, spare.length+1 = entries.length ∧
      ∀ c ∈ entries, b ≠ c → c ∈ spare :=
  List.Mem.rec (a := b) (motive := fun t _ =>
      ∃ s : List W, s.length+1 = t.length ∧ ∀ c ∈ t, b ≠ c → c ∈ s)
    (fun tail => ⟨tail,rfl,fun
      | _, .head _, neq => False.elim (neq rfl)
      | _, .tail _ h, _ => h⟩)
    (fun a {_} _ ih => ih.elim fun s hs =>
      ⟨a::s,congrArg Nat.succ hs.1,fun
        | _, .head _, _ => .head _
        | c, .tail _ h, neq => .tail _ (hs.2 c h neq)⟩) hit

def Exceptions (P : Word k → Prop) (bound : Nat) :=
  ∃ W : Type, ∃ entries : List W, ∃ R : Word k → W → Prop,
    entries.length ≤ bound ∧
    (∀ x, P x ∨ ∃ b ∈ entries, R x b) ∧
    ∀ x y b, R x b → R y b → Same x y

def Retained (P : Word k → Prop) (l : List (Word k)) (n : Nat) :=
  ∃ good : List (Word k), Distinct good ∧
    (∀ x ∈ good, x ∈ l ∧ P x) ∧ l.length ≤ good.length + n

theorem retain_words {P : Word k → Prop} {R : Word k → W → Prop}
    (inj : ∀ x y b, R x b → R y b → Same x y) (unique : Distinct l) :
    ∀ entries : List W, (∀ x ∈ l, P x ∨ ∃ b ∈ entries, R x b) →
      Retained P l entries.length :=
  List.Pairwise.rec (R := fun a b : Word k => ¬Same a b)
    (motive := fun t _ => ∀ entries : List W,
      (∀ x ∈ t, P x ∨ ∃ b ∈ entries, R x b) → Retained P t entries.length)
    (fun _ _ => ⟨[],.nil,(fun _ h => nomatch h),Nat.zero_le _⟩)
    (fun {a} {t} different _ ih entries cases =>
      (cases a (.head _)).elim
        (fun pa => (ih entries (fun x h => cases x (.tail _ h))).elim fun good hg =>
          ⟨a::good,.cons (fun x h => different x (hg.2.1 x h).1) hg.1,
            fun
            | _, .head _ => ⟨.head _,pa⟩
            | x, .tail _ h =>
              have old := hg.2.1 x h
              ⟨.tail _ old.1,old.2⟩,
            Nat.le_trans (Nat.succ_le_succ hg.2.2) (Nat.le_of_eq (Nat.succ_add _ _).symm)⟩)
        (fun bad => bad.elim fun b hb =>
          (remove_one hb.1).elim fun spare hs =>
            have rest : ∀ x ∈ t, P x ∨ ∃ c ∈ spare, R x c :=
              fun x hx => (cases x (.tail _ hx)).elim .inl fun hit =>
                .inr <| hit.elim fun c hc =>
                  have ne : b ≠ c := fun eq =>
                    different x hx (inj a x b hb.2 (eq.symm ▸ hc.2))
                  ⟨c,hs.2 c hc.1 ne,hc.2⟩
            (ih spare rest).elim fun good hg =>
              ⟨good,hg.1,fun x h =>
                have old := hg.2.1 x h
                ⟨.tail _ old.1,old.2⟩,
                Nat.le_trans (Nat.succ_le_succ hg.2.2)
                  (Nat.le_of_eq (congrArg (good.length + ·) hs.1))⟩)) unique

theorem many {P : Word k → Prop} {bound : Nat} (ex : Exceptions P bound) :
    ∃ good : List (Word k), Distinct good ∧
      (∀ x ∈ good, x ∈ words k ∧ P x) ∧ 2^k ≤ good.length + bound :=
  ex.elim fun _ h => h.elim fun entries he => he.elim fun _ hr =>
    (retain_words (P := P) hr.2.2 (words_distinct k) entries (fun x _ => hr.2.1 x)).elim
      fun good hg =>
        ⟨good,hg.1,hg.2.1,Nat.le_trans (Nat.le_of_eq (word_count k).symm)
          (Nat.le_trans hg.2.2 (Nat.add_le_add_left hr.1 _))⟩

theorem exists_word {P : Word k → Prop} {bound : Nat} (ex : Exceptions P bound)
    (gap : bound < 2^k) : ∃ x ∈ words k, P x :=
  (many ex).elim fun good hg =>
    have take : ∀ l : List (Word k), (∀ x ∈ l, x ∈ words k ∧ P x) →
        2^k ≤ l.length + bound → ∃ x ∈ words k, P x := fun
      | [], _, h => False.elim (Nat.not_le_of_lt gap
          (Nat.le_trans h (Nat.le_of_eq (Nat.zero_add _))))
      | x::_, keep, _ => ⟨x,keep _ (.head _)⟩
    take good hg.2.1 hg.2.2

end PNP.Pure.Tape.CrossCount

#print axioms PNP.Pure.Tape.CrossCount.split
#print axioms PNP.Pure.Tape.CrossCount.append_distinct
#print axioms PNP.Pure.Tape.CrossCount.heads_same
#print axioms PNP.Pure.Tape.CrossCount.add_bit
#print axioms PNP.Pure.Tape.CrossCount.bits_differ
#print axioms PNP.Pure.Tape.CrossCount.words_distinct
#print axioms PNP.Pure.Tape.CrossCount.remove_one
#print axioms PNP.Pure.Tape.CrossCount.retain_words
#print axioms PNP.Pure.Tape.CrossCount.many
#print axioms PNP.Pure.Tape.CrossCount.exists_word
