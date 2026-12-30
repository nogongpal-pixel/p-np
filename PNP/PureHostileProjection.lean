import PNP.PureHostileGuard

/-!
# Repacking the single-inversion test as input followed by certificate

The first certificate block is the original witness. Its second block
contains auxiliary pins for the input together with the witness. A
separate width reduction keeps both blocks small when only the gate
count is initially bounded.
-/

namespace PNP.Pure.Hostile

open Tape

variable {n q : Nat} {f : Word n → Prop}

def pairWidth (n q : Nat) := q+(n+q)

def wire (n q : Nat) : Fin (n+q) × Bool → Fin (n+pairWidth n q)
  | (i,true) => widen (Nat.le_add_right q (n+q)) i
  | (i,false) =>
    ⟨n+(q+i.val), Nat.add_lt_add_left (Nat.add_lt_add_left i.isLt q) n⟩

def front (n q : Nat) (u : Word (pairWidth n q)) : Word q :=
  shorten (Nat.le_add_right q (n+q)) u

def rear (n q : Nat) (u : Word (pairWidth n q)) : Word (n+q) :=
  fun i => u ⟨q+i.val,Nat.add_lt_add_left i.isLt q⟩

theorem wire_read (x : Word n) (u : Word (pairWidth n q)) (i : Fin (n+q) × Bool) :
    append x u (wire n q i) = marks (append x (front n q u)) (rear n q u) i :=
  match i with
  | (j,true) => agrees (Nat.le_add_right q (n+q)) x u j
  | (j,false) => append_right x u _ (Nat.add_lt_add_left j.isLt _)

theorem wire_write (x : Word n) (y : Word q) (z : Word (n+q)) (i : Fin (n+q) × Bool) :
    append x (append y z) (wire n q i) = marks (append x y) z i :=
  have left : Same (front n q (append y z)) y := fun j => append_left y z j
  have right : Same (rear n q (append y z)) z := fun j => append_right y z j.val j.isLt
  (wire_read x (append y z) i).trans <|
    match i with
    | (j,true) => same_append (x := x) (x' := x) (fun _ => rfl) left j
    | (j,false) => right j

theorem repack (r : Program (Fin (n+q) × Bool)) (x : Word n) :
    (∃ y : Word q, ∃ z : Word (n+q), output r (marks (append x y) z) = true) ↔
      ∃ u : Word (pairWidth n q), output (reindex r (wire n q)) (append x u) = true :=
  ⟨fun yes => yes.elim fun y hy => hy.elim fun z hz =>
    ⟨append y z, (reindex_eval r (wire n q) _ _ (wire_write x y z)).trans hz⟩,
   fun yes => yes.elim fun u hu =>
    ⟨front n q u, rear n q u, (reindex_eval r (wire n q) _ _ (wire_read x u)).symm.trans hu⟩⟩

theorem one_inversion (p : Program (Fin (n+q))) (spec : Checks p f) :
    ∃ r : Program (Fin (n+pairWidth n q)),
      r.size ≤ paid (n+q) p.size ∧ r.negs = 1 ∧ Checks (q := pairWidth n q) r f :=
  (guarded p).elim fun t ht =>
    ⟨reindex t (wire n q), Nat.le_trans (Nat.le_of_eq (reindex_size _ _)) ht.1,
      (reindex_negs _ _).trans ht.2.1, fun x =>
        (spec x).trans <| Iff.trans
          ⟨fun yes => yes.elim fun y hy => ⟨y, (ht.2.2 _).mp hy⟩,
           fun yes => yes.elim fun y hy => ⟨y, (ht.2.2 _).mpr hy⟩⟩
          (repack t x)⟩

def shortWidth (n s : Nat) := pairWidth n (s+1)

def gateCap (n s : Nat) := paid (n+(s+1)) s

theorem single_checker (p : Program (Fin (n+q))) (spec : Checks p f) :
    ∃ r : Program (Fin (n+shortWidth n p.size)),
      r.size ≤ gateCap n p.size ∧ r.negs = 1 ∧ Checks (q := shortWidth n p.size) r f :=
  (squeeze p spec).elim fun t ht =>
    (one_inversion t ht.2).elim fun r hr =>
      ⟨r, Nat.le_trans hr.1 (Nat.le_of_eq (congrArg (paid (n+(p.size+1))) ht.1)), hr.2⟩

end PNP.Pure.Hostile

#print axioms PNP.Pure.Hostile.wire_read
#print axioms PNP.Pure.Hostile.wire_write
#print axioms PNP.Pure.Hostile.repack
#print axioms PNP.Pure.Hostile.one_inversion
#print axioms PNP.Pure.Hostile.single_checker
