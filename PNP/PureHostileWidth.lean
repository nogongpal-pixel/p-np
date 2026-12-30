import PNP.PureHostileSupport

/-!
# Certificate width can be bounded by gate count plus one

For each input, a long certificate and a short one can realize precisely
the same set of output bits. Each used certificate pin is sent to its
first occurrence in a support list. The reverse assignment uses the same
map, preventing different occurrences of a pin from disagreeing.
-/

namespace PNP.Pure.Hostile

open Tape

variable {n q s d : Nat}

def location (i : Fin d) : List (Fin d) → Nat :=
  List.foldr (fun j tail => if i = j then 0 else tail + 1) 0

def readAt (a : Word d) : List (Fin d) → Nat → Bool :=
  List.foldr (fun i tail => fun
    | 0 => a i
    | j+1 => tail j) (fun _ => false)

theorem located (i : Fin d) : ∀ l : List (Fin d), i ∈ l →
    location i l < l.length ∧ ∀ a : Word d, readAt a l (location i l) = a i
  | [], mem => nomatch mem
  | j::l, mem =>
    match decEq i j with
    | isTrue eq =>
      have atHead : location i (j::l) = 0 := ite_eq_left eq
      ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq atHead) (Nat.zero_lt_succ _), fun a =>
        (congrArg (readAt a (j::l)) atHead).trans (congrArg a eq.symm)⟩
    | isFalse ne =>
      have tail : i ∈ l := match mem with
        | .head _ => False.elim (ne rfl)
        | .tail _ prev => prev
      have found := located i l tail
      have next : location i (j::l) = location i l + 1 := ite_eq_right ne
      ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq next) (Nat.succ_lt_succ found.1), fun a =>
        (congrArg (readAt a (j::l)) next).trans (found.2 a)⟩

def slot (s : Nat) (l : List (Fin d)) (i : Fin d) : Fin (s+1) :=
  if h : location i l < s+1 then ⟨location i l,h⟩ else ⟨0,Nat.zero_lt_succ _⟩

theorem allocation {i : Fin d} {l : List (Fin d)} (room : l.length ≤ s+1)
    (mem : i ∈ l) (a : Word d) : readAt a l (slot s l i).val = a i :=
  have info := located i l mem
  have fit := Nat.lt_of_lt_of_le info.1 room
  have eq : slot s l i = ⟨location i l,fit⟩ := dite_eq_left fit
  (congrArg (fun j => readAt a l j.val) eq).trans (info.2 a)

def route (s : Nat) (l : List (Fin (n+q))) (i : Fin (n+q)) : Fin (n+(s+1)) :=
  if h : i.val < n then ⟨i.val,Nat.lt_add_right _ h⟩
  else ⟨n+(slot s l i).val, Nat.add_lt_add_left (slot s l i).isLt _⟩

def pack (s : Nat) (l : List (Fin (n+q))) (x : Word n) (y : Word q) : Word (s+1) :=
  fun j => readAt (append x y) l j.val

def unpack (l : List (Fin (n+q))) (z : Word (s+1)) : Word q :=
  fun j => z (slot s l ⟨n+j.val, Nat.add_lt_add_left j.isLt n⟩)

theorem route_left {i : Fin (n+q)} (h : i.val < n) (l : List (Fin (n+q)))
    (x : Word n) (z : Word (s+1)) (y : Word q) :
    append x z (route s l i) = append x y i :=
  have eq : route s l i = ⟨i.val,Nat.lt_add_right _ h⟩ := dite_eq_left h
  (congrArg (append x z) eq).trans
    ((append_left x z ⟨i.val,h⟩).trans (append_left x y ⟨i.val,h⟩).symm)

theorem route_right {i : Fin (n+q)} (h : n ≤ i.val) (l : List (Fin (n+q)))
    (x : Word n) (z : Word (s+1)) :
    append x z (route s l i) = z (slot s l i) :=
  have eq : route s l i = ⟨n+(slot s l i).val,Nat.add_lt_add_left (slot s l i).isLt _⟩ :=
    dite_eq_right (Nat.not_lt_of_ge h)
  (congrArg (append x z) eq).trans (append_right x z _ _)

theorem pack_correct {l : List (Fin (n+q))} (room : l.length ≤ s+1)
    (x : Word n) (y : Word q) (i : Fin (n+q)) (mem : i ∈ l) :
    append x (pack s l x y) (route s l i) = append x y i :=
  (Nat.lt_or_ge i.val n).elim
    (fun lt => route_left lt l x _ y)
    (fun ge => (route_right ge l x _).trans (allocation room mem _))

theorem unpack_correct (l : List (Fin (n+q))) (x : Word n) (z : Word (s+1))
    (i : Fin (n+q)) : append x z (route s l i) = append x (unpack l z) i :=
  (Nat.lt_or_ge i.val n).elim
    (fun lt => route_left lt l x _ _)
    (fun ge => (difference ge).elim fun j eq =>
      have lt : j < q := Nat.lt_of_add_lt_add_left
        (Nat.lt_of_le_of_lt (Nat.le_of_eq eq.symm) i.isLt)
      have idx : i = ⟨n+j,Nat.add_lt_add_left lt n⟩ := Fin.ext eq
      (route_right ge l x z).trans <|
        (congrArg (fun k => z (slot s l k)) idx).trans <|
          (append_right x (unpack l z) j lt).symm.trans
            (congrArg (append x (unpack l z)) idx.symm))

theorem width_reduction (n q : Nat) (p : Program (Fin (n+q))) :
    ∃ r : Program (Fin (n+(p.size+1))), r.size = p.size ∧
      ∀ (x : Word n) (b : Bool), (∃ y : Word q, output p (append x y) = b) ↔
        ∃ z : Word (p.size+1), output r (append x z) = b :=
  (pin_bound p).elim fun l hl =>
    let f := route p.size l
    ⟨reindex p f, reindex_size p f, fun x _ =>
      ⟨fun yes => yes.elim fun y hy =>
        let z := pack p.size l x y
        let a := fun i => append x z (f i)
        have pull : output (reindex p f) (append x z) = output p a :=
          reindex_eval _ _ _ _ (fun _ => rfl)
        ⟨z, pull.trans ((hl.2 _ _ (pack_correct hl.1 x y)).trans hy)⟩,
       fun yes => yes.elim fun z hz =>
        ⟨unpack l z, (reindex_eval p f _ _ (unpack_correct l x z)).symm.trans hz⟩⟩⟩

theorem squeeze {f : Word n → Prop} (p : Program (Fin (n+q))) (spec : Checks p f) :
    ∃ r : Program (Fin (n+(p.size+1))), r.size = p.size ∧ Checks (q := p.size+1) r f :=
  (width_reduction n q p).elim fun r hr =>
    ⟨r, hr.1, fun x => (spec x).trans (hr.2 x true)⟩

end PNP.Pure.Hostile

#print axioms PNP.Pure.Hostile.located
#print axioms PNP.Pure.Hostile.allocation
#print axioms PNP.Pure.Hostile.route_left
#print axioms PNP.Pure.Hostile.route_right
#print axioms PNP.Pure.Hostile.pack_correct
#print axioms PNP.Pure.Hostile.unpack_correct
#print axioms PNP.Pure.Hostile.width_reduction
#print axioms PNP.Pure.Hostile.squeeze
