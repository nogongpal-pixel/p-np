import PNP.PureHeadsMarkers

/-!
# Initializing and scanning the input track

Initially every key denotes position zero. The right boundary is
represented by the first blank, which is also the origin when n = 0.
A forward scan visits precisely the cells preceding its selected key.
-/

namespace PNP.Pure.Tape.Heads

variable {I Q : Type} {n : Nat} (C : Control I Q)

def loaded (x : Word n) (j : Nat) : Cell C := fresh C (look x j)

def initial (x : Word n) : Nat → Cell C :=
  Tape.put (loaded C x) 0 (origin C (look x 0))

theorem first_layout (x : Word n) : Layout C x (beginAt C) (initial C x) :=
  ⟨fun _ => Nat.zero_le _,
   fun d => match d with
     | 0 => rfl
     | _+1 => rfl,
   fun d => match d with
     | 0 => rfl
     | _+1 => rfl,
   fun i d => match d with
     | 0 => read_uniform C.keyEq true (C.covers i)
     | _+1 => read_uniform C.keyEq false (C.covers i)⟩

theorem load_agrees (x : Word n) :
    Matches ((machine C).after x 0) .boot 0 (loaded C x) :=
  ⟨rfl,rfl,fun d =>
    if h : d < n then
      (show ((machine C).load x).cells d = fresh C (some (x ⟨d,h⟩)) from
        dite_eq_left h).trans
        (congrArg (fresh C) (show look x d = some (x ⟨d,h⟩) from dite_eq_left h)).symm
    else
      (show ((machine C).load x).cells d = fresh C none from dite_eq_right h).trans
        (congrArg (fresh C) (show look x d = none from dite_eq_right h)).symm⟩

theorem prepare (x : Word n) :
    ∃ u, u ≤ 1 ∧ Matches ((machine C).after x u) (.scan C.start) 0 (initial C x) :=
  have boot : Goes (machine C) .boot 0 (loaded C x) (.scan C.start) 0 (initial C x) 1 :=
    Goes.tick (d := .stay) (w := origin C (look x 0)) rfl
  boot.run (u := 0) (load_agrees C x)

theorem nonzero {d : Nat} (pos : 0 < d) : (d == 0) = false :=
  match d with
  | 0 => False.elim (Nat.not_lt_zero _ pos)
  | _+1 => rfl

theorem searching {q : Q} (go : C.exit q = none) (v : Cell C) :
    (machine C).rule (.scan q) v =
      if found C (C.key q) v then action C q v else ⟨.scan q,v,.right⟩ :=
  ite_eq_right (negative (congrArg Option.isSome go))

def chosen (s : Scene I Q) := C.key s.label

def position (s : Scene I Q) := s.pos (chosen C s)

def command (x : Word n) (s : Scene I Q) :=
  C.act s.label (position C s == 0) (look x (position C s))

def destination (x : Word n) (s : Scene I Q) :=
  shift n (position C s) (command C x s).2

def updated (x : Word n) (s : Scene I Q) (a : Nat → Cell C) :=
  relocate C a (chosen C s) (position C s) (destination C x s)

variable {C : Control I Q} {x : Word n} {s : Scene I Q} {a : Nat → Cell C}

theorem Layout.scan (h : Layout C x s a) (go : C.exit s.label = none) :
    Goes (machine C) (.scan s.label) 0 a (.scan s.label) (position C s) a (position C s) :=
  Goes.right (machine C) (.scan s.label) a (Nat.zero_le _) fun j _ lt =>
    have before : found C (C.key s.label) (a j) = false :=
      (h.positions (chosen C s) j).trans (ite_eq_right (Nat.ne_of_lt lt))
    (searching C go (a j)).trans (ite_eq_right (negative before))

theorem Layout.returning (h : Layout C x s a) (q : Q) (k : Nat) :
    Goes (machine C) (.back q) k a (.scan q) 0 a (k+1) :=
  have back := Goes.left (machine C) (.back q) a (Nat.zero_le k) fun d pos _ =>
    ite_eq_right (negative ((h.boundary d).trans (nonzero pos)))
  have there : (machine C).rule (.back q) (a 0) = ⟨.scan q,a 0,.stay⟩ :=
    ite_eq_left (h.boundary 0)
  back.follow (Goes.pass (d := .stay) there)

end PNP.Pure.Tape.Heads

#print axioms PNP.Pure.Tape.Heads.first_layout
#print axioms PNP.Pure.Tape.Heads.load_agrees
#print axioms PNP.Pure.Tape.Heads.prepare
#print axioms PNP.Pure.Tape.Heads.nonzero
#print axioms PNP.Pure.Tape.Heads.searching
#print axioms PNP.Pure.Tape.Heads.Layout.scan
#print axioms PNP.Pure.Tape.Heads.Layout.returning
