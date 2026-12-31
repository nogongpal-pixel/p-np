import PNP.PurePeakExists

/-!
# Reading the same first block through every challenge and reply
-/

namespace PNP.Pure.Tape.Peak

open TraceBound Universal Lift

variable {N n m s t i j k a b : Nat}

variable {L U W : Nat} {x : Word n} {z : Word N}


def second (L : Nat) := L + offer L

def third (L : Nat) := second L + contest (second L)

def whole (L : Nat) := third L + Cert.amount (third L)

def join (w : Word L) (u : Word (offer L)) (g : Word (contest (second L)))
    (y : Word (Cert.amount (third L))) : Word (whole L) :=
  append (append (append w u) g) y

theorem locations (L : Nat) : Layout (whole L) L (second L) (third L) :=
  ⟨rfl,rfl,rfl⟩

theorem first_two (w : Word L) (u : Word (offer L)) (g : Word (contest (second L)))
    (y : Word (Cert.amount (third L))) :
    ∀ i, i < second L → stream (join w u g y) i = stream (append w u) i :=
  fun _ hi => (stream_left _ _ (Nat.lt_add_right _ hi)).trans (stream_left _ _ hi)

theorem sections (w : Word L) (u : Word (offer L)) (g : Word (contest (second L)))
    (y : Word (Cert.amount (third L))) :
    let z := join w u g y
    Gate.Writes z L (offer L) (stream u) ∧
    Gate.Writes z (second L) (contest (second L)) (stream g) ∧
    Gate.Writes z (third L) (Cert.amount (third L)) (stream y) := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun _ hi => stream_right _ _ hi⟩
  · exact (first_two w u g y _ (Nat.add_lt_add_left hi L)).trans (stream_right _ _ hi)
  · exact (stream_left _ _ (Nat.add_lt_add_left hi (second L))).trans (stream_right _ _ hi)

theorem saved (w : Word L) (u : Word (offer L)) (g : Word (contest (second L)))
    (y : Word (Cert.amount (third L))) (le : t ≤ L) :
    Gate.Writes (join w u g y) L t (stream u) :=
  written_prefix (sections w u g y).1
    (Nat.le_trans le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

theorem echoed (w : Word L) (u : Word (offer L)) (g : Word (contest (second L)))
    (y : Word (Cert.amount (third L))) (r : Reads x w) (len : width n (2^n) = L) :
    Reads x (join w u g y) :=
  r.further (Nat.lt_of_lt_of_le (encoded_room _ (Nat.pow_pos (Nat.zero_lt_succ 1))) (Nat.le_of_eq len))
    (fun _ hi => (first_two w u g y _ (Nat.lt_add_right _ hi)).trans (stream_left w u hi))

theorem check_parts (len : width n (2^n) = L) (r : Reads x z)
    (layout : Layout N L U W) :
    check N z ↔ ∃ s, Offer z L n (2^n) s ∧
      ¬ Challenge z L U n (2^n) s ∧ Reply z L U W n (2^n) s := by
  constructor
  · rintro ⟨l,_,u,_,w,_,h,_,k,_,s,_,dims,ok,both⟩
    obtain ⟨e1,e2,e3⟩ := dims.unique layout
    subst l
    subst u
    subst w
    obtain ⟨e4,e5⟩ := dimension r len.symm ok
    subst h
    subst k
    exact ⟨s,ok,both⟩
  · rintro ⟨s,ok,both⟩
    obtain ⟨lu,uw,wn⟩ := lengths layout
    have un := Nat.le_trans uw wn
    have ln := Nat.le_trans lu un
    have l := Nat.le_trans (Nat.le_of_eq len) ln
    have su := Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge ok.2.2.1))
      (Nat.le_trans (flags_le L) (Nat.le_of_eq layout.1))
    exact ⟨L,ln,U,un,W,wn,n,Nat.le_trans (width_ge _ _) l,2^n,
      Nat.le_trans (width_second _ _) l,s,Nat.le_trans su un,layout,ok,both⟩

def Passed (z : Word N) (L U W n s : Nat) :=
  Offer z L n (2^n) s ∧ ¬ Challenge z L U n (2^n) s ∧ Reply z L U W n (2^n) s

def Stands (w : Word L) (u : Word (offer L)) (n s : Nat) :=
  ∀ g : Word (contest (second L)), ∃ y : Word (Cert.amount (third L)),
    Passed (join w u g y) L (second L) (third L) n s

theorem request_iff {w : Word L} (len : width n (2^n) = L) (r : Reads x w) :
    request L w ↔ ∃ u s, Stands w u n s := by
  have parts := fun u g y => check_parts len (echoed w u g y r len) (locations L)
  constructor
  · rintro ⟨u,all⟩
    let e : Word (contest (second L)) := fun _ => false
    obtain ⟨y0,ok⟩ := all e
    obtain ⟨s,first,_⟩ := (parts u e y0).mp ok
    have start := same_first (Nat.lt_of_not_ge first.2.2.1) first.2.2.2.1
      (fun i hi => (first_two w u e y0 i hi).symm)
    refine ⟨u,s,?_⟩
    intro g
    obtain ⟨y,good⟩ := all g
    obtain ⟨t,other,both⟩ := (parts u g y).mp good
    have eq := start.unique (same_first (Nat.lt_of_not_ge other.2.2.1) other.2.2.2.1
      (fun i hi => (first_two w u g y i hi).symm))
    subst t
    exact ⟨y,other,both⟩
  · rintro ⟨u,s,all⟩
    exact ⟨u,fun g => (all g).elim fun y ok => ⟨y,(parts u g y).mpr ⟨s,ok⟩⟩⟩

end PNP.Pure.Tape.Peak

#print axioms PNP.Pure.Tape.Peak.locations
#print axioms PNP.Pure.Tape.Peak.first_two
#print axioms PNP.Pure.Tape.Peak.sections
#print axioms PNP.Pure.Tape.Peak.saved
#print axioms PNP.Pure.Tape.Peak.echoed
#print axioms PNP.Pure.Tape.Peak.check_parts
#print axioms PNP.Pure.Tape.Peak.request_iff
