import PNP.PurePeakForm

/-!
# All finite size comparisons are decidable

Only a fixed finite size s is considered here. A closed test checks
a circuit record at that size. Its projection is in NP, giving a
positive or negative answer for any one prefix. No uniform fast
method to decide the projection is assumed.
-/

namespace PNP.Pure.Tape.Peak

open TraceBound Universal Lift

variable {N n m s t i j k a b : Nat}

open Cursor

variable {L : Nat} {f : Bits}


def probe (L n t s : Nat) : Family := fun N z =>
  ∃ a, a ≤ N ∧ ∃ b, b ≤ N ∧ ∃ c, c ≤ N ∧ ∃ d, d ≤ N ∧
    a = L ∧ b = n ∧ c = t ∧ d = s ∧ Cert.Valid z a L (L+Binary.span L) 0 b c d

theorem probe_p (L n t s : Nat) : InP (probe L n t s) := by
  apply Holds.closed
  unfold probe
  apply some_pos
  apply some_pos
  apply some_pos
  apply some_pos
  have a := (current emptyCtx).prev.prev.prev
  have b := (current emptyCtx.more).prev.prev
  have c := (current emptyCtx.more.more).prev
  have d := current emptyCtx.more.more.more
  have valid := Cert.valid_form a (Cursor.number _ L) (Cursor.number _ (L+Binary.span L))
    (Cursor.number _ 0) b c d
  exact (a.value L).and ((b.value n).and ((c.value t).and ((d.value s).and valid)))

def view (f : Bits) (L : Nat) := append (takeWord f L) (Binary.sheet L)

theorem view_iff (hn : n ≤ L) (ht : 2^n ≤ L) (hs : s ≤ L)
    (u : Word (Cert.amount L)) :
    probe L n (2^n) s _ (append (view f L) u) ↔
    Cert.Valid (append (view f L) u) L L (L+Binary.span L) 0 n (2^n) s := by
  have room : L ≤ L + Binary.span L + Cert.amount L :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  constructor
  · rintro ⟨a,_,b,_,c,_,d,_,e1,e2,e3,e4,ok⟩
    subst a
    subst b
    subst c
    subst d
    exact ok
  · exact fun ok => ⟨L,room,n,Nat.le_trans hn room,2^n,Nat.le_trans ht room,s,
      Nat.le_trans hs room,rfl,rfl,rfl,rfl,ok⟩

theorem view_reads (f : Bits) (ht : t ≤ L) (u : Word (Cert.amount L)) :
    Binary.Good (append (view f L) u) L L ∧
    Gate.Writes (append (view f L) u) 0 t f := by
  constructor
  · apply Binary.good_of_sheet
    intro i hi
    exact (stream_left (view f L) u (Nat.add_lt_add_left hi L)).trans
      (stream_right (takeWord f L) (Binary.sheet L) hi)
  · intro i hi
    have lt := Nat.lt_of_lt_of_le hi ht
    rw [Nat.zero_add]
    exact (stream_left (view f L) u (Nat.lt_add_right _ lt)).trans
      ((stream_left (takeWord f L) (Binary.sheet L) lt).trans (in_word _ lt))

theorem fits_probe (f : Bits) (hn : n ≤ L) (ht : 2^n ≤ L) (hs : s ≤ L) :
    Fits n f s ↔ exBlock (fun _ => Cert.amount L) (probe L n (2^n) s) _ (view f L) := by
  constructor
  · intro small
    obtain ⟨u,cert⟩ := Cert.send hn ht hs rfl small
    obtain ⟨sheet,table⟩ := view_reads f ht u
    exact ⟨u,(view_iff hn ht hs u).mpr
      (cert _ _ _ _ _ _ hn ht sheet table (fun _ h => stream_right _ _ h))⟩
  · rintro ⟨u,ok⟩
    obtain ⟨sheet,table⟩ := view_reads f ht u
    exact Cert.get hn ht rfl sheet table ((view_iff hn ht hs u).mp ok)

theorem fits_cases (n : Nat) (f : Bits) (s : Nat) : Fits n f s ∨ ¬Fits n f s := by
  let L := n+2^n+s
  have hn : n ≤ L := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have ht : 2^n ≤ L := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have test := fits_probe f hn ht (Nat.le_add_left _ _)
  have np := exBlock_np (Poly.constant (Cert.amount L)) (probe_p L n (2^n) s)
  exact (alternatives np (view f L)).elim (fun yes => .inl (test.mpr yes))
    fun no => .inr fun small => no (test.mp small)

theorem optimum (n : Nat) : ∃ s, s ≤ 4*2^n ∧ ∃ f, Top n f s :=
  top_exists n (fun s _ f => fits_cases n f s)

end PNP.Pure.Tape.Peak

#print axioms PNP.Pure.Tape.Peak.probe_p
#print axioms PNP.Pure.Tape.Peak.view_iff
#print axioms PNP.Pure.Tape.Peak.view_reads
#print axioms PNP.Pure.Tape.Peak.fits_probe
#print axioms PNP.Pure.Tape.Peak.fits_cases
#print axioms PNP.Pure.Tape.Peak.optimum
