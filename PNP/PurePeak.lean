import PNP.PurePeakSound
import PNP.PureUniversal

/-!
# A maximal first block withstands every challenge
-/

namespace PNP.Pure.Tape.Peak

open TraceBound Universal Lift

variable {N n m s t i j k a b : Nat}

variable {L : Nat} {x : Word n} {w : Word L} {f : Bits}


theorem Top.four (top : Top n f s) : s ≤ 4*2^n := by
  obtain ⟨p,sz,ok⟩ := table_bound n f
  exact top.le ⟨p,Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq sz),ok⟩

theorem Top.stands (top : Top n f s) (yes : f (value x) = true)
    (reads : Reads x w) (len : width n (2^n) = L) :
    Stands w (sent L s f) n s := by
  have hn := Nat.le_trans (width_ge _ _) (Nat.le_of_eq len)
  have ht := Nat.le_trans (width_second _ _) (Nat.le_of_eq len)
  have lu : L ≤ second L := Nat.le_add_right _ _
  have uw : second L ≤ third L := Nat.le_add_right _ _
  have lw := Nat.le_trans lu uw
  have su : s ≤ second L :=
    Nat.le_trans (Nat.le_succ_of_le (Nat.le_trans top.four (Nat.mul_le_mul_left 4 ht)))
      (flags_le L)
  let u := sent L s f
  intro g
  obtain ⟨a,le,prior,fit⟩ := top.reply (stream g)
  obtain ⟨y,proof⟩ := Cert.send (Nat.le_trans hn lw) (Nat.le_trans ht lw)
    (Nat.le_trans le (Nat.le_trans su uw)) rfl fit
  obtain ⟨wrote,challenge,response⟩ := sections w u g y
  have fixed := fixed_sent ht top.four wrote
  have sheet := fixed.2.2.1
  have first := fixed.2.2.2
  have next := written_prefix challenge
    (Nat.le_trans ht (Nat.le_trans lu (Nat.le_add_right _ _)))
  refine ⟨y,fixed.offer (echoed w u g y reads len) len yes,?_,a,le,?_,?_⟩
  · rintro ⟨b,small,cert⟩
    exact top.1 ⟨b,small,Cert.get hn ht rfl sheet first cert⟩
  · exact fun e => prior ((earlier next first).mp e)
  · exact proof _ _ _ _ _ _ hn ht sheet next response

theorem Top.bit (top : Top n f s) (x : Word n) :
    maximal n x ↔ f (value x) = true := by
  constructor
  · intro yes
    obtain ⟨g,a,other,bit⟩ := necessary yes
    exact ((top.unique other).2 _ (value_lt x)).trans bit
  · intro yes
    have r := encoded x (Nat.pow_pos (n := n) (Nat.zero_lt_succ 1))
    exact (request_iff rfl r).mpr ⟨_,_,top.stands yes r rfl⟩

def Hardest (F : Family) (n : Nat) :=
  ∀ p : Program (Fin n), Solves p (F n) → ∀ g : Bits, Fits n g p.size

def Loss (F : Family) (n : Nat) :=
  ∃ p : Program (Fin n), Solves p (F n) ∧ ∃ g : Bits, ¬Fits n g p.size

theorem bits_eq {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a
  · exact (Bool.eq_false_iff.mpr fun t => Bool.false_ne_true (h.mpr t)).symm
  · exact (h.mp rfl).symm

theorem hardest (n : Nat) : Hardest maximal n := by
  obtain ⟨s,_,f,top⟩ := optimum n
  intro p ok g
  have cost : Fits n f p.size :=
    ⟨p,Nat.le_refl _,fun x => bits_eq ((ok x).symm.trans (top.bit x))⟩
  exact (top.2 g).1.mono (top.le cost)

theorem has_program (n : Nat) : ∃ p, Solves p (maximal n) := by
  obtain ⟨s,_,f,top⟩ := optimum n
  obtain ⟨p,_,ok⟩ := (top.2 f).1
  exact ⟨p,fun x => (top.bit x).trans (bit_congr (ok x).symm)⟩

theorem Hardest.excludes {F : Family} (h : Hardest F n) : ¬ Loss F n :=
  fun bad => bad.elim fun p ok => ok.2.elim fun g impossible => impossible (h p ok.1 g)

def Everywhere : Prop := ∃ F, InE F ∧ ∀ n, Hardest F n

theorem peak_of_equality (eq : PeqNP) : Everywhere :=
  ⟨maximal,maximal_in_e eq,hardest⟩

theorem separation (loses : ∀ F, InE F → ∃ n, Loss F n) : ¬PeqNP := by
  intro eq
  obtain ⟨n,bad⟩ := loses maximal (maximal_in_e eq)
  exact (hardest n).excludes bad

theorem peak_witness (loses : ∀ F, InE F → ∃ n, Loss F n) : Window.Witness :=
  Universal.witness_iff.mp (separation loses)

end PNP.Pure.Tape.Peak

#print axioms PNP.Pure.Tape.Peak.Top.four
#print axioms PNP.Pure.Tape.Peak.Top.stands
#print axioms PNP.Pure.Tape.Peak.Top.bit
#print axioms PNP.Pure.Tape.Peak.bits_eq
#print axioms PNP.Pure.Tape.Peak.hardest
#print axioms PNP.Pure.Tape.Peak.has_program
#print axioms PNP.Pure.Tape.Peak.Hardest.excludes
#print axioms PNP.Pure.Tape.Peak.peak_of_equality
#print axioms PNP.Pure.Tape.Peak.separation
#print axioms PNP.Pure.Tape.Peak.peak_witness
