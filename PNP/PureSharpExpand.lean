import PNP.PureSharpShared
import PNP.PureSharpAgree

/-!
# Restoring the full address range of the common record

Only two high-bit disjunctions are needed. All words beginning with
the program header share the same full-width circuit.
-/

namespace PNP.Pure.Tape.TraceBound.Sharp.Scan

open Universal Universal.TableauProof

variable {n r k : Nat}

theorem uniform_stop (pos : 0 < n) (b : Bool) :
    machine.halted (machine.after (uniformWord n b) ((n+n)*2+1)).state = true :=
  congrArg machine.halted (complete (uniformWord n b) (Nat.lt_add_right _ pos)).1

theorem joined_clip (pos : 0 < n) (space : Room 5 n r ((n+n)*2+1))
    (tag t i a : Nat) (ha : a ≤ 5) :
    joined n tag (clip r t) (clip r i) a 0 0 = joined n tag t i a 0 0 := by
  unfold joined
  if cell : tag = 3 then
    rw [ite_eq_left cell,ite_eq_left cell,cell]
    have one : ∀ b, uniform n b 3 (clip r t) (clip r i) a 0 0 =
        uniform n b 3 t i a 0 0 :=
      fun b => congrArg (fun v => a == Index.symbolIndex machine v)
        (clip_cell (uniform_stop pos b) space.2.2 space.2.1 t i)
    rw [one,one]
  else
    rw [ite_eq_right cell,ite_eq_right cell]
    have eq := record_clip (x := zeroWord n) legal space.1 (uniform_stop pos false)
      space.2.2 space.2.1 tag t i a 0 0
    rw [clip_low (Nat.le_trans ha space.1),clip_low (Nat.zero_le _)] at eq
    exact eq

theorem full_shared (pos : 0 < n) (space : Room 5 n r ((n+n)*2+1))
    (narrow : r+k = n) :
    ∃ p : Program (Pin n), p.size ≤ 519*(r+1)+(k+k) ∧
      Agree (2^n) 5 (decode p) (joined n) := by
  have larger : top r ≤ top (r+1) := Nat.le_trans
    (Nat.le_of_lt (top_iff.mp (Nat.le_refl _))) (endpoint_le r)
  have labels := Nat.le_trans space.1 larger
  have len := Nat.le_trans (Nat.le_of_succ_le (Nat.le_of_lt space.2.2)) larger
  obtain ⟨p,cost,read⟩ := short_shared labels len pos
  obtain ⟨q,count,eval⟩ := fold_run n k p
  refine ⟨q,Nat.le_trans count (Nat.add_le_add_right cost _),?_⟩
  intro tag t i a ht he hi ha
  obtain ⟨u,v,hu,hv,ut,vi,same⟩ := fold_address narrow tag a 0 0 he hi
  have low := read tag u v a ht hu hv ha
  refine (eval _).trans ((program_respects p same).trans (low.trans ?_))
  rw [← joined_clip pos space tag u v a ha,ut,vi]
  exact joined_clip pos space _ _ _ _ ha

theorem all_inputs (pos : 0 < n) (space : Room 5 n r ((n+n)*2+1)) (narrow : r+k = n) :
    ∃ p : Program (Pin n), p.size ≤ 519*(r+1)+(k+k) ∧
      ∀ x : Word n, Starts (code machine 5) x → Evidence x 5 (decode p) := by
  obtain ⟨p,cost,eq⟩ := full_shared pos space narrow
  have pow := Nat.pow_le_pow_right (Nat.zero_lt_succ 1)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq narrow))
  have cap := Nat.le_trans (Nat.le_of_lt (top_iff.mp (Nat.le_refl _))) pow
  have len := Nat.le_trans space.2.1 cap
  have time := Nat.le_trans (Nat.le_of_lt space.2.2) cap
  exact ⟨p,cost,fun x start => transport len (Nat.le_trans space.1 cap) eq
    (joined_evidence (fits_prefix legal len start) start pos time)⟩

end PNP.Pure.Tape.TraceBound.Sharp.Scan

#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.uniform_stop
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.joined_clip
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.full_shared
#print axioms PNP.Pure.Tape.TraceBound.Sharp.Scan.all_inputs
