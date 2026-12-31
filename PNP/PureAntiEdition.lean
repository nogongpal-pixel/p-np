import PNP.PureAntiRegion

/-!
# Local semantic covers force incompatibility with a correct answer
-/

namespace PNP.Pure.Tape.TraceBound.Anti

open Universal Universal.TableauProof PNP.Pure.Tape.Index

variable {Q Γ A : Type} {L n R t : Nat} {x : Word n} {z : Data}
  {M : Machine Q Γ} (D : Region M x L A)

theorem seed_region (sz : TableauProof.Fits M L R n) (p : ProgramAt z R (describe M))
    (src : SourceAt z x) (wr : Shows D z) : Seed z L R n := by
  intro q hq entry
  have first := (start M p hq).mp entry
  subst q
  have lim := Nat.le_trans hq sz.2.2.1
  have zero := Nat.zero_le L
  refine ⟨(row_read D wr zero lim zero).mpr ⟨D.root,M.start,D.zero,rfl,D.base⟩,?_⟩
  intro a ha
  have bound := Nat.le_trans ha sz.2.2.1
  have mark : ∀ i, i ≤ L → a = symbolIndex M ((M.load x).cells i) →
      Has z 0 (stateIndex M M.start) 0 i a := by
    intro i hi eq
    have added := (cell_read D wr (v := D.root) lim zero hi bound).mpr
      ⟨_,eq.symm,D.given i hi⟩
    rw [D.zero] at added
    exact added
  exact ⟨fun i hi hit => mark i (Nat.le_trans (Nat.le_of_lt hi)
      (Nat.le_trans (Nat.le_add_right _ _) sz.1)) ((DiagonalTime.loaded M p src hi ha).mp hit),
    fun blank i hi tail => mark i hi ((DiagonalTime.background M p x tail ha).mp blank)⟩

theorem fixed_move {m : Move} (eq : direction m = 1) : m = .stay := by
  cases m with
  | left => nomatch eq
  | stay => rfl
  | right => nomatch Nat.succ.inj eq

theorem quiet_flag (p : ProgramAt z R (describe M)) {s : Q} {a : Γ}
    (hq : stateIndex M s ≤ R) (ok : Quiet M s a) :
    let d := M.rule s a
    Safe z (stateIndex M s) (symbolIndex M a)
      (stateIndex M d.next) (symbolIndex M d.write) (direction d.move) := by
  intro d same read move accept
  have first := state_same same
  have second := letter_same read
  have dir := fixed_move move
  apply ok ((answer M p hq).mp accept)
  change d = _
  rw [first,second,←dir]

theorem closed_region (sz : TableauProof.Fits M L R n) (p : ProgramAt z R (describe M))
    (src : SourceAt z x) (wr : Shows D z) : Closed z L R n := by
  refine ⟨seed_region D sz p src wr,?_⟩
  intro t ht q hq h hh here a ha obs u hu b hb w hw inst
  have lim := sz.2.2.1
  obtain ⟨v,s,mode,state,onRow⟩ := (row_read D wr ht (Nat.le_trans hq lim) hh).mp here
  subst t q
  have cur := Nat.le_trans hq lim
  obtain ⟨r,symbol,allowed⟩ := (cell_read D wr cur hh hh (Nat.le_trans ha lim)).mp obs
  subst a
  obtain ⟨next,letter,dir⟩ := (rule M p hq ha hu hb hw).mp inst
  subst u b w
  refine ⟨quiet_flag p hq (D.good v s h r hh onRow allowed),?_⟩
  intro j hj move
  obtain ⟨e,dest,put,others⟩ := D.step v s h r hh onRow allowed j hj move
  have bound := Nat.le_trans hu lim
  refine ⟨D.rank e,D.fits e,(row_read D wr (D.fits e) bound hj).mpr
    ⟨e,_,rfl,rfl,dest⟩,(cell_read D wr bound hj hh (Nat.le_trans hb lim)).mpr
    ⟨_,rfl,put⟩,?_⟩
  intro i hi diff c hc before
  have hc' := Nat.le_trans hc lim
  obtain ⟨f,index,pres⟩ := (cell_read D wr cur hh hi hc').mp before
  exact (cell_read D wr bound hj hi hc').mpr ⟨_,index,others i hi diff f pres⟩

theorem region_brief (sz : TableauProof.Fits M L R n) (exist : Nonempty (Region M x L A)) :
    ¬¬Brief M x R L := by
  intro no
  obtain ⟨D⟩ := exist
  apply weak_table (marks D) L
  rintro ⟨T,reflect⟩
  exact no ⟨T,fun _ p src wr => closed_region D sz p src (shows D reflect wr)⟩

theorem excludes_region (sz : TableauProof.Fits M L R n) (bad : ¬Brief M x R L) :
    ¬Nonempty (Region M x L A) :=
  fun cover => region_brief sz cover bad

theorem no_region (legal : Legal M R) (read : Starts (code M R) x)
    (ok : DiagonalTime.CorrectAt M fixed x t) :
    ¬Nonempty (Region M x (n+n) A) :=
  excludes_region (fixed_size legal read) (fixed_lower M legal read ok).2

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.seed_region
#print axioms PNP.Pure.Tape.TraceBound.Anti.fixed_move
#print axioms PNP.Pure.Tape.TraceBound.Anti.quiet_flag
#print axioms PNP.Pure.Tape.TraceBound.Anti.closed_region
#print axioms PNP.Pure.Tape.TraceBound.Anti.region_brief
#print axioms PNP.Pure.Tape.TraceBound.Anti.excludes_region
#print axioms PNP.Pure.Tape.TraceBound.Anti.no_region
