import PNP.PureTestOuter

/-!
# Polynomial-size circuit descriptions and a local counterexample

The computation time and cell horizon are exponential. No entire
row of that computation is included in either polynomial block.
The local test refers to a constant number of requested addresses.
-/

namespace PNP.Pure.Tape.TraceBound.Test

open Universal Lift

variable {N A U n s R : Nat} {z : Word N} {w : Word A} {x : Word n}

variable {p : Program (Pin n)} {f : Word (outer A)}

theorem demands (form : Shape w A n s R) (echo : Echo w x)
    (behaves : Gate.Presents n s (stream f) p) (ev : Evidence x R (decode p)) :
    ∀ y, Demand (bundle w f y) A (total A) n s R := by
  intro y ready
  have copied := form.kept echo (initial w f y)
  have written := transcript w f y (room_outer form.sizes.1 form.sizes.2.1)
  apply Trial.checks_of_evidence copied form.2.2.2.2.1 form.2.2.2.1 ready.1 ev
  intro r hr
  exact behaves.sound written (ready.2 r hr) _ (fun _ => rfl)

theorem evidence (form : Shape w A n s R) (echo : Echo w x)
    (behaves : Gate.Presents n s (stream f) p)
    (all : ∀ y, Demand (bundle w f y) A (total A) n s R) :
    Evidence x R (decode p) := by
  have high : A ≤ total A := Nat.le_add_right _ _
  have fit := form.sizes
  have room := room_inner (Nat.le_trans fit.1 high) (Nat.le_trans fit.2.1 high)
  apply Trial.evidence_of_checks (s := total A) (base := total A + Binary.span n)
    (span := Gate.rowSpan n s) (off := Gate.outOff n s) form.2.2.2.2.1 form.2.2.2.1
  intro req
  obtain ⟨y,sheet,rows⟩ := Trial.replies (append w f) behaves room req
  have written := transcript w f y (room_outer fit.1 fit.2.1)
  refine ⟨_,bundle w f y,form.kept echo (initial w f y),sheet,?_,?_⟩
  · intro r hr
    obtain ⟨v,store,pins,eval⟩ := rows r hr
    exact ⟨fun j => (store.pins j).trans (pins j),
      store.output.trans (behaves.2 (req r) v pins eval)⟩
  · intro no
    apply no
    refine all y ⟨sheet,fun r hr => ?_⟩
    obtain ⟨_,store,_,eval⟩ := rows r hr
    exact (written.eval store).mpr eval

theorem store_outer (p : Program (Pin n)) (small : p.size ≤ s)
    (fit : Gate.tableSize n s ≤ outer A) :
    ∃ f : Word (outer A), Gate.Design n s (stream f) ∧ Gate.Presents n s (stream f) p := by
  obtain ⟨table,design,presents⟩ := Gate.design_of_program p small
  let f := takeWord table (outer A)
  have same : Gate.Agree (Gate.tableSize n s) table (stream f) :=
    fun _ hi => (in_word f (Nat.lt_of_lt_of_le hi fit)).symm
  have back : Gate.Agree (Gate.tableSize n s) (stream f) table :=
    fun i hi => (same i hi).symm
  have valid := same.design design
  refine ⟨f,valid,valid.complete,?_⟩
  intro u v pins row
  exact presents.2 u v pins (back.row (fun _ _ => rfl) row)

theorem question_iff (w : Word A) :
    Question A w ↔ ∃ f : Word (outer A), ¬ bad _ (append w f) := by
  constructor
  · rintro ⟨n,s,pos,len,gap,x,copy,R,low,head,header,p,small,ev⟩
    have form : Shape w A n s R :=
      ⟨pos,len,gap,low,head,(leader_iff head copy).mpr header⟩
    obtain ⟨f,design,behaves⟩ :=
      store_outer p small (room_outer form.sizes.1 form.sizes.2.1)
    exact ⟨f,(all_iff w f).mpr ⟨n,s,R,form,design,demands form copy behaves ev⟩⟩
  · rintro ⟨f,good⟩
    obtain ⟨n,s,R,form,design,all⟩ := (all_iff w f).mp good
    obtain ⟨p,small,behaves⟩ := Gate.program_of_design design
    have head := form.2.2.2.2.1
    have copy := copied w n
    exact ⟨n,s,form.1,form.2.1,form.2.2.1,source w n,copy,R,form.2.2.2.1,head,
      (leader_iff head copy).mp form.2.2.2.2.2,p,small,evidence form copy behaves all⟩

theorem second : SecondLevel Question :=
  ⟨bad,outer,bad_np,outer_poly,fun _ => question_iff⟩

theorem quick (eq : PeqNP) : InP Question := collapse eq second

end PNP.Pure.Tape.TraceBound.Test

#print axioms PNP.Pure.Tape.TraceBound.Test.demands
#print axioms PNP.Pure.Tape.TraceBound.Test.evidence
#print axioms PNP.Pure.Tape.TraceBound.Test.store_outer
#print axioms PNP.Pure.Tape.TraceBound.Test.question_iff
#print axioms PNP.Pure.Tape.TraceBound.Test.second
#print axioms PNP.Pure.Tape.TraceBound.Test.quick
