import PNP.PureAntiDiagonal

/-!
# Recovery of the certificate and the case of a constantly negative flag

For a valid program prefix there is no distinction between having the
specified Boolean certificate and membership in the fixed language.
If every acceptance flag is false, one mode allowing every letter suffices.
-/

namespace PNP.Pure.Tape.TraceBound.Anti

open Universal Universal.TableauProof PNP.Pure.Tape.Index

variable {Q Γ : Type} {n R L : Nat} {x : Word n} {z : Data}
  {M : Machine Q Γ}

theorem extract_brief (sz : TableauProof.Fits M L R n)
    (p : ProgramAt z R (describe M)) (src : SourceAt z x) (ok : Closed z L R n) :
    Brief M x R L := by
  refine ⟨z.cert,?_⟩
  intro w prog inp wr
  have lim := sz.2.2.1
  have flag : ∀ t, t < 6 → ∀ q, q ≤ R → (w.flag t q ↔ z.flag t q) := by
    intro t ht q hq
    have zero := Nat.zero_le R
    exact bit_congr ((prog t q 0 0 0 0 ht hq zero zero zero zero).trans
      (p t q 0 0 0 0 ht hq zero zero zero zero).symm)
  have live : ∀ t, t ≤ L → ∀ q, q ≤ R → ∀ i, i ≤ L →
      (Live w t q i ↔ Live z t q i) := by
    intro t ht q hq i hi
    exact bit_congr (wr 1 t q i 0 0 (by decide) ht (Nat.le_trans hq lim) hi
      (Nat.zero_le _) (Nat.zero_le _))
  have has : ∀ t, t ≤ L → ∀ q, q ≤ R → ∀ h, h ≤ L → ∀ i, i ≤ L → ∀ a, a ≤ R →
      (Has w t q h i a ↔ Has z t q h i a) := by
    intro t ht q hq h hh i hi a ha
    exact bit_congr (wr 3 t q h i a (by decide) ht (Nat.le_trans hq lim) hh hi
      (Nat.le_trans ha lim))
  have zero := Nat.zero_le L
  constructor
  · intro q hq first
    obtain ⟨row,full⟩ := ok.1 q hq ((flag 0 (by decide) q hq).mp first)
    refine ⟨(live 0 zero q hq 0 zero).mpr row,?_⟩
    intro a ha
    obtain ⟨part,tail⟩ := full a ha
    constructor
    · intro i hi letter
      have bound := Nat.le_trans (Nat.le_of_lt hi) (Nat.le_trans (Nat.le_add_right _ _) sz.1)
      apply (has 0 zero q hq 0 zero i bound a ha).mpr
      apply part i hi
      rw [(src i hi).trans (inp i hi).symm]
      exact letter.elim
        (fun b => .inl ⟨b.1,(flag 2 (by decide) a ha).mp b.2⟩)
        (fun b => .inr ⟨b.1,(flag 3 (by decide) a ha).mp b.2⟩)
    · exact fun blank i hi atEnd => (has 0 zero q hq 0 zero i hi a ha).mpr
        (tail ((flag 1 (by decide) a ha).mp blank) i hi atEnd)
  intro t ht q hq h hh here a ha read u hu b hb d hd inst
  have same := (prog 5 q a u b d (by decide) hq ha hu hb hd).trans
    (p 5 q a u b d (by decide) hq ha hu hb hd).symm
  obtain ⟨quiet,next⟩ := ok.2 t ht q hq h hh ((live t ht q hq h hh).mp here)
    a ha ((has t ht q hq h hh h hh a ha).mp read) u hu b hb d hd (same.symm.trans inst)
  refine ⟨fun eq letter stay yes =>
    quiet eq letter stay ((flag 4 (by decide) q hq).mp yes),?_⟩
  intro j hj move
  obtain ⟨k,hk,dest,put,keep⟩ := next j hj move
  exact ⟨k,hk,(live k hk u hu j hj).mpr dest,(has k hk u hu j hj h hh b hb).mpr put,
    fun i hi ne c hc before => (has k hk u hu j hj i hi c hc).mpr
      (keep i hi ne c hc ((has t ht q hq h hh i hi c hc).mp before))⟩

theorem fixed_iff_brief (legal : Legal M R) (read : Starts (code M R) x) :
    fixed n x ↔ Brief M x R (n+n) := by
  have sz := fixed_size legal read
  refine ⟨?_,supplied (p := cap) M sz read⟩
  rintro ⟨y,check⟩
  exact extract_brief sz (DiagonalTime.program M read y) (DiagonalTime.original _ _ x y)
    ((check_iff (DiagonalTime.frame M sz read y)).mp check)

theorem negative_table (l : List Q) (q : Nat) :
    Index.field (table (fun _ => 0) l) q = 0 := by
  induction q generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons _ _ => exact field_head _ _
  | succ j ih =>
    cases l with
    | nil => exact ih []
    | cons _ l => exact (field_next _ _ _).trans (ih l)

theorem passive_brief (sz : TableauProof.Fits M L R n) (neg : ∀ s, M.accept s = false)
    (x : Word n) : Brief M x R L := by
  have table_zero : ∀ l : List Q, table (fun s => bit (M.accept s)) l = table (fun _ => 0) l := by
    intro l
    induction l with
    | nil => rfl
    | cons s l ih =>
      change Index.pack (bit (M.accept s)) _ = Index.pack 0 _
      rw [neg s,ih]
      rfl
  refine ⟨fun _ k _ _ _ _ => k == 0,?_⟩
  intro z p _src wr
  have zero := Nat.zero_le L
  have lim := sz.2.2.1
  have live : ∀ q, q ≤ R → ∀ h, h ≤ L → Live z 0 q h :=
    fun q hq h hh => wr 1 0 q h 0 0 (by decide) zero (Nat.le_trans hq lim) hh zero zero
  have has : ∀ q, q ≤ R → ∀ h, h ≤ L → ∀ i, i ≤ L → ∀ a, a ≤ R → Has z 0 q h i a :=
    fun q hq h hh i hi a ha => wr 3 0 q h i a (by decide) zero (Nat.le_trans hq lim) hh hi
      (Nat.le_trans ha lim)
  constructor
  · intro q hq _
    refine ⟨live q hq 0 zero,?_⟩
    intro a ha
    exact ⟨fun i hi _ => has q hq 0 zero i
      (Nat.le_trans (Nat.le_of_lt hi) (Nat.le_trans (Nat.le_add_right _ _) sz.1)) a ha,
      fun _ i hi _ => has q hq 0 zero i hi a ha⟩
  intro t ht q hq h hh here a ha read u hu b hb d hd inst
  constructor
  · intro _ _ _ yes
    have eq := (p 4 q 0 0 0 0 (by decide) hq (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _)).symm.trans yes
    change readBit (Index.field (table (fun s => bit (M.accept s)) M.states) q) = true at eq
    rw [table_zero,negative_table] at eq
    exact Bool.false_ne_true eq
  exact fun j hj _ => ⟨0,zero,live u hu j hj,has u hu j hj h hh b hb,
    fun i hi _ c hc _ => has u hu j hj i hi c hc⟩

end PNP.Pure.Tape.TraceBound.Anti

#print axioms PNP.Pure.Tape.TraceBound.Anti.extract_brief
#print axioms PNP.Pure.Tape.TraceBound.Anti.fixed_iff_brief
#print axioms PNP.Pure.Tape.TraceBound.Anti.negative_table
#print axioms PNP.Pure.Tape.TraceBound.Anti.passive_brief
