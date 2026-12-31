import PNP.PureCounterDebit

/-!
# Paying by a register, a sum or a product

The scratch threshold is universally quantified. A nested command
therefore preserves an outer loop counter even if the input registers
of the two loops coincide. The body needs to work on nonempty inputs
only, since a positive loop count itself proves that the word is nonempty.
-/

namespace PNP.Pure.Tape.Cursor.Counter

variable {n k l i j t : Nat} {g h : Store → Nat} {s e : Store} {c : Cmd}

def Progress (n k l : Nat) (e s : Store) (d j : Nat) (w : Store) :=
  Match n k e w ∧ Guard k l s w ∧ Paid k (d*j) s w

theorem repeating_step (x : Word n) (e s : Store) (lo : k+2 ≤ l)
    (run : 0 < n → Debit k (l+1) g c t n) :
    Step x l c t (Progress n k l e s (g e)) := by
  intro j w inv active
  obtain ⟨m,gd,p⟩ := inv
  have pos := Nat.lt_of_lt_of_le active (m.bound l)
  have kl : k < l := Nat.le_trans (Nat.le_succ _) lo
  have bd : Within n w := m.bound
  have m' : Match n k e (down w l) := restore m (bd.down_at l)
    (fun _ lt => down_ne w (Nat.ne_of_lt (Nat.lt_trans lt kl)))
  obtain ⟨u,take,mu,gu,pu⟩ := run pos x e (down w l) m'
  have gd' : Guard k l s (down w l) :=
    fun i ai bi => (down_ne w (Nat.ne_of_lt bi)).trans (gd i ai bi)
  have frame : Guard k l (down w l) u := fun i ai bi => gu i ai (Nat.lt_succ_of_lt bi)
  have unchanged : Paid k 0 w (down w l) :=
    Paid.none (down_ne w (Nat.ne_of_lt kl)) (down_ne w (Nat.ne_of_lt lo))
  exact ⟨u,true,take,⟨mu,gd'.trans frame,(p.trans unchanged).trans pu⟩,
    (gu l lo (Nat.lt_succ_self _)).trans (down_self w l)⟩

theorem debit_repeat (key : i < k) (lo : k+2 ≤ l)
    (run : 0 < n → Debit k (l+1) g c t n) :
    Debit k l (fun e => g e * e i) (chain (copy i l) (loop l c)) (copyTime n + cost t n + 1) n := by
  intro x e s m
  have kl : k < l := Nat.le_trans (Nat.le_succ _) lo
  obtain ⟨v,take,bd,vl,_,frame⟩ := run_copy x m.bound (Nat.lt_trans key kl)
  have mv := restore m bd (fun a lt => frame a (Nat.lt_trans lt kl))
  have init : Progress n k l e s (g e) 0 v :=
    ⟨mv,fun j _ hj => frame j hj,Paid.none (frame k kl) (frame (k+1) lo)⟩
  obtain ⟨u,tu,fin,_⟩ := iterate (repeating_step x e s lo run) init (bd l)
  obtain ⟨mu,gd,p⟩ := fin
  exact ⟨u,then_do take tu,mu,gd,p.amount (congrArg (fun j => g e * j) (vl.trans (m.same i key)))⟩

theorem pays_repeat (key : i < k)
    (body : ∀ l, k+2 ≤ l → ∃ c t, Poly t ∧ ∀ n, 0 < n → Debit k l g c (t n) n) :
    Pays k (fun e => g e * e i) := by
  intro l lo
  obtain ⟨c,t,poly,run⟩ := body (l+1) (Nat.le_trans lo (Nat.le_succ _))
  exact ⟨chain (copy i l) (loop l c),sum copyTime (fun n => cost (t n) n),
    sum_poly copy_poly (cost_poly poly),fun n => debit_repeat key lo (run n)⟩

theorem Pays.congr (p : Pays k g) (eq : ∀ e, g e = h e) : Pays k h := by
  intro l lo
  obtain ⟨c,t,poly,run⟩ := p l lo
  refine ⟨c,t,poly,?_⟩
  intro n x e s m
  obtain ⟨u,take,mu,gd,paid⟩ := run n x e s m
  exact ⟨u,take,mu,gd,paid.amount (eq e)⟩

theorem pays_reg (key : i < k) : Pays k (fun e => e i) :=
  have p : Pays k (fun e => 1 * e i) :=
    pays_repeat (g := fun _ => 1) key
      (fun l _ => ⟨unitStep k,fun _ => 3,.constant 3,fun _ pos => debit_unit k l pos⟩)
  p.congr (fun _ => Nat.one_mul _)

theorem Pays.add (p : Pays k g) (q : Pays k h) : Pays k (fun e => g e + h e) := by
  intro l lo
  obtain ⟨c,t,hc,pc⟩ := p l lo
  obtain ⟨d,u,hd,pd⟩ := q l lo
  refine ⟨chain c d,sum t u,sum_poly hc hd,?_⟩
  intro n x e s m
  obtain ⟨v,tv,mv,gv,pv⟩ := pc n x e s m
  obtain ⟨w,tw,mw,gw,pw⟩ := pd n x e v mv
  exact ⟨w,then_do tv tw,mw,gv.trans gw,pv.trans pw⟩

theorem Pays.mul_reg (p : Pays k g) (key : j < k) : Pays k (fun e => g e * e j) := by
  apply pays_repeat key
  intro l lo
  obtain ⟨c,t,poly,run⟩ := p l lo
  exact ⟨c,t,poly,fun n _ => run n⟩

end PNP.Pure.Tape.Cursor.Counter

#print axioms PNP.Pure.Tape.Cursor.Counter.repeating_step
#print axioms PNP.Pure.Tape.Cursor.Counter.debit_repeat
#print axioms PNP.Pure.Tape.Cursor.Counter.pays_repeat
#print axioms PNP.Pure.Tape.Cursor.Counter.Pays.congr
#print axioms PNP.Pure.Tape.Cursor.Counter.pays_reg
#print axioms PNP.Pure.Tape.Cursor.Counter.Pays.add
#print axioms PNP.Pure.Tape.Cursor.Counter.Pays.mul_reg
