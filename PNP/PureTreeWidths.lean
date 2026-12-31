import PNP.PureTreePrefix

/-!
# Moving a certificate to another width

The old witness may have any length. With a guard already present,
truncating or zero-extending the witness preserves the observed bits.
Otherwise an all-zero witness always suffices. In particular the
projection at width n already contains the projection at every width.
-/

namespace PNP.Pure.Tape.Tree

open PNP.Pure.Tape.Lift PNP.Pure.Tape.Universal

variable {q : Nat → Nat} {n m k : Nat} {x : Word n} {u : Word m}

def Enough (q : Nat → Nat) : Prop :=
  ∀ n L, Wide.start L ≤ n → Wide.start L + certSize L ≤ n + q n

theorem enough (wide : ∀ n, n ≤ q n) : Enough q :=
  fun n L le =>
    have fit := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Wide.room L) le)
    Nat.add_le_add le (Nat.le_trans fit (wide n))

theorem enough_third (wide : ∀ n, n ≤ 3*q n+2) : Enough q := by
  intro n L le
  have start : 3*certSize L ≤ Wide.start L :=
    Nat.mul_le_mul_left 3 (Nat.le_trans (Nat.le_succ _) (Nat.le_add_left _ _))
  have fit : certSize L ≤ q n := by
    apply Nat.le_of_not_lt
    intro small
    have low : 3*q n+2 < n :=
      Nat.le_trans (Nat.mul_le_mul_left 3 small) (Nat.le_trans start le)
    exact Nat.not_lt_of_ge (wide n) low
  exact Nat.add_le_add le fit

theorem resize (room : ∀ L, Gate x L → Wide.start L + certSize L ≤ n+k)
    (ok : verifier (n+m) (append x u)) :
    ∃ v : Word k, verifier (n+k) (append x v) := by
  rcases live_cases x with live | no
  · obtain ⟨L,_,g⟩ := live
    let v := takeWord (stream u) k
    have same : ∀ i, i < k → stream u i = stream v i :=
      fun _ hi => (in_word v hi).symm
    exact ⟨v,(g.agrees (room L g) same).mp ok⟩
  · exact ⟨zeros k,inactive no k⟩

theorem any_width (ok : verifier (n+m) (append x u)) : F n x :=
  resize (k := n) (fun _ g => g.double) ok

theorem unrestricted (n : Nat) (x : Word n) :
    F n x ↔ ∃ m, ∃ y : Word m, verifier (n+m) (append x y) := by
  constructor
  · intro yes
    exact ⟨n,yes⟩
  · rintro ⟨m,y,yes⟩
    exact any_width yes

theorem agree (room : Enough q) (n : Nat) (x : Word n) :
    F n x ↔ target q n x := by
  constructor
  · rintro ⟨u,ok⟩
    exact resize (k := q n) (fun L g => room n L g.bound) ok
  · rintro ⟨u,ok⟩
    exact any_width ok

theorem width_iff (q : Nat → Nat) (wide : ∀ n, n ≤ q n) :
    ∀ n (x : Word n), F n x ↔ target q n x :=
  agree (enough wide)

theorem at_width (room : Enough q) : Window.AtWidth F q :=
  ⟨verifier,verifier_in_p,agree room⟩

theorem all_widths (q : Nat → Nat) (wide : ∀ n, n ≤ q n) :
    ∀ n (x : Word n), F n x ↔ ∃ y : Word (q n), verifier (n+q n) (append x y) :=
  width_iff q wide

end PNP.Pure.Tape.Tree

#print axioms PNP.Pure.Tape.Tree.enough
#print axioms PNP.Pure.Tape.Tree.enough_third
#print axioms PNP.Pure.Tape.Tree.resize
#print axioms PNP.Pure.Tape.Tree.any_width
#print axioms PNP.Pure.Tape.Tree.unrestricted
#print axioms PNP.Pure.Tape.Tree.agree
#print axioms PNP.Pure.Tape.Tree.width_iff
#print axioms PNP.Pure.Tape.Tree.at_width
#print axioms PNP.Pure.Tape.Tree.all_widths
