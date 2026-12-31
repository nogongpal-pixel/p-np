import PNP.PureTracePair

/-!
# The duplicated row transfers lower bounds to every accepting proof

One specified row and a final comparison suffice. No circuit is asked
to locate this row. Its time index is fixed separately for each input.
Building the preceding machine for an arbitrary complexity class is not
part of the following implication.
-/

namespace PNP.Pure.Tape.TraceBound

variable {Q Γ : Type} {M : Machine Q Γ} (A : Comparator M)
variable {n k L R i t j e b : Nat} {x : Word n} {c : Config Q Γ} {f : Nat → Bool}

theorem unmodified (c : Config Q Γ) (a : Γ) (ne : i ≠ e) :
    (replaceCell c e a).cells i = c.cells i := ite_eq_right ne

theorem earlier_pair {v : Bool} (original : Duplicated A c i v) (lt : i < e) :
    Duplicated A (replaceCell c (e*2) (A.letter true)) i v := by
  have bound : i*2+2 ≤ e*2 := Nat.le_trans (Nat.le_of_eq (Nat.succ_mul i 2).symm)
    (Nat.mul_le_mul_right 2 lt)
  exact ⟨(unmodified _ _ (Nat.ne_of_lt (Nat.le_of_succ_le bound))).trans original.1,
    (unmodified _ _ (Nat.ne_of_lt bound)).trans original.2⟩

theorem changed_rejects (state : c.state = A.beginPair) (pos : c.head = 0)
    (pairs : ∀ i, i < e → ∃ v, Duplicated A c i v) (last : Duplicated A c e false)
    (time : e*2+2 ≤ j) :
    M.accept (future M (replaceCell c (e*2) (A.letter true)) j).state = false := by
  let changed := replaceCell c (e*2) (A.letter true)
  have before : ∀ i, i < e → ∃ v, Duplicated A changed i v :=
    fun i hi => (pairs i hi).elim fun v hv => ⟨v,earlier_pair A hv hi⟩
  have marker := scan_pairs A (c := changed) state pos before
  exact reject_split A marker (ite_eq_left rfl)
    ((unmodified _ _ (Ne.symm (Nat.ne_of_lt (Nat.lt_succ_self _)))).trans last.2) time

def OutputRow (x : Word n) (k t j : Nat) (f : Nat → Bool) :=
  let c := M.after (fullInput x) t
  k < n ∧ t+j = 2^n ∧ (2^k)*2 < j ∧
    c.state = A.beginPair ∧ c.head = 0 ∧ c.cells ((2^k)*2) = A.marker ∧
    ∀ i, i < 2^k → Duplicated A c i (f i)

theorem continue_after (M : Machine Q Γ) (x : Word n) (t j : Nat) :
    future M (M.after x t) j = M.after x (t+j) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg M.step ih

theorem row_accepted (row : OutputRow A x k t j f) : Accepts M x := by
  obtain ⟨_,finish,time,state,pos,stop,pairs⟩ := row
  have all := scan_pairs A state pos (fun i hi => ⟨f i,pairs i hi⟩)
  have yes := accept_marker A all stop time
  rw [continue_after,finish] at yes
  exact yes

theorem row_sensitive (row : OutputRow A x k t j f) :
    Sensitive M x (fun v : Word k => f (value v)) t j (A.letter true) := by
  obtain ⟨small,finish,time,state,pos,_,pairs⟩ := row
  refine ⟨small,finish,?_⟩
  intro v
  have hi := value_lt v
  have pair := pairs _ hi
  constructor
  · intro yes
    exact pair.1.trans (congrArg A.letter yes)
  · intro no
    have room : value v * 2 + 2 ≤ (2^k)*2 :=
      Nat.le_trans (Nat.le_of_eq (Nat.succ_mul _ _).symm) (Nat.mul_le_mul_right _ hi)
    exact changed_rejects A state pos
      (fun i lt => ⟨f i,pairs i (Nat.lt_trans lt hi)⟩) (no ▸ pair)
      (Nat.le_trans room (Nat.le_of_lt time))

def BitLower (f : Nat → Bool) (k b : Nat) :=
  ∀ q : Program (Fin k), (∀ v : Word k, output q v = f (value v)) → b < q.size

theorem row_lower (size : Universal.TableauProof.Fits M (2^n) R n)
    (start : Starts (code M R) x) (row : OutputRow A x k t j f)
    (hard : BitLower f k b) : Lower M R x b :=
  have yes := row_accepted A row
  ⟨yes,exact_evidence M size start yes,transfer_lower M size start (row_sensitive A row) hard⟩

theorem row_cone {s : Nat → Nat} (legal : Legal M R) (H : Nat) (len : Universal.headSize R ≤ H)
    (bounds : ∀ n, H ≤ n → n+n ≤ 2^n)
    (rows : ∀ n, H ≤ n → ∀ x : Word n, Starts (code M R) x →
      ∃ k t j f, OutputRow A x k t j f ∧ BitLower f k (s n)) : Cone s := by
  refine ⟨_,_,M,R,H,legal,len,?_⟩
  intro n hn x start
  obtain ⟨k,t,j,f,row,hard⟩ := rows n hn x start
  exact row_lower A (fits_prefix legal (bounds n hn) start) start row hard


end PNP.Pure.Tape.TraceBound

#print axioms PNP.Pure.Tape.TraceBound.unmodified
#print axioms PNP.Pure.Tape.TraceBound.earlier_pair
#print axioms PNP.Pure.Tape.TraceBound.changed_rejects
#print axioms PNP.Pure.Tape.TraceBound.continue_after
#print axioms PNP.Pure.Tape.TraceBound.row_accepted
#print axioms PNP.Pure.Tape.TraceBound.row_sensitive
#print axioms PNP.Pure.Tape.TraceBound.row_lower
#print axioms PNP.Pure.Tape.TraceBound.row_cone
