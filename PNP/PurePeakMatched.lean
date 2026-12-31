import PNP.PurePeakSupport

/-!
# The support bound and the circuit obstruction hold together

The quotient of the smaller truth-table length by its arity gives
a lower bound on the gate count of the sparse projection.
-/

namespace PNP.Pure.Tape.Peak.Slices

open TraceBound Universal Lift

variable {N n m s t i j k a b p L R I : Nat}
variable {Q Γ : Type} (M : Machine Q Γ) {T B q : Nat → Nat} {F : Family} {x : Word n}

def allowance (M : Machine Q Γ) (T : Nat → Nat) (N b : Nat) :=
  let p := width N (b+b)
  let l := LengthCode.bound M T p
  p + LengthCode.reserved l + l

def ticket (M : Machine Q Γ) (T B : Nat → Nat) (N : Nat) :=
  scale N (B N) (allowance M T N (B N))

theorem ticket_poly (clock : Poly T) (hp : Poly B) : Poly (ticket M T B) := by
  have d := (Poly.constant 3).mul (Poly.variableN.add (hp.add hp))
  have l := (LengthCode.bound_poly M clock).compose d
  have c := (d.add (LengthCode.reserved_poly.compose l)).add l
  exact LengthCode.room_poly Poly.variableN (LengthCode.pair_poly hp c)

theorem covers (T B : Nat → Nat) (N : Nat) :
    Support (Steps (saving M T) (ticket M T B)) N (B N + B N) :=
  uniform_support (b := B N) (k := allowance M T N (B N)) rfl

variable {M}

theorem filtered (dec : M.Decides T request) (len : width n (2^n) = N+m)
    (room : 3*n+2 < N) (lim : Range b (2^n))
    (deep : LengthCode.bound M T (N+m) ≤ scale N b k)
    (space : m + LengthCode.reserved (LengthCode.bound M T (N+m)) ≤ scale N b k) :
    maximal n x ↔ ∃ y : Word (scale N b k), saving M T _ (append (strip N x) y) := by
  have r := strip_reads room x
  have core := exact_width dec r room len space deep
  refine ⟨fun yes => ?_,fun h => core.mpr (h.elim fun y ok => ⟨y,ok.1⟩)⟩
  obtain ⟨y,ok⟩ := core.mp yes
  have good := (normal ok (read_more r room y) len).1
  have lo := (LengthCode.sized M T (N+m)).1.1
  have le := Nat.le_trans (Nat.le_add_right _ _) lo
  have full := Nat.le_trans (Nat.le_of_eq len) le
  have hn := Nat.le_trans (width_ge _ _) full
  have ht := Nat.le_trans (width_second _ _) full
  have l := Nat.le_trans deep (Nat.le_add_left _ N)
  have thin := (strip_thin room x).change (w := append (strip N x) y)
    (fun _ hi => stream_left _ _ hi)
  exact ⟨y,ok,limit_iff.mpr ⟨n,2^n,N+m,_,l,Nat.le_trans le l,thin,lim,hn,ht,good,
    (single_iff good hn ht).mpr rfl⟩⟩

theorem includes (dec : M.Decides T request) (clock : Poly T)
    (room : 3*n+2 < N) (lim : Range (B N) (2^n)) (big : N ≤ B N) :
    Contains (Steps (saving M T) (ticket M T B)) N n := by
  have low := Nat.le_trans (Nat.le_trans big lim.1) (width_second n _)
  obtain ⟨m,len⟩ := difference low
  have ne : n ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 2))
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt room))
  have p := Nat.le_trans (Nat.le_of_eq len.symm)
    (Nat.mul_le_mul_left 3 (Nat.add_le_add ne (Nat.le_of_lt (Nat.lt_of_not_ge lim.2))))
  have time := lengths_increase (LengthCode.bound_poly M clock) p
  have more := Nat.add_le_add (Nat.le_trans (Nat.le_add_left _ _) p)
    (lengths_increase LengthCode.reserved_poly time)
  have rich := scale_ge N (B N) (allowance M T N (B N))
  exact fun _ => filtered dec len room lim
    (Nat.le_trans time (Nat.le_trans (Nat.le_add_left _ _) rich))
    (Nat.le_trans more (Nat.le_trans (Nat.le_add_right _ _) rich))

def Matched (F : Family) (B : Nat → Nat) :=
  (∀ N, Support F N (B N + B N)) ∧
    ∃ H, ∀ N, H ≤ N → ∃ n, Range (B N) (2^n) ∧ 3*n+2 < N ∧ Contains F N n ∧
      ∀ c : Program (Fin N), Solves c (F N) → B N ≤ (n+6)*c.size+(n+3)

theorem sharpen (dec : M.Decides T request) (clock : Poly T) (h : Poly B)
    (big : ∀ N, N ≤ B N) :
    Matched (Steps (saving M T) (ticket M T B)) B := by
  have d := h.add h
  obtain ⟨a,grow⟩ := Balance.eventual (((d.mul d).mul d).mul (.constant 8))
  refine ⟨covers M T B,a+1,fun N late => ?_⟩
  have pos : 0 < B N := Nat.lt_of_le_of_lt (Nat.zero_le a) (Nat.lt_of_lt_of_le late (big N))
  obtain ⟨s,e⟩ := difference pos
  have eq : B N = s+1 := e.trans (Nat.add_comm _ _)
  obtain ⟨n,r⟩ := bracket_strict s
  rw [← eq] at r
  have hi := Nat.le_of_lt (Nat.lt_of_not_ge r.2)
  have up : 2^(3*n+3) ≤ 2^N := Nat.le_trans (Nat.le_of_eq (triple n))
    (Nat.le_trans (Nat.mul_le_mul_right 8 (Nat.mul_le_mul (Nat.mul_le_mul hi hi) hi))
      (grow N (Nat.le_of_lt late)))
  have room : 3*n+2 < N := Nat.le_of_not_lt fun lt => Nat.not_lt_of_ge up (Count.powers lt)
  have sub := includes (B := B) dec clock room r (big N)
  exact ⟨n,r,room,sub,fun _ ok => Nat.le_trans r.1 (cost sub ok)⟩

def SparsePowers : Prop :=
  ∃ V, InP V ∧ ∀ B, Poly B → (∀ N, N ≤ B N) →
    ∃ q, Poly q ∧ InP (Steps V q) ∧ Matched (Steps V q) B

theorem sparse_of_equality (eq : PeqNP) : SparsePowers := by
  obtain ⟨_,_,M,T,clock,dec⟩ := request_p eq
  have fast := saving_p M clock
  refine ⟨_,fast,?_⟩
  intro B poly big
  have len := ticket_poly M clock poly
  exact ⟨_,len,(eq _).mpr (steps_np fast len),sharpen dec clock poly big⟩

end PNP.Pure.Tape.Peak.Slices

#print axioms PNP.Pure.Tape.Peak.Slices.ticket_poly
#print axioms PNP.Pure.Tape.Peak.Slices.covers
#print axioms PNP.Pure.Tape.Peak.Slices.filtered
#print axioms PNP.Pure.Tape.Peak.Slices.includes
#print axioms PNP.Pure.Tape.Peak.Slices.sharpen
#print axioms PNP.Pure.Tape.Peak.Slices.sparse_of_equality
