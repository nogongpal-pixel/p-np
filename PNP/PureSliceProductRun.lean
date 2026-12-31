import PNP.PureSliceProduct

/-!
# The two phases of the product run

A single origin mark lets the second simulation start at cell zero.
The first machine may halt sooner than its clock. A run fragment up
to that halt suffices, since the first terminal state is absorbing.
-/

namespace PNP.Pure.Tape.Slice.Product

variable {Q Γ S Δ : Type} (M : Machine Q Γ) (N : Machine S Δ)
  {n t u : Nat} (x : Word n)

def initial := ((machine M N).load x).cells

def tape (c : Config Q Γ) (i : Nat) : Cell Γ Δ :=
  (decide (i = 0),c.cells i,(N.load x).cells i)

theorem loaded (i : Nat) :
    initial M N x i = (false,(M.load x).cells i,(N.load x).cells i) := by
  if lt : i < n then
    have one : initial M N x i = (machine M N).code (x ⟨i,lt⟩) := dite_eq_left lt
    have a : (M.load x).cells i = M.code (x ⟨i,lt⟩) := dite_eq_left lt
    have b : (N.load x).cells i = N.code (x ⟨i,lt⟩) := dite_eq_left lt
    rw [one,a,b]
    rfl
  else
    have one : initial M N x i = (machine M N).blank := dite_eq_right lt
    have a : (M.load x).cells i = M.blank := dite_eq_right lt
    have b : (N.load x).cells i = N.blank := dite_eq_right lt
    rw [one,a,b]
    rfl

def Reached (t : Nat) :=
  let c := M.after x t
  Goes (machine M N) none 0 (initial M N x) (first c.state) c.head (tape N x c) (1+t)

theorem boot : Reached M N x 0 := by
  let a := initial M N x
  have init : Goes (machine M N) none 0 a (first M.start) 0
      (put a 0 (true,(a 0).2)) 1 := Goes.tick (d := .stay) rfl
  apply init.change
  intro j
  cases j with
  | zero =>
    rw [put_here]
    exact congrArg (fun z => (true,z.2)) (loaded M N x 0)
  | succ j =>
    exact (put_away _ _ (Nat.ne_of_gt (Nat.zero_lt_succ j))).trans (loaded M N x _)

theorem forward (c : Config Q Γ) (live : M.halted c.state ≠ true) :
    Goes (machine M N) (first c.state) c.head (tape N x c) (first (M.step c).state)
      (M.step c).head (tape N x (M.step c)) 1 := by
  let r := M.rule c.state (c.cells c.head)
  let a := tape N x c
  let w : Cell Γ Δ := ((a c.head).1,r.write,(a c.head).2.2)
  have rule : (machine M N).rule (first c.state) (a c.head) =
      ⟨first r.next,w,r.move⟩ := ite_eq_right live
  apply (Goes.tick rule).change
  intro i
  if eq : i = c.head then
    subst i
    have write : (M.step c).cells c.head = r.write := ite_eq_left rfl
    rw [put_here]
    exact congrArg (fun z => ((a c.head).1,z,(a c.head).2.2)) write.symm
  else
    have save : (M.step c).cells i = c.cells i := ite_eq_right eq
    exact (put_away _ _ eq).trans (congrArg (fun z => ((a i).1,z,(a i).2.2)) save.symm)

theorem until_stop : ∀ k, ∃ j, j ≤ k ∧ Reached M N x j ∧
    (M.halted (M.after x j).state = true ∨ j = k)
  | 0 => ⟨0,Nat.le_refl _,boot M N x,.inr rfl⟩
  | k+1 => by
    obtain ⟨j,le,path,done⟩ := until_stop k
    if stop : M.halted (M.after x j).state = true then
      exact ⟨j,Nat.le_succ_of_le le,path,.inl stop⟩
    else
      have eq := done.elim (fun bad => (stop bad).elim) id
      subst j
      exact ⟨k+1,Nat.le_refl _,path.follow (forward M N x _ stop),.inr rfl⟩

theorem return_path (c : Config Q Γ) (done : M.halted c.state = true) :
    Goes (machine M N) (first c.state) c.head (tape N x c)
      (last c.state N.start) 0 (tape N x c) (1+c.head+1) := by
  let a := tape N x c
  have begin : Goes (machine M N) (first c.state) c.head a (back c.state) c.head a 1 :=
    Goes.pass (d := .stay) (ite_eq_left done)
  have rewind := Goes.left (machine M N) (back c.state) a (Nat.zero_le c.head)
    (fun i pos _ => ite_eq_right (fun flag =>
      Nat.ne_of_gt pos ((truth (i = 0)).mp flag)))
  exact (begin.follow rewind).follow (Goes.pass (d := .stay) rfl)

def overhead (t : Nat) := (1+t) + (1+t+1)

theorem launch (stop : M.halted (M.after x t).state = true) :
    Branch.Launch (second M N (M.after x t).state) x x (overhead t) := by
  obtain ⟨j,le,path,done⟩ := until_stop M N x t
  have stopped := done.elim id (fun eq => eq.symm ▸ stop)
  have run := path.follow (return_path M N x _ stopped)
  have bound : 1+j + (1+(M.after x j).head+1) ≤ overhead t :=
    Nat.add_le_add (Nat.add_le_add_left le 1)
      (Nat.succ_le_succ (Nat.add_le_add_left (Nat.le_trans (M.drift x j) le) 1))
  rw [M.stable x stopped le]
  exact ⟨tape N x (M.after x j),run.weaken bound,fun _ => ⟨True.intro,rfl⟩⟩

theorem terminal (a : M.halted (M.after x t).state = true)
    (b : N.halted (N.after x u).state = true) :
    ((machine M N).after x (overhead t + u)).state =
      last (M.after x t).state (N.after x u).state := by
  obtain ⟨v,le,ready⟩ := (launch M N x a).ready
  have state := (Branch.advance_simulation ready u).1
  have done : (machine M N).halted ((machine M N).after x (v+u)).state = true :=
    (congrArg (machine M N).halted state).trans b
  exact ((machine M N).stable x done (Nat.add_le_add_right le u)).trans state

theorem overhead_poly {p : Nat → Nat} (poly : Poly p) : Poly (fun n => overhead (p n)) :=
  have one := Poly.constant 1
  (one.add poly).add ((one.add poly).add one)

end PNP.Pure.Tape.Slice.Product

#print axioms PNP.Pure.Tape.Slice.Product.loaded
#print axioms PNP.Pure.Tape.Slice.Product.boot
#print axioms PNP.Pure.Tape.Slice.Product.forward
#print axioms PNP.Pure.Tape.Slice.Product.until_stop
#print axioms PNP.Pure.Tape.Slice.Product.return_path
#print axioms PNP.Pure.Tape.Slice.Product.launch
#print axioms PNP.Pure.Tape.Slice.Product.terminal
#print axioms PNP.Pure.Tape.Slice.Product.overhead_poly
