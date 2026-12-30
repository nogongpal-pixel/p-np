import PNP.PureIndexClock
import PNP.PureIndexRun

/-!
# Natural-number indices covering the polynomial time and verifier models

Each index has a total Boolean interpretation. Good is a semantic
condition requiring legal finite control and halting on every input by
the decoded clock. No decision procedure for that condition is assumed.

The NP interpretation takes the finite disjunction over certificate
representatives of the encoded length. The enumeration itself has no
polynomial time guarantee. Each language witness has one index valid at
all input lengths.
-/

namespace PNP.Pure.Tape.Index

variable {n i : Nat} {F : Family} {Q Γ : Type}

def control (i : Nat) : Description := parse (unpack i).1

def limit (i : Nat) : Nat → Nat := clock (unpack i).2

def listing (i n : Nat) (x : Word n) : Bool :=
  (control i).result x (limit i n)

def Good (i : Nat) : Prop :=
  (∃ (Q Γ : Type) (M : Machine Q Γ), control i = describe M) ∧
  ∀ n (x : Word n), (control i).stopped x (limit i n) = true

theorem limit_poly (i : Nat) : Poly (limit i) := clock_poly _

theorem listing_same (i : Nat) {x y : Word n} (h : Same x y) :
    listing i n x = listing i n y :=
  result_same _ h _

theorem control_pack (M : Machine Q Γ) (k : Nat) :
    control (pack (machineCode M) k) = describe M :=
  (congrArg (fun a : Nat × Nat => parse a.1) (unpack_pack _ _)).trans (parse_machine M)

theorem limit_pack (i k : Nat) : limit (pack i k) = clock k :=
  congrArg (fun a : Nat × Nat => clock a.2) (unpack_pack i k)

theorem listing_ok (M : Machine Q Γ) (h : control i = describe M) (x : Word n) :
    listing i n x = M.result x (limit i n) :=
  (congrArg (fun d : Description => d.result x (limit i n)) h).trans (result_ok M x _)

theorem stop_ok (M : Machine Q Γ) (h : control i = describe M) (x : Word n) :
    (control i).stopped x (limit i n) = M.halted (M.after x (limit i n)).state :=
  (congrArg (fun d : Description => d.stopped x (limit i n)) h).trans (stopped_ok M x _)

theorem covers_good (hf : InP F) :
    ∃ i, Good i ∧ ∀ n (x : Word n), F n x ↔ listing i n x = true :=
  hf.elim fun Q hq => hq.elim fun Γ hΓ => hΓ.elim fun M hm => hm.elim fun _ spec =>
    (clock_complete spec.1).elim fun k eq =>
      let c := pack (machineCode M) k
      have ctrl : control c = describe M := control_pack M k
      have decides : M.Decides (limit c) F := ((limit_pack _ k).trans eq).symm ▸ spec.2
      have valid : Good c :=
        ⟨⟨Q,Γ,M,ctrl⟩,fun n x => (stop_ok M ctrl x).trans (decides n x).1⟩
      ⟨c,valid,fun n x => (decides n x).2.trans (bit_congr (listing_ok M ctrl x).symm)⟩

theorem covers (hf : InP F) : ∃ i, ∀ n (x : Word n), F n x ↔ listing i n x = true :=
  (covers_good hf).elim fun j h => ⟨j,h.2⟩

theorem in_p_of_good (valid : Good i)
    (same : ∀ n (x : Word n), F n x ↔ listing i n x = true) : InP F :=
  valid.1.elim fun Q hq => hq.elim fun Γ hΓ => hΓ.elim fun M ctrl =>
    ⟨Q,Γ,M,limit i,limit_poly i,fun n x =>
      ⟨(stop_ok M ctrl x).symm.trans (valid.2 n x),
        (same n x).trans (bit_congr (listing_ok M ctrl x))⟩⟩

theorem good_in_p (valid : Good i) : InP (fun n x => listing i n x = true) :=
  in_p_of_good valid fun _ _ => Iff.rfl

theorem p_iff (F : Family) :
    InP F ↔ ∃ i, Good i ∧ ∀ n (x : Word n), F n x ↔ listing i n x = true :=
  ⟨covers_good, fun h => h.elim fun _ hj => in_p_of_good hj.1 hj.2⟩

def verifier (i : Nat) := (unpack i).1

def GoodNP (i : Nat) := Good (verifier i)

def npListing (i n : Nat) (x : Word n) : Bool :=
  Pure.any (fun y => listing (verifier i) (n+limit i n) (append x y)) (words (limit i n))

theorem verifier_pack (i k : Nat) : verifier (pack i k) = i :=
  congrArg Prod.fst (unpack_pack i k)

theorem np_spec (i : Nat) (x : Word n) :
    npListing i n x = true ↔
      ∃ y : Word (limit i n), listing (verifier i) (n+limit i n) (append x y) = true :=
  (any_iff _ _).trans
    ⟨fun h => h.elim fun y hy => ⟨y,hy.2⟩,
     fun h => h.elim fun y hy => (representatives y).elim fun z hz =>
       ⟨z,hz.1,(listing_same _ (same_append (x := x) (x' := x) (fun _ => rfl) hz.2)).trans hy⟩⟩

theorem npListing_same (i : Nat) {x z : Word n} (same : Same x z) :
    npListing i n x = npListing i n z :=
  have agree : ∀ y : Word (limit i n), listing (verifier i) (n+limit i n) (append x y) =
      listing (verifier i) (n+limit i n) (append z y) :=
    fun _ => listing_same _ (same_append same (fun _ => rfl))
  bool_agree <| (np_spec i x).trans <| Iff.trans
    ⟨fun h => h.elim fun y hy => ⟨y,(agree y).symm.trans hy⟩,
     fun h => h.elim fun y hy => ⟨y,(agree y).trans hy⟩⟩ (np_spec i z).symm

theorem np_pack {k : Nat} {p : Nat → Nat} (i : Nat) (known : clock k = p) (x : Word n) :
    npListing (pack i k) n x = true ↔
      ∃ y : Word (p n), listing i (n+p n) (append x y) = true := by
  have step := np_spec (pack i k) x
  rw [verifier_pack, limit_pack, known] at step
  exact step

theorem covers_np_good (hf : InNP F) :
    ∃ i, GoodNP i ∧ ∀ n (x : Word n), F n x ↔ npListing i n x = true :=
  hf.elim fun _ hv => hv.elim fun _ spec =>
    (covers_good spec.1).elim fun j h => (clock_complete spec.2.1).elim fun k eq =>
      have valid : Good (verifier (pack j k)) := (verifier_pack j k).symm ▸ h.1
      ⟨pack j k,valid,fun n x =>
        (spec.2.2 n x).trans <| Iff.trans
          ⟨fun cert => cert.elim fun y hy => ⟨y,(h.2 _ _).mp hy⟩,
           fun cert => cert.elim fun y hy => ⟨y,(h.2 _ _).mpr hy⟩⟩
          (np_pack j eq x).symm⟩

theorem covers_np (hf : InNP F) : ∃ i, ∀ n (x : Word n), F n x ↔ npListing i n x = true :=
  (covers_np_good hf).elim fun j h => ⟨j,h.2⟩

theorem in_np_of_good (valid : GoodNP i)
    (same : ∀ n (x : Word n), F n x ↔ npListing i n x = true) : InNP F :=
  ⟨fun n x => listing (verifier i) n x = true,limit i,good_in_p valid,limit_poly i,
    fun n x => (same n x).trans (np_spec i x)⟩

theorem good_in_np (valid : GoodNP i) : InNP (fun n x => npListing i n x = true) :=
  in_np_of_good valid fun _ _ => Iff.rfl

theorem np_iff (F : Family) :
    InNP F ↔ ∃ i, GoodNP i ∧ ∀ n (x : Word n), F n x ↔ npListing i n x = true :=
  ⟨covers_np_good, fun h => h.elim fun _ hj => in_np_of_good hj.1 hj.2⟩

end PNP.Pure.Tape.Index

#print axioms PNP.Pure.Tape.Index.limit_poly
#print axioms PNP.Pure.Tape.Index.listing_same
#print axioms PNP.Pure.Tape.Index.control_pack
#print axioms PNP.Pure.Tape.Index.limit_pack
#print axioms PNP.Pure.Tape.Index.listing_ok
#print axioms PNP.Pure.Tape.Index.stop_ok
#print axioms PNP.Pure.Tape.Index.covers_good
#print axioms PNP.Pure.Tape.Index.covers
#print axioms PNP.Pure.Tape.Index.in_p_of_good
#print axioms PNP.Pure.Tape.Index.good_in_p
#print axioms PNP.Pure.Tape.Index.p_iff
#print axioms PNP.Pure.Tape.Index.verifier_pack
#print axioms PNP.Pure.Tape.Index.np_spec
#print axioms PNP.Pure.Tape.Index.npListing_same
#print axioms PNP.Pure.Tape.Index.np_pack
#print axioms PNP.Pure.Tape.Index.covers_np_good
#print axioms PNP.Pure.Tape.Index.covers_np
#print axioms PNP.Pure.Tape.Index.in_np_of_good
#print axioms PNP.Pure.Tape.Index.good_in_np
#print axioms PNP.Pure.Tape.Index.np_iff
