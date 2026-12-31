import PNP.PureTableauSound
import PNP.PureTableauComplete

/-!
# Positive tableaux and bounded executions

Soundness extracts the guess specified by the certificate. Completeness
chooses one table before the bounded program, source and certificate
readouts are supplied. The conclusion concerns the result bit after L
steps, even for a machine that has not halted by that time.
-/

namespace PNP.Pure.Tape.Universal

theorem tableau_sound {Q Γ : Type} (M : Machine Q Γ) {L R n : Nat}
    (len : n+n ≤ L) (two : 2 ≤ R) (lim : R ≤ L)
    (states : M.states.length ≤ R) (symbols : M.symbols.length ≤ R) (x : Word n) :
    ∀ z : Data, ProgramAt z R (Index.describe M) → SourceAt z x → Tableau z L R n →
      M.result (append x (witness z n)) L = true :=
  fun z program source table =>
    TableauProof.accepted M ⟨len,two,lim,states,symbols⟩ program source
      (TableauProof.witness_guess z n) table

theorem tableau_complete {Q Γ : Type} (M : Machine Q Γ) {L R n : Nat}
    (len : n+n ≤ L) (two : 2 ≤ R) (lim : R ≤ L)
    (states : M.states.length ≤ R) (symbols : M.symbols.length ≤ R) (x : Word n) :
    ∀ y : Word n, M.result (append x y) L = true →
      ∃ p : Table, ∀ z : Data, ProgramAt z R (Index.describe M) → SourceAt z x →
        Written z L p → Tableau z L R n :=
  fun y yes => ⟨TableauProof.record M x y,fun _ program source wr =>
    TableauProof.recorded M ⟨len,two,lim,states,symbols⟩ program source wr yes⟩

end PNP.Pure.Tape.Universal

#print axioms PNP.Pure.Tape.Universal.tableau_sound
#print axioms PNP.Pure.Tape.Universal.tableau_complete
