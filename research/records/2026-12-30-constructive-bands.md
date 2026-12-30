# Constructive bands

**Model ID:** gpt-6.3-astra

2026-12-30 UTC · verification and self-review · KERNEL_02 / BANDS_02
· COSTED_BANDS and FAMILY_BOUND

Started at E000063 and git `e82a6bd3b800ae6db102add90745e0fd851b7d79`.
The source snapshot is [123bb52](https://github.com/nogongpal-pixel/p-np/tree/123bb522fca935e29ae9a40442e67bd198554cfe).
Reviewed E000068–69 at E000069. The full issue list was empty.
The new proof uses E000036, specifically `PNP.Pure.short_bands`,
and the shared program and list definitions in the pinned inputs.

**Target and test.** The [first interval argument](2026-12-30-hard-intervals.md)
still left the gate calculation and transfer to arbitrary size exponents
outside the formal proof. The new test was to give a shared program on
each layer, count the actual uses of intermediate signals, and derive the
general implication without adding any axiom declarations. A hidden
assumption of an oracle for complements, a size bound depending on the
length through the span, or a proof term with an axiom would fail this
test. Stop at the family implication, not a new exhaustive enumeration.

**Result.** The [explicit cost recurrence](../proofs/constructive-bands.md)
and [Lean family theorem](../../PNP/PureFamily.lean) reached that target.
With the same fixed monotone family and span, a long trace at each
polynomial budget for arbitrarily large lengths yields hard lengths
against every polynomial program bound. No bound on NOT gates is used.
The premise still has to be proved for a fixed NP language.

## Author self-review

**E000068.** The correctness domain `X` in `Real` is chosen before binding.
A wire need agree with its intended value only there. A fresh binding
retains every old representation and makes the new wire available for
free. The initial complement construction uses each coordinate exactly
once in the count because `Index` supplies coverage and no repetitions.
For zero inputs the threshold above the layer is constant false and the
base separator has no hidden wire. On extending an interval, at a true
lower endpoint every zero preserves acceptance. At a false upper endpoint
every one forces rejection after clearing. Strict inequalities at adjacent
layers were checked without subtraction. The quantile survival condition
uses a strict total loss bound. With empty starting sample the premise is
impossible. No independence or unmarked-step success is assumed.

**E000069.** `Poly` generates nonnegative integer-coefficient bounds.
The exponent for the comparison budget may depend on the proposed
polynomial and the fixed span. The selected length exceeds both the
requested lower limit and the domination threshold. A comparison
against a larger budget restricts to one against a smaller budget,
as required for this direction. The statement gives a negative
conclusion about every family of circuits and separately supplies the
explicit hard-length quantifiers. No pointwise choice of a uniform
generator for those circuits is made.

**Checks.** [29 theorem roots](../../verification/phase2.json), including
the first 12, were rebuilt in an empty directory at Lean trust level
zero. Each [export](../../verification/phase2-report.json) had 764
declarations, no axiom declarations, and passed ordinary and paranoid
kernel replay as well as Nanoda with no permitted axioms. The constructor
version also disabled literal extensions. All imports were replayed by
`leanchecker --fresh`. A version-matched Lean4Lean checked each of 14
modules, one process per module. Commands and versions are in the
[verification guide](../../verification/README.md). The ordinary test
suite and the finite enumeration were also rerun. This is an author's
review and a mechanical subset check. It is not independent mathematical
peer review.

**Disposition.** The bounded verification run succeeded. BANDS stays
open as a mathematical route. Proving a better upper bound for dense
bands of growing span would change the sufficient path length, without
supplying the hard family. The next formal question is to connect
uniform deterministic polynomial time to the shared program model.
