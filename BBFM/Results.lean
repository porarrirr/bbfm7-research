import BBFM.Binary.Results
import BBFM.Denominator.MomentEventualSource
import BBFM.Denominator.MomentSourceInterior
import BBFM.Denominator.SourceFourEdges
import BBFM.Denominator.Bridge.FiniteTransfer

/-! Public statements for the BBFM results. The conjectures defined at the end
remain open; the preceding theorems specify the proved ranges explicitly. -/

open Polynomial

namespace BBFM

/-- BBFM Conjecture 4 above the explicit cutoff 2^(10^8).
The denominator is the actual monic common-gcd quotient over the rationals. -/
theorem conjecture4_large_n (n : ℕ) (hn : 2 ^ ((10 : ℕ) ^ 8) ≤ n) :
    DenominatorBridge.SourceDenLC n := by
  intro k hk
  exact BBFMMoment.source_den_logconcave_of_pow_le n k ((10 : ℕ) ^ 8) hk le_rfl hn

/-- The large-n denominator inequality is strict at every internal index. -/
theorem conjecture4_large_n_strict (n k : ℕ)
    (hn : 2 ^ ((10 : ℕ) ^ 8) ≤ n) (hk : 1 ≤ k)
    (hkd : k < (denReduced n).natDegree) :
    (denReduced n).coeff (k - 1) * (denReduced n).coeff (k + 1) <
      (denReduced n).coeff k ^ 2 :=
  BBFMMoment.source_den_strict_of_pow_le n k ((10 : ℕ) ^ 8) hk hkd le_rfl hn

/-- Complete source-denominator classification on 1 <= n <= 32. -/
theorem conjecture4_through_32 (n : ℕ) (hn : 1 ≤ n) (hn32 : n ≤ 32) :
    DenominatorBridge.SourceDenLC n ↔ n ≠ 3 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 :=
  DenominatorBridge.source_denominator_classification_through_32 n hn hn32

/-- OPEN: denominator log-concavity at every positive n outside the four
exceptional sizes. -/
def Conjecture4 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 3 → n ≠ 5 → n ≠ 6 → n ≠ 7 →
    DenominatorBridge.SourceDenLC n

end BBFM

#print axioms BBFM.revisedConjecture6
#print axioms BBFM.binaryLogConcavityBesideCenter
#print axioms BBFM.conjecture4_large_n
#print axioms BBFM.conjecture4_large_n_strict
#print axioms BBFM.conjecture4_through_32
