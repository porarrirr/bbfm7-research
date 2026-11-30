import BBFM.Binary.Positivity
import BBFM.Binary.SourceCentralLCFinite
import BBFM.Binary.LogConcavity.PowerConcavityReflection

open Polynomial

namespace Swarm.BBFM7Structural

/-- Local log-concavity of an integer polynomial coefficient sequence. -/
def CoefficientLC (P : ℤ[X]) (k : ℕ) : Prop :=
  P.coeff (k - 1) * P.coeff (k + 1) ≤ (P.coeff k) ^ 2

/-- The odd parameters introduce no additional cases, stated for the binary
endpoint before importing the protected public endpoint module. -/
theorem evenParametersSufficeCorrected
    (h : ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, 1 ≤ k →
      (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
        ((numB (2 * m)).coeff k) ^ 2) :
    BinaryResearch.CorrectedBinaryLogConcavity := by
  intro n hn k hk
  rw [BinaryResearch.numB_even_part n]
  exact h (n / 2) (by omega) k hk

/-- Symmetry about an even degree and the zero tail reduce every local
log-concavity inequality to the lower half of the support. -/
theorem coefficientLC_of_lower_half (P : ℤ[X]) (c : ℕ)
    (hP : BinaryShape.HasShape P (2 * c))
    (hlower : ∀ k : ℕ, 1 ≤ k → k ≤ c → CoefficientLC P k)
    (k : ℕ) (hk : 1 ≤ k) : CoefficientLC P k := by
  unfold CoefficientLC
  by_cases hkD : 2 * c < k
  · have hz : P.coeff (k + 1) = 0 := hP.support (k + 1) (by omega)
    rw [hz, mul_zero]
    exact sq_nonneg (P.coeff k)
  · by_cases hklo : k ≤ c
    · exact hlower k hk hklo
    · by_cases hktop : k = 2 * c
      · have hz : P.coeff (k + 1) = 0 := hP.support (k + 1) (by omega)
        rw [hz, mul_zero]
        exact sq_nonneg (P.coeff k)
      · let j : ℕ := 2 * c - k
        have hjpos : 1 ≤ j := by omega
        have hjlo : j ≤ c := by omega
        have hj := hlower j hjpos hjlo
        have hkm : k - 1 ≤ 2 * c := by omega
        have hk0 : k ≤ 2 * c := by omega
        have hkp : k + 1 ≤ 2 * c := by omega
        have hleft := hP.symm (k - 1) hkm
        have hmid := hP.symm k hk0
        have hright := hP.symm (k + 1) hkp
        have hleftIx : 2 * c - (k - 1) = j + 1 := by omega
        have hmidIx : 2 * c - k = j := by omega
        have hrightIx : 2 * c - (k + 1) = j - 1 := by omega
        rw [hleftIx] at hleft
        rw [hmidIx] at hmid
        rw [hrightIx] at hright
        rw [hleft, hmid, hright, mul_comm (P.coeff (j + 1)) (P.coeff (j - 1))]
        exact hj

/-- The exact unresolved lower-half hypothesis for even source parameters. -/
def EvenLowerHalfLC : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, 1 ≤ k → k ≤ BinaryResearch.center (2 * m) →
    CoefficientLC (numB (2 * m)) k

/-- The registered conjecture follows from its even lower-half form. -/
theorem revisedConjecture7_of_evenLowerHalfLC (h : EvenLowerHalfLC) :
    BinaryResearch.CorrectedBinaryLogConcavity := by
  apply evenParametersSufficeCorrected
  intro m hm k hk
  have hshape : BinaryShape.HasShape (numB (2 * m)) (2 * BinaryResearch.center (2 * m)) :=
    BinaryResearch.numB_shape (2 * m) (by omega)
  exact coefficientLC_of_lower_half (numB (2 * m)) (BinaryResearch.center (2 * m))
    hshape (h m hm) k hk



/-- At the exact center, symmetry identifies the two neighbors and lower-half
monotonicity gives the Turan inequality. -/
theorem coefficientLC_center_of_shape (P : ℤ[X]) (c : ℕ) (hc : 1 ≤ c)
    (hP : BinaryShape.HasShape P (2 * c)) : CoefficientLC P c := by
  unfold CoefficientLC
  have hl := hP.mono (c - 1) (by omega)
  rw [Nat.sub_add_cancel hc] at hl
  have hr := BinaryResearch.even_shape_upper_mono P c hP c le_rfl
  calc
    P.coeff (c - 1) * P.coeff (c + 1) ≤ P.coeff c * P.coeff (c + 1) :=
      mul_le_mul_of_nonneg_right hl (hP.nonneg _)
    _ ≤ P.coeff c * P.coeff c :=
      mul_le_mul_of_nonneg_left hr (hP.nonneg _)
    _ = P.coeff c ^ 2 := by ring

/-- The exact interior obstruction after using the first edge, the center,
and the proved coefficients adjacent to the center. -/
def InteriorEvenLowerHalfLC : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, 2 ≤ k →
    k + 1 < BinaryResearch.center (2 * m) →
    CoefficientLC (numB (2 * m)) k

/-- The full even lower half follows from the strict interior range. -/
theorem evenLowerHalfLC_of_interior (h : InteriorEvenLowerHalfLC) :
    EvenLowerHalfLC := by
  intro m hm k hk hklo
  let c := BinaryResearch.center (2 * m)
  have hcge : m ≤ c := by
    dsimp [c]
    rw [BinaryResearch.center_double]
    omega
  have hc1 : 1 ≤ c := by omega
  by_cases hk1 : k = 1
  · subst k
    exact BinaryResearch.numB_first_edge (2 * m)
  · by_cases hkc : k = c
    · subst k
      exact coefficientLC_center_of_shape (numB (2 * m)) c hc1
        (BinaryResearch.numB_shape (2 * m) (by omega))
    · by_cases hknext : k + 1 = c
      · have hadj := (BinaryResearch.source_adjacent_to_center_logconcavity_all (2 * m) (by omega)).1
        have hkeq : k = c - 1 := by omega
        rw [hkeq]
        unfold CoefficientLC
        have hlm : c - 1 - 1 = c - 2 := by omega
        have hlp : c - 1 + 1 = c := by omega
        rw [hlm, hlp]
        exact hadj
      · exact h m hm k (by omega) (by omega)

/-- The registered conjecture follows from the strict interior lower half. -/
theorem revisedConjecture7_of_interiorEvenLowerHalfLC
    (h : InteriorEvenLowerHalfLC) : BinaryResearch.CorrectedBinaryLogConcavity :=
  revisedConjecture7_of_evenLowerHalfLC (evenLowerHalfLC_of_interior h)


/-- Power-concavity at a positive interior coefficient implies ordinary
log-concavity. Outside the support the right neighbor vanishes. -/
theorem coefficientLC_of_powerConcave (n : ℕ) (hn : 2 ≤ n) (p : ℤ) (hp : 1 ≤ p)
    (hpc : BinaryResearch.PowerConcave p (numB n))
    (k : ℕ) (hk : 1 ≤ k) : CoefficientLC (numB n) k := by
  unfold CoefficientLC
  by_cases hkD : 2 * BinaryResearch.center n < k
  · have hz : (numB n).coeff (k + 1) = 0 :=
      BinaryResearch.numB_support n (k + 1) (by omega)
    rw [hz, mul_zero]
    exact sq_nonneg ((numB n).coeff k)
  · have hpcz := hpc (k : ℤ)
    have he₁ : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    have he₂ : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [he₁, he₂, BinaryShape.intCoeff_nat, BinaryShape.intCoeff_nat,
      BinaryShape.intCoeff_nat] at hpcz
    exact BinaryResearch.powerConcaveAt_logconcave p _ _ _ hp
      (BinaryResearch.numB_nonneg n (k - 1))
      (BinaryResearch.numB_coeff_pos n hn k (by omega))
      (BinaryResearch.numB_nonneg n (k + 1)) hpcz

/-- The stronger quantitative source invariant would prove the registered
conjecture directly. -/
theorem revisedConjecture7_of_sourcePowerConcavity
    (h : BinaryResearch.SourcePowerConcavity) : BinaryResearch.CorrectedBinaryLogConcavity := by
  intro n hn k hk
  exact coefficientLC_of_powerConcave n (by omega) ((n : ℤ) - 1) (by omega)
    (h n hn) k hk

/-- The exact quantitative lower-half hypothesis at even source parameters.
This is the input needed by the reflection theorem for power-concavity. -/
def EvenLowerHalfPC : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ k : ℕ, 2 * k ≤ 2 * BinaryResearch.center (2 * m) →
    BinaryResearch.PowerConcaveAt ((2 * m : ℤ) - 1)
      (BinaryShape.intCoeff (numB (2 * m)) ((k : ℤ) - 1))
      (BinaryShape.intCoeff (numB (2 * m)) k)
      (BinaryShape.intCoeff (numB (2 * m)) ((k : ℤ) + 1))

theorem powerConcave_even_of_evenLowerHalfPC (h : EvenLowerHalfPC)
    (m : ℕ) (hm : 3 ≤ m) :
    BinaryResearch.PowerConcave ((2 * m : ℤ) - 1) (numB (2 * m)) := by
  exact BinaryResearch.powerConcave_of_lower_half ((2 * m : ℤ) - 1) (numB (2 * m))
    (2 * BinaryResearch.center (2 * m))
    (BinaryResearch.numB_shape (2 * m) (by omega)) (h m hm)

/-- Reflection reduces the terminal conjecture to quantitative curvature on
the even lower half. -/
theorem revisedConjecture7_of_evenLowerHalfPC (h : EvenLowerHalfPC) :
    BinaryResearch.CorrectedBinaryLogConcavity := by
  apply evenParametersSufficeCorrected
  intro m hm k hk
  have hpc := powerConcave_even_of_evenLowerHalfPC h m hm
  exact coefficientLC_of_powerConcave (2 * m) (by omega) ((2 * m : ℤ) - 1) (by omega)
    hpc k hk

/-- Package the strict interior reduction in the same quantified shape as the
terminal target. -/
theorem interior_even_lower_half_reduction :
    InteriorEvenLowerHalfLC → BinaryResearch.CorrectedBinaryLogConcavity :=
  revisedConjecture7_of_interiorEvenLowerHalfLC

end Swarm.BBFM7Structural
