import BBFM.Binary.GeometricLC
import BBFM.Binary.PowerConcavity
import BBFM.Binary.Positivity

open Polynomial BinaryShape
namespace Swarm.BBFM7.RecurrenceAlgebra

/-- The mixed adjacent product inequality controlling addition of two
coefficientwise log-concave polynomials. -/
def CrossLogConcaveAt (P Q : ℤ[X]) (k : ℕ) : Prop :=
  P.coeff (k - 1) * Q.coeff (k + 1) +
    Q.coeff (k - 1) * P.coeff (k + 1) ≤
      2 * P.coeff k * Q.coeff k

/-- Addition preserves coefficient log-concavity when the two summands satisfy
the displayed mixed adjacent inequality. No nonnegativity hypothesis is needed:
the expansion is exact over the integers. -/
theorem coeffLogConcave_add_of_cross (P Q : ℤ[X])
    (hP : BinaryResearch.CoeffLogConcave P)
    (hQ : BinaryResearch.CoeffLogConcave Q)
    (hcross : ∀ k : ℕ, 1 ≤ k → CrossLogConcaveAt P Q k) :
    BinaryResearch.CoeffLogConcave (P + Q) := by
  intro k hk
  have hP' := hP k hk
  have hQ' := hQ k hk
  have hx := hcross k hk
  unfold CrossLogConcaveAt at hx
  rw [coeff_add, coeff_add, coeff_add]
  nlinarith

/-- The mixed second-order inequality controlling addition of quantitative
power-concavity defects. Here the first triple is `(a,b,c)` and the second is
`(d,e,f)`. -/
def CrossPowerConcaveAt (p a b c d e f : ℤ) : Prop :=
  b * (d + f) + e * (a + c) + (p - 1) * (a * f + c * d) ≤
    2 * (p + 1) * b * e

/-- Exact addition closure of one quantitative curvature triple. This is the
defect expansion; it does not assert that the cross inequality is automatic. -/
theorem powerConcaveAt_add_of_cross (p a b c d e f : ℤ)
    (hA : BinaryResearch.PowerConcaveAt p a b c)
    (hB : BinaryResearch.PowerConcaveAt p d e f)
    (hx : CrossPowerConcaveAt p a b c d e f) :
    BinaryResearch.PowerConcaveAt p (a + d) (b + e) (c + f) := by
  unfold BinaryResearch.PowerConcaveAt CrossPowerConcaveAt at *
  nlinarith

/-- Polynomial form of the quantitative mixed inequality. -/
def CrossPowerConcavePolyAt (p : ℤ) (P Q : ℤ[X]) (z : ℤ) : Prop :=
  CrossPowerConcaveAt p
    (BinaryShape.intCoeff P (z - 1)) (BinaryShape.intCoeff P z)
    (BinaryShape.intCoeff P (z + 1))
    (BinaryShape.intCoeff Q (z - 1)) (BinaryShape.intCoeff Q z)
    (BinaryShape.intCoeff Q (z + 1))

/-- Addition of zero-extended coefficient sequences preserves power-concavity
precisely when the quantitative mixed inequality holds at every integer index. -/
theorem powerConcave_add_of_cross (p : ℤ) (P Q : ℤ[X])
    (hP : BinaryResearch.PowerConcave p P)
    (hQ : BinaryResearch.PowerConcave p Q)
    (hcross : ∀ z : ℤ, CrossPowerConcavePolyAt p P Q z) :
    BinaryResearch.PowerConcave p (P + Q) := by
  intro z
  have hx := hcross z
  unfold CrossPowerConcavePolyAt at hx
  simp only [BinaryResearch.intCoeff_add]
  exact powerConcaveAt_add_of_cross _ _ _ _ _ _ _ (hP z) (hQ z) hx

/-- A positive finite-shape power-concave polynomial is coefficient log-concave.
The zero tail is handled separately. -/
theorem coeffLogConcave_of_powerConcave (p : ℤ) (P : ℤ[X]) (D : ℕ)
    (hp : 1 ≤ p) (hshape : BinaryShape.HasShape P D) (hzero : 0 < P.coeff 0)
    (hpc : BinaryResearch.PowerConcave p P) :
    BinaryResearch.CoeffLogConcave P := by
  intro k hk
  by_cases hkD : k ≤ D
  · have hmid : 0 < P.coeff k := BinaryLC.shape_positive P D hshape hzero k hkD
    have hz := hpc (k : ℤ)
    have he₁ : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    have he₂ : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [he₁, he₂, BinaryShape.intCoeff_nat, BinaryShape.intCoeff_nat,
      BinaryShape.intCoeff_nat] at hz
    exact BinaryResearch.powerConcaveAt_logconcave p _ _ _ hp
      (hshape.nonneg (k - 1)) hmid (hshape.nonneg (k + 1)) hz
  · have hright : P.coeff (k + 1) = 0 := hshape.support (k + 1) (by omega)
    rw [hright, mul_zero]
    positivity

/-- The geometric product term in the exact even recurrence. -/
noncomputable def geometricTerm (m : ℕ) : ℤ[X] := jump m * numB (2 * m)

/-- The binomially smoothed half-index term in the exact even recurrence. -/
noncomputable def smoothingTerm (m : ℕ) : ℤ[X] :=
  (1 + X) ^ (2 * m + 2) * (numB (m + 1)).comp (X ^ 2)

/-- Mixed adjacent log-concavity obligation for one exact recurrence step. -/
def recurrenceCrossLC (m : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → CrossLogConcaveAt (geometricTerm m) (smoothingTerm m) k

/-- Mixed power-concavity obligation for one exact recurrence step. -/
def recurrenceCrossPC (m : ℕ) : Prop :=
  ∀ z : ℤ, CrossPowerConcavePolyAt ((2 * m + 1 : ℕ) : ℤ)
    (geometricTerm m) (smoothingTerm m) z

/-- If both recurrence summands are log-concave and their mixed adjacent
inequality holds, the next exact numerator is log-concave. -/
theorem numB_even_step_logConcave (m : ℕ)
    (hA : BinaryResearch.CoeffLogConcave (geometricTerm m))
    (hB : BinaryResearch.CoeffLogConcave (smoothingTerm m))
    (hx : recurrenceCrossLC m) :
    BinaryResearch.CoeffLogConcave (numB (2 * m + 2)) := by
  rw [BinaryResearch.numB_even_recurrence]
  exact coeffLogConcave_add_of_cross _ _ hA hB hx

/-- The stronger quantitative recurrence step. Its parameter is exactly the
source parameter of `numB (2*m+2)`, namely `(2*m+2)-1`. -/
theorem numB_even_step_powerConcave (m : ℕ)
    (hA : BinaryResearch.PowerConcave (((2 * m + 1 : ℕ) : ℤ)) (geometricTerm m))
    (hB : BinaryResearch.PowerConcave (((2 * m + 1 : ℕ) : ℤ)) (smoothingTerm m))
    (hx : recurrenceCrossPC m) :
    BinaryResearch.PowerConcave (((2 * m + 1 : ℕ) : ℤ)) (numB (2 * m + 2)) := by
  rw [BinaryResearch.numB_even_recurrence]
  exact powerConcave_add_of_cross _ _ _ hA hB hx

/-- The quantitative step already implies the ordinary next-step coefficient
inequalities through the unconditional shape theorem. -/
theorem numB_even_step_logConcave_of_powerConcave (m : ℕ) (hm : 2 ≤ m)
    (hpc : BinaryResearch.PowerConcave (((2 * m + 1 : ℕ) : ℤ)) (numB (2 * m + 2))) :
    BinaryResearch.CoeffLogConcave (numB (2 * m + 2)) := by
  exact coeffLogConcave_of_powerConcave _ _ (2 * BinaryResearch.center (2 * m + 2))
    (by omega) (BinaryResearch.numB_shape (2 * m + 2) (by omega))
    (BinaryResearch.numB_coeff_pos (2 * m + 2) (by omega) 0 (by omega)) hpc

end Swarm.BBFM7.RecurrenceAlgebra

#print axioms Swarm.BBFM7.RecurrenceAlgebra.coeffLogConcave_add_of_cross
#print axioms Swarm.BBFM7.RecurrenceAlgebra.powerConcave_add_of_cross
#print axioms Swarm.BBFM7.RecurrenceAlgebra.numB_even_step_logConcave
