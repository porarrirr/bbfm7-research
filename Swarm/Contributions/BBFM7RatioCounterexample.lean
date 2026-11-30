import BBFM.Binary.Results
import BBFM.Binary.Unimodality.Bases.N004
import BBFM.Binary.Unimodality.Bases.N008

open Polynomial BinaryResearch BinaryCertificate.Bases

namespace Swarm.BBFM7RatioCounterexample

/-- Exact coefficients of the smoothing recurrence summand at parameter `m = 5`.
This is data used only by kernel-checked polynomial identities below. -/
def smoothing5 : List ℕ :=
  [4, 40, 190, 580, 1308, 2388, 3768, 5340, 6890, 8136, 8932, 9376, 9628,
    9720, 9628, 9376, 8932, 8136, 6890, 5340, 3768, 2388, 1308, 580, 190, 40, 4]

lemma jump4_eq : jump 4 = 1 + X ^ 2 := by
  rw [jump_geometric, show jumpLength 4 = 2 by decide +kernel]
  norm_num [Finset.sum_range_succ]

/-- Exact polynomial form of `(1+X)^10 numB(5)(X^2)`. -/
theorem smoothing5_eq :
    (1 + X) ^ 10 * (numB 5).comp (X ^ 2) = BinaryCertificate.listPoly smoothing5 := by
  rw [show numB 5 = numB 4 by exact numB_odd 2, ← numerator004]
  norm_num [BinaryCertificate.listPoly, p004, smoothing5, Polynomial.comp]
  ring

lemma geometric5_coeff8 : (jump 4 * numB 8).coeff 8 = 3976 := by
  rw [jump4_eq, ← numerator008, add_mul, one_mul, coeff_add, coeff_X_pow_mul']
  rw [BinaryCertificate.listPoly_coeff, BinaryCertificate.listPoly_coeff]
  norm_num [p008]

lemma geometric5_coeff9 : (jump 4 * numB 8).coeff 9 = 4586 := by
  rw [jump4_eq, ← numerator008, add_mul, one_mul, coeff_add, coeff_X_pow_mul']
  rw [BinaryCertificate.listPoly_coeff, BinaryCertificate.listPoly_coeff]
  norm_num [p008]

lemma geometric5_coeff10 : (jump 4 * numB 8).coeff 10 = 5054 := by
  rw [jump4_eq, ← numerator008, add_mul, one_mul, coeff_add, coeff_X_pow_mul']
  rw [BinaryCertificate.listPoly_coeff, BinaryCertificate.listPoly_coeff]
  norm_num [p008]

lemma smoothing5_coeff9 :
    ((1 + X) ^ 10 * (numB 5).comp (X ^ 2)).coeff 9 = 8136 := by
  rw [smoothing5_eq, BinaryCertificate.listPoly_coeff]
  norm_num [smoothing5]

lemma smoothing5_coeff10 :
    ((1 + X) ^ 10 * (numB 5).comp (X ^ 2)).coeff 10 = 8932 := by
  rw [smoothing5_eq, BinaryCertificate.listPoly_coeff]
  norm_num [smoothing5]

/-- Certified obstruction to proving weak synchronization by monotone ratios of
the two recurrence summands.  At parameter `m = 5` and index `k = 9`, the
geometric summand jumps across the smoothing summand rather than remaining on
one side of it. -/
theorem recurrence_summand_ratio_not_monotone_at_m5 :
    (jump 4 * numB 8).coeff 10 *
        ((1 + X) ^ 10 * (numB 5).comp (X ^ 2)).coeff 9 >
      (jump 4 * numB 8).coeff 9 *
        ((1 + X) ^ 10 * (numB 5).comp (X ^ 2)).coeff 10 := by
  rw [geometric5_coeff10, geometric5_coeff9, smoothing5_coeff9, smoothing5_coeff10]
  norm_num

end Swarm.BBFM7RatioCounterexample

#print axioms Swarm.BBFM7RatioCounterexample.recurrence_summand_ratio_not_monotone_at_m5
