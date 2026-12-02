import Swarm.Contributions.BBFM7PackedCentralSource
import Swarm.Contributions.BBFM7CentralUnconditionalCurvature

/-!
Exact source-linked reference checker for the actual CoarseEnvelope curvature
field. This makes the accepted integer comparisons directly usable by #345,
without an externally supplied coefficient array or an assumed normalization.
The reference checker is deliberately not claimed to be fast enough for full
kernel replay: a rounded/packed implementation may replace it by proving the
same output contract.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.TiltedUniformLoss
open scoped BigOperators

namespace Swarm.BBFM7.CentralSourceEnvelope

open Swarm.BBFM7.PackedCentralSource



/-- A source-generated signed integer checker; denominator 4096 and
curvature units 2^-60 are exactly those of the accepted witness lists. -/
def referenceCheck (a d n B R2 xi : ℕ) : Bool :=
  prefixCheck a d n 4096 (2^60) (B : ℤ) (R2 : ℤ) (xi : ℤ)

noncomputable section

/-- The finite integer checker proves precisely the real, unnormalized
polynomial inequality needed in the `henv` field of #345. -/
theorem referenceCheck_sound (a d n B R2 xi : ℕ)
    (hc : referenceCheck a d n B R2 xi = true) (j : ℤ) :
    let A := tiltedPoly (prefixNumerator (a+d) a) ((n : ℝ)/4096)
    polyMass A * ((B : ℝ)/2^60) * ((R2 : ℝ)-((j : ℝ)-(xi : ℝ))^2) ≤
      second (coeffZ A) j := by
  intro A
  let D := prefixDegree a d
  let w := Swarm.BBFM7.CentralExactCertificate.tiltWeight (packedCoeff a d) D n 4096
  have hc' : Swarm.BBFM7.CentralExactCertificate.checkWeights D w (2^60) (B : ℤ) (R2 : ℤ) (xi : ℤ) = true := hc
  have hsupp (i : ℕ) (hi : D < i) : A.coeff i = 0 := by
    dsimp [A]
    rw [tiltedPoly_coeff,
      PackedCentralSource.prefix_support (a+d) a i (by omega)
        (by simpa [D, prefixDegree] using hi)]
    simp
  have hcast (i : ℕ) : (packedCoeff a d i : ℝ) =
      ((prefixNumerator (a+d) a).coeff i : ℝ) := by
    exact_mod_cast packedCoeff_eq a d i
  have hw (i : ℤ) : (w i : ℝ) = (4096 : ℝ)^D * coeffZ A i := by
    by_cases hi : 0 ≤ i
    · by_cases hid : i.toNat ≤ D
      · have h := Swarm.BBFM7.CentralExactCertificate.tiltWeight_at (packedCoeff a d) D n 4096 i.toNat hid (by decide)
        rw [Int.toNat_of_nonneg hi] at h
        simpa [w, A, coeffZ, hi, tiltedPoly_coeff, hcast] using h
      · have hD : (D : ℤ) < i := by omega
        have h := Swarm.BBFM7.CentralExactCertificate.tiltWeight_zero (packedCoeff a d) D n 4096 i (Or.inr hD)
        change (Swarm.BBFM7.CentralExactCertificate.tiltWeight (packedCoeff a d) D n 4096 i : ℝ) = _
        rw [h, coeffZ, ite_eq_left hi, hsupp i.toNat (by omega)]
        simp
    · have h := Swarm.BBFM7.CentralExactCertificate.tiltWeight_zero (packedCoeff a d) D n 4096 i (Or.inl (by omega))
      change (Swarm.BBFM7.CentralExactCertificate.tiltWeight (packedCoeff a d) D n 4096 i : ℝ) = _
      rw [h, coeffZ, ite_eq_right hi]
      simp
  have hsum : (∑ i ∈ Finset.range (D+1), A.coeff i) = polyMass A := by
    unfold polyMass
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [one_pow, mul_one]
    symm
    apply Finset.sum_subset
    · intro i hi
      apply Finset.mem_range.mpr
      by_contra! h
      exact (Polynomial.mem_support_iff.mp hi) (hsupp i (by omega))
    · intro i _ hi
      exact Polynomial.notMem_support_iff.mp hi
  have hm : (Swarm.BBFM7.CentralExactCertificate.mass D w : ℝ) = (4096 : ℝ)^D * polyMass A := by
    unfold Swarm.BBFM7.CentralExactCertificate.mass
    push_cast
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw]
    simp [coeffZ]
  have hI := Swarm.BBFM7.CentralExactCertificate.check_global D w (2^60) (B : ℤ) (R2 : ℤ) (xi : ℤ)
    (Swarm.BBFM7.CentralExactCertificate.tiltWeight_nonneg (packedCoeff a d) D n 4096)
    (Swarm.BBFM7.CentralExactCertificate.tiltWeight_zero (packedCoeff a d) D n 4096) hc' j
  unfold Swarm.BBFM7.CentralExactCertificate.delta at hI
  have hR : (B : ℝ) * ((R2 : ℝ)-((j : ℝ)-(xi : ℝ))^2) *
      (Swarm.BBFM7.CentralExactCertificate.mass D w : ℝ) ≤
      (2 : ℝ)^60 * (2*(w j : ℝ)-(w (j-1) : ℝ)-(w (j+1) : ℝ)) := by
    exact_mod_cast hI
  rw [hm, hw j, hw (j-1), hw (j+1)] at hR
  have hscale : 0 < (4096 : ℝ)^D * (2 : ℝ)^60 := by positivity
  apply (mul_le_mul_iff_of_pos_left hscale).mp
  unfold second
  have hL : (4096:ℝ)^D*(2:ℝ)^60*
        (polyMass A*((B:ℝ)/(2:ℝ)^60)*((R2:ℝ)-((j:ℝ)-(xi:ℝ))^2)) =
      (B:ℝ)*((R2:ℝ)-((j:ℝ)-(xi:ℝ))^2)*((4096:ℝ)^D*polyMass A) := by ring
  have hRrhs : (4096:ℝ)^D*(2:ℝ)^60*
        (2*coeffZ A j-coeffZ A (j-1)-coeffZ A (j+1)) =
      (2:ℝ)^60*(2*((4096:ℝ)^D*coeffZ A j)-(4096:ℝ)^D*coeffZ A (j-1)-
        (4096:ℝ)^D*coeffZ A (j+1)) := by ring
  rw [hL,hRrhs]
  exact hR

end

#print axioms referenceCheck_sound

end Swarm.BBFM7.CentralSourceEnvelope
