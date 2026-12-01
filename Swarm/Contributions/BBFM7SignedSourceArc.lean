import Swarm.Contributions.BBFM7ExactFourierInversion
import Swarm.Contributions.BBFM7RetainedBernoulli

/-! Signed low-arc transport for the actual tilted polynomial. A lower
bound on the phase, not an absolute approximation error, suffices. -/

open MeasureTheory Polynomial
open scoped Interval

namespace Swarm.BBFM7.SignedSourceArc

noncomputable section

open ExactFourier

def lattice (lam s : ℝ) : ℝ := 2 * (1 - Real.cos (lam*s)) / lam^2

theorem lattice_bounds (lam s : ℝ) (hlam : 0 < lam) :
    0 ≤ lattice lam s ∧ lattice lam s ≤ s^2 ∧
      s^2 - lattice lam s ≤ lam^2*s^4/12 := by
  have hsq : 0 < lam^2 := by positivity
  have he : lattice lam s * lam^2 = 2 * (1 - Real.cos (lam*s)) := by
    unfold lattice
    exact div_mul_cancel₀ _ hsq.ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold lattice
    exact div_nonneg (by linarith [Real.cos_le_one (lam*s)]) hsq.le
  · apply le_of_mul_le_mul_right _ hsq
    have h := Real.one_sub_sq_div_two_le_cos (x := lam*s)
    nlinarith only [he, h]
  · apply le_of_mul_le_mul_right _ hsq
    have h := RetainedFourier.cos_fourth_upper (lam*s)
    nlinarith only [he, h]

/-- A one-sided phase comparison can be multiplied by the nonnegative
lattice multiplier even when the reference phase is negative. -/
theorem curve_lower (P : ℤ[X]) (z lam s G E : ℝ) (k : ℕ)
    (hlam : 0 < lam) (hE : 0 ≤ E)
    (hphase : G-E ≤ phase P z k (lam*s)) :
    s^2*G - s^2*E - (lam^2*s^4/12)*|G| ≤
      curve P z k (lam*s)/lam^2 := by
  obtain ⟨hM, hMsq, hdef⟩ := lattice_bounds lam s hlam
  have h1 := mul_le_mul_of_nonneg_left hphase hM
  have h2 := mul_le_mul_of_nonneg_right hMsq hE
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self G) (sub_nonneg.mpr hMsq)
  have h4 := mul_le_mul_of_nonneg_right hdef (abs_nonneg G)
  have he : curve P z k (lam*s)/lam^2 =
      lattice lam s * phase P z k (lam*s) := by
    unfold lattice curve
    ring
  rw [he]
  nlinarith only [h1, h2, h3, h4]

def lowIntegrand (lam : ℝ) (G E : ℝ → ℝ) (s : ℝ) : ℝ :=
  s^2*G s - s^2*E s - (lam^2*s^4/12)*|G s|

/-- Combine the true finite low arc and a signed bound on the actual
remaining lattice arc, then use exact finite polynomial inversion.
This does not assume absolute phase error or a Gaussian tail identity. -/
theorem source_arc_lower (P : ℤ[X]) (z lam a T : ℝ) (k : ℕ)
    (G E : ℝ → ℝ) (hk : 1 ≤ k) (hlam : 0 < lam) (ha : 0 ≤ a)
    (hG : Continuous G) (hE : Continuous E)
    (he : ∀ s ∈ Set.Icc (0 : ℝ) a, 0 ≤ E s)
    (hp : ∀ s ∈ Set.Icc (0 : ℝ) a, G s-E s ≤ phase P z k (lam*s))
    (ht : -T ≤ ∫ s in a..Real.pi/lam, curve P z k (lam*s)/lam^2) :
    lam^3 * ((∫ s in (0 : ℝ)..a, lowIntegrand lam G E s)-T) ≤
      Real.pi * (2*weight P z k - weight P z (k-1) - weight P z (k+1)) := by
  have hL : Continuous (lowIntegrand lam G E) := by
    unfold lowIntegrand
    fun_prop
  have hF : Continuous (fun s : ℝ => curve P z k (lam*s)/lam^2) :=
    ((curve_continuous P z k).comp (continuous_const.mul continuous_id)).div_const _
  have hlow := intervalIntegral.integral_mono_on ha
    (hL.intervalIntegrable (μ := volume) 0 a)
    (hF.intervalIntegrable (μ := volume) 0 a)
    (fun s hs => curve_lower P z lam s (G s) (E s) k hlam (he s hs) (hp s hs))
  have hsum := add_le_add hlow ht
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) 0 a)
    (hF.intervalIntegrable (μ := volume) a (Real.pi/lam))] at hsum
  have hsum' : ((∫ s in (0 : ℝ)..a, lowIntegrand lam G E s)-T) ≤
      ∫ s in (0 : ℝ)..Real.pi/lam, curve P z k (lam*s)/lam^2 := by
    linarith only [hsum]
  have h := mul_le_mul_of_nonneg_left hsum' (pow_nonneg hlam.le 3)
  rwa [scaled_curve_integral P z lam k hk hlam] at h

end
end Swarm.BBFM7.SignedSourceArc
