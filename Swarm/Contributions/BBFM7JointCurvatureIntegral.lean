import Swarm.Contributions.BBFM7JointSourceFourier
import Swarm.Contributions.BBFM7ExactFourierInversion

/-! Signed curvature transport for the exact joint law.
The expectation here is exactly the one in AggregateLoss, not a
modulus-reweighted expectation or an independently generated lag law. -/
open Polynomial Finset BinaryResearch MeasureTheory
open scoped BigOperators Interval

namespace Swarm.BBFM7.SourcePathKernel.JointFourier
open JointMoments JointMoments.AggregateLoss
noncomputable section

def centeredPoint (z theta : ℝ) : ℂ :=
  (z : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)

def centerFactor (k : ℕ) (theta : ℝ) : ℂ :=
  Complex.exp (-(k : ℂ) * (theta : ℂ) * Complex.I)

def jointPhase (d m : ℕ) (z : ℝ) (k : ℕ) (theta : ℝ) : ℝ :=
  jointExpect d m m 0 z (fun l =>
    (centerFactor k theta * charProduct d m z (centeredPoint z theta) l).re)

lemma source_mass_eq (m : ℕ) (z : ℝ) :
    ExactFourier.mass (numB (2*m)) z = mass z (numB (2*m)) := by
  unfold ExactFourier.mass mass
  rfl

private lemma evalC_apply (t : ℂ) (P : ℤ[X]) :
    evalC t P = P.eval₂ (Int.castRingHom ℂ) t := rfl

private lemma re_div_mul_eq (c w : ℂ) (x : ℝ) :
    (c*w).re/x = ((((x:ℂ)⁻¹)*c)*w).re := by
  rw [← Complex.div_ofReal_re]
  apply congrArg Complex.re
  calc
    c*w/(x:ℂ) = (c*w)*((x:ℂ)⁻¹) := by rw [div_eq_mul_inv]
    _ = ((x:ℂ)⁻¹)*(c*w) := mul_comm _ _
    _ = (((x:ℂ)⁻¹)*c)*w := (mul_assoc _ _ _).symm

theorem jointPhase_eq (d m : ℕ) (hm : m < 2^d) (z : ℝ) (hz : 0 ≤ z)
    (k : ℕ) (theta : ℝ) :
    jointPhase d m z k theta =
      ExactFourier.phase (numB (2*m)) z k theta := by
  rw [jointPhase, source_joint_eval d m hm z hz, ExactFourier.phase_eval,
    source_mass_eq]
  unfold centerFactor centeredPoint
  rw [evalC_apply]
  exact re_div_mul_eq
    (Complex.exp (-(k : ℂ) * (theta : ℂ) * Complex.I))
    ((numB (2*m)).eval₂ (Int.castRingHom ℂ)
      ((z : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)))
    (mass z (numB (2*m)))

/-- Exact signed lattice second difference, including the first
internal coefficient. No asymptotic or numerical inversion. -/
theorem joint_curvature_integral (d m : ℕ) (hm : m < 2^d)
    (z : ℝ) (hz : 0 ≤ z) (k : ℕ) (hk : 1 ≤ k) :
    (∫ theta in (0:ℝ)..Real.pi,
      2*(1-Real.cos theta)*jointPhase d m z k theta) =
      Real.pi*(2*ExactFourier.weight (numB (2*m)) z k -
        ExactFourier.weight (numB (2*m)) z (k-1) -
        ExactFourier.weight (numB (2*m)) z (k+1)) := by
  simp_rw [jointPhase_eq d m hm z hz k]
  exact ExactFourier.curve_integral _ z k hk

/-- For the direct-source route, sign of the actual joint integral
alone suffices. There is no density or prescribed relative margin
premise, and no hypothesis on previous source rows. -/
theorem source_lc_of_joint_integral (d m : ℕ) (hm : m < 2^d)
    (z : ℝ) (hz : 0 < z) (k : ℕ) (hk : 1 ≤ k)
    (h : 0 ≤ ∫ theta in (0:ℝ)..Real.pi,
      2*(1-Real.cos theta)*jointPhase d m z k theta) :
    (numB (2*m)).coeff (k-1) * (numB (2*m)).coeff (k+1) ≤
      (numB (2*m)).coeff k ^ 2 := by
  let P := numB (2*m)
  have hmass : 0 < ExactFourier.mass P z := by
    change 0 < ExactFourier.mass (numB (2*m)) z
    have hP : prefixNumerator m m = numB (2*m) := by
      rw [prefixNumerator, tailFactor_self, one_mul]
    rw [source_mass_eq, ← hP]
    exact mass_prefix_positive m m le_rfl z hz.le
  rw [joint_curvature_integral d m hm z hz.le k hk] at h
  have hD : 0 ≤ 2*ExactFourier.weight P z k -
      ExactFourier.weight P z (k-1) - ExactFourier.weight P z (k+1) :=
    (mul_nonneg_iff_of_pos_left Real.pi_pos).mp h
  have hnon (j : ℕ) : 0 ≤ ExactFourier.weight P z j :=
    ExactFourier.weight_nonneg P z hz hmass (numB_nonneg _) j
  have hsum := mul_nonneg hD
    (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hnon k))
      (add_nonneg (hnon (k-1)) (hnon (k+1))))
  have ht : ExactFourier.weight P z (k-1)*ExactFourier.weight P z (k+1) ≤
      ExactFourier.weight P z k ^ 2 := by
    nlinarith only [hsum, sq_nonneg (ExactFourier.weight P z (k-1) -
      ExactFourier.weight P z (k+1))]
  let c := z^(k-1) / ExactFourier.mass P z
  have hc : 0 < c := div_pos (pow_pos hz _) hmass
  have hp : z^k = z^(k-1)*z := by
    conv_lhs => rw [show k = k-1+1 by omega, pow_succ]
  have hp' : z^(k+1) = z^(k-1)*z^2 := by rw [pow_succ, hp, pow_two]; ring
  have hl : ExactFourier.weight P z (k-1) = (P.coeff (k-1):ℝ)*c := by
    unfold ExactFourier.weight c
    ring
  have hmid : ExactFourier.weight P z k = (P.coeff k:ℝ)*c*z := by
    unfold ExactFourier.weight c
    rw [hp]
    ring
  have hr : ExactFourier.weight P z (k+1) = (P.coeff (k+1):ℝ)*c*z^2 := by
    unfold ExactFourier.weight c
    rw [hp']
    ring
  rw [hl,hmid,hr] at ht
  have hc2 : 0 < (c*z)^2 := pow_pos (mul_pos hc hz) 2
  have he : (c*z)^2*((P.coeff (k-1):ℝ)*(P.coeff (k+1):ℝ)) ≤
      (c*z)^2*(P.coeff k:ℝ)^2 := by nlinarith only [ht]
  have hh := le_of_mul_le_mul_left he hc2
  exact_mod_cast hh

end
end Swarm.BBFM7.SourcePathKernel.JointFourier
