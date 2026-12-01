import Swarm.Contributions.BBFM7AggregateLoss

/-! A supporting line for the exact signed shifted-Gaussian curvature
that is strictly sharper than the zero-shift tangent. It needs neither
calculus nor any independence of the actual lag coordinates. -/

namespace Swarm.BBFM7.SourcePathKernel.JointGaussianTangent
open JointMoments JointMoments.AggregateLoss
noncomputable section

def intercept (t : ℝ) : ℝ := 1+t/2-t^2/2

def slopeCost (t : ℝ) : ℝ := (3-t)/2

/-- Global supporting line for (1-x) exp(-x/2), with t in [0,1].
On x <= 1 use exp(y) >= 1+y; on x > 1 use exp(y) <= 1.
The two remaining differences are nonnegative quadratic products. -/
theorem tangent_lower (x t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-t/2)*(intercept t-slopeCost t*x) ≤
      (1-x)*Real.exp (-x/2) := by
  have hi : intercept t-slopeCost t*x ≤
      (1-x)*Real.exp ((t-x)/2) := by
    by_cases hx : x ≤ 1
    · have _ht_nonneg := ht0
      have he := Real.add_one_le_exp ((t-x)/2)
      have hm := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hx)
      unfold intercept slopeCost
      nlinarith only [hm, sq_nonneg (x-t)]
    · have hxt : t ≤ x := ht1.trans (le_of_lt (lt_of_not_ge hx))
      have he : Real.exp ((t-x)/2) ≤ 1 := by
        simpa only [Real.exp_zero] using
          (Real.exp_le_exp.mpr (show (t-x)/2 ≤ 0 by linarith))
      have hm := mul_le_mul_of_nonpos_left he (show 1-x ≤ 0 by linarith)
      have hprod := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hxt)
      unfold intercept slopeCost
      nlinarith only [hm,hprod]
  have he : (1-x)*Real.exp (-x/2) =
      Real.exp (-t/2)*((1-x)*Real.exp ((t-x)/2)) := by
    rw [show -x/2 = -t/2+(t-x)/2 by ring, Real.exp_add]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le

lemma intercept_nonneg (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ intercept t := by
  unfold intercept
  nlinarith only [mul_nonneg ht0 (sub_nonneg.mpr ht1)]

lemma slopeCost_nonneg (t : ℝ) (ht : t ≤ 1) :
    0 ≤ slopeCost t := by
  unfold slopeCost
  linarith

/-- The sharper integrated Gaussian payoff is transported directly
through the actual recursive conditional source law. H and T are
bounds on the two actual moments, not expectations under an
independent surrogate. -/
theorem actual_joint_tangent_budget (d m a b : ℕ) (ha : a ≤ m)
    (z : ℝ) (hz : 0 ≤ z) (v x : (ℕ → ℕ) → ℝ)
    (t H T : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hv : ∀ l, 0 ≤ v l)
    (hH : H ≤ jointExpect d m a b z v)
    (hT : jointExpect d m a b z (fun l => v l*x l) ≤ T) :
    Real.exp (-t/2)*(intercept t*H-slopeCost t*T) ≤
      jointExpect d m a b z
        (fun l => v l*((1-x l)*Real.exp (-x l/2))) := by
  have hh := joint_mono d m a b ha z hz
    (fun l => Real.exp (-t/2)*(intercept t*v l-slopeCost t*(v l*x l)))
    (fun l => v l*((1-x l)*Real.exp (-x l/2)))
    (fun l => by
      have hp := mul_le_mul_of_nonneg_left (tangent_lower (x l) t ht0 ht1) (hv l)
      calc
        Real.exp (-t/2)*(intercept t*v l-slopeCost t*(v l*x l))
          = v l*(Real.exp (-t/2)*(intercept t-slopeCost t*x l)) := by ring
        _ ≤ _ := hp)
  rw [joint_scale d m a b ha z hz] at hh
  have he : (fun l => intercept t*v l-slopeCost t*(v l*x l)) =
      (fun l => intercept t*v l+(-slopeCost t)*(v l*x l)+0) := by
    funext l
    ring
  rw [he, joint_linear d m a b ha z hz] at hh
  have h1 := mul_le_mul_of_nonneg_left hH (intercept_nonneg t ht0 ht1)
  have h2 := mul_le_mul_of_nonneg_left hT (slopeCost_nonneg t ht1)
  have h3 : intercept t*H-slopeCost t*T ≤
      intercept t*jointExpect d m a b z v +
        (-slopeCost t)*jointExpect d m a b z (fun l => v l*x l)+0 := by
    linarith only [h1,h2]
  exact (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans hh

end
end Swarm.BBFM7.SourcePathKernel.JointGaussianTangent
