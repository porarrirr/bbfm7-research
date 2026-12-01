import Swarm.Contributions.BBFM7RecoveredRootReserve

/-! Continuous transport of the recovered reserve to the three
low-arc scalar rows. The proof is on the literal floor capacities,
uniform in the unbounded count and all dyadic depths. -/

namespace Swarm.BBFM7.RecoveredReserve

open RetainedFourier
open SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier
open SourcePathKernel.JointFourier.CenteredBits

noncomputable section

def lowRatio (l Z : ℝ) (w : ℕ) : ℝ :=
  l^(w-1)/(1+Z^w)^2

lemma lowRatio_nn (l Z : ℝ) (w : ℕ) (hl : 0 ≤ l) :
    0 ≤ lowRatio l Z w := by
  unfold lowRatio
  positivity

lemma ratio_lower (l z Z : ℝ) (w : ℕ) (hw : 0 < w)
    (hl : 0 ≤ l) (hlz : l ≤ z) (hzZ : z ≤ Z) :
    z*lowRatio l Z w ≤ v (z^w) := by
  have hz := hl.trans hlz
  have hn := pow_le_pow_left₀ hl hlz (w-1)
  have hd := pow_le_pow_left₀ hz hzZ w
  have hd' := pow_le_pow_left₀ (show 0 ≤ 1+z^w by positivity)
    (show 1+z^w ≤ 1+Z^w by linarith) 2
  have hpos : 0 < (1+z^w)^2 := by positivity
  have he : z*z^(w-1)=z^w := by
    conv_rhs => rw [show w=w-1+1 by omega,pow_succ]
    ring
  have hquot := (div_le_div_of_nonneg_right hn (show 0 ≤ (1+Z^w)^2 by positivity)).trans
    (div_le_div_of_nonneg_left (pow_nonneg hz _) hpos hd')
  calc
    z*lowRatio l Z w ≤ z*(z^(w-1)/(1+z^w)^2) :=
      mul_le_mul_of_nonneg_left hquot hz
    _ = v (z^w) := by
      rw [v_eq _ (pow_nonneg hz _),← mul_div_assoc,he]

lemma floor2048 (m w : ℕ) (hm : 2048 ≤ m) (hw : 0 < w) :
    (m:ℝ)*(1-(w:ℝ)/2048) ≤ ((m/w:ℕ):ℝ)*(w:ℝ) := by
  have hmod := Nat.mod_lt m hw
  have hdiv := Nat.mod_add_div m w
  have hmod' : ((m%w:ℕ):ℝ) < (w:ℝ) := by exact_mod_cast hmod
  have hdiv' : ((m%w:ℕ):ℝ)+(w:ℝ)*((m/w:ℕ):ℝ)=(m:ℝ) := by
    exact_mod_cast hdiv
  have hm' : (2048:ℝ) ≤ m := by exact_mod_cast hm
  have hmul := mul_le_mul_of_nonneg_right hm' (show 0 ≤ (w:ℝ)/2048 by positivity)
  nlinarith only [hmod',hdiv',hmul]

lemma cost_quadratic (z t T : ℝ) (hz : 0 ≤ z)
    (ht : 0 ≤ t) (hT : t ≤ T) :
    v z*(t^2/2)*(1-T^2/12) ≤ cost z t := by
  have hsq := pow_le_pow_left₀ ht hT 2
  have hfour := mul_le_mul_of_nonneg_right hsq (sq_nonneg t)
  have hc := cos_fourth_upper t
  have hineq : t^2/2*(1-T^2/12) ≤ 1-Real.cos t := by
    nlinarith only [hfour,hc]
  unfold cost
  have h := mul_le_mul_of_nonneg_left hineq (v_nn z hz)
  linarith only [h,show v z*(t^2/2)*(1-T^2/12)=v z*(t^2/2*(1-T^2/12)) by ring]

/-- Exact continuous coefficient for the root plus the two first child
groups. In the notation of #462 it bounds G/2, with no branch minimum.
The tail, including aliased frequencies, is nonnegative. -/
def g (l Z : ℝ) : ℝ :=
  lowRatio l Z 1*(1-(1/4:ℝ)^2/12) +
    4*(1-2/2048:ℝ)*lowRatio l Z 4*(1-1/12) +
    8*(1-4/2048:ℝ)*lowRatio l Z 8*(1-4/12)

lemma first_three_reserve (d m : ℕ) (z theta : ℝ) (_hz : 0 ≤ z) :
    2*(m:ℝ)*cost z theta+
      ((m/2:ℕ):ℝ)*cost (z^4) (4*theta)+
      ((m/4:ℕ):ℝ)*cost (z^8) (8*theta) ≤
      reserve (d+2) m z theta := by
  unfold reserve
  rw [show d+2=(d+1)+1 by omega,mergedReserve,mergedReserve]
  rw [show (z^2)^2=z^4 by ring,show (z^4)^2=z^8 by ring,
    show 2*(2*theta)=4*theta by ring,show 2*(4*theta)=8*theta by ring,
    show m/2/2=m/4 by omega]
  have htail' : 0 ≤ mergedReserve d (m/4/2) (z^8) (8*theta) := by
    apply mergedReserve_nn
    positivity
  linarith only [htail']

/-- This is the actual G lower bound, not a check at sampled z or m.
The count can be arbitrarily large and the depth need not be bounded. -/
theorem continuous_recovered_reserve (d m : ℕ) (l z Z theta : ℝ)
    (hm : 2048 ≤ m) (hl : 0 ≤ l) (hlz : l ≤ z) (hzZ : z ≤ Z)
    (ht : 0 ≤ theta) (ha : theta ≤ 1/4) :
    ((m:ℝ)*z)*g l Z*theta^2 ≤ reserve (d+2) m z theta := by
  have hz := hl.trans hlz
  have h0 := ratio_lower l z Z 1 (by decide) hl hlz hzZ
  rw [pow_one] at h0
  have h4 := ratio_lower l z Z 4 (by decide) hl hlz hzZ
  have h8 := ratio_lower l z Z 8 (by decide) hl hlz hzZ
  have c0 := cost_quadratic z theta (1/4) hz ht ha
  have c4 := cost_quadratic (z^4) (4*theta) 1 (pow_nonneg hz _)
    (by positivity) (by linarith)
  have c8 := cost_quadratic (z^8) (8*theta) 2 (pow_nonneg hz _)
    (by positivity) (by linarith)
  have f2 := floor2048 m 2 hm (by decide)
  have f4 := floor2048 m 4 hm (by decide)
  have hr0 := mul_le_mul_of_nonneg_right h0
    (show 0 ≤ (theta^2/2)*(1-(1/4:ℝ)^2/12) from
      mul_nonneg (by positivity) (by norm_num))
  have hr4 := mul_le_mul_of_nonneg_right h4
    (show 0 ≤ ((4*theta)^2/2)*(1-1^2/12:ℝ) from
      mul_nonneg (by positivity) (by norm_num))
  have hr8 := mul_le_mul_of_nonneg_right h8
    (show 0 ≤ ((8*theta)^2/2)*(1-2^2/12:ℝ) from
      mul_nonneg (by positivity) (by norm_num))
  rw [← mul_assoc] at hr0
  rw [← mul_assoc] at hr4
  rw [← mul_assoc] at hr8
  have hA0 := mul_le_mul_of_nonneg_left ((hr0.trans (le_of_eq (by ring : v z*(theta^2/2*(1-(1/4:ℝ)^2/12)) = v z*(theta^2/2)*(1-(1/4:ℝ)^2/12)))).trans c0)
    (show 0 ≤ 2*(m:ℝ) by positivity)
  have hA4 := mul_le_mul_of_nonneg_left ((hr4.trans (le_of_eq (by ring : v (z^4)*((4*theta)^2/2*(1-1^2/12:ℝ)) = v (z^4)*((4*theta)^2/2)*(1-1^2/12:ℝ)))).trans c4)
    (show 0 ≤ ((m/2:ℕ):ℝ) by positivity)
  have hA8 := mul_le_mul_of_nonneg_left ((hr8.trans (le_of_eq (by ring : v (z^8)*((8*theta)^2/2*(1-2^2/12:ℝ)) = v (z^8)*((8*theta)^2/2)*(1-2^2/12:ℝ)))).trans c8)
    (show 0 ≤ ((m/4:ℕ):ℝ) by positivity)
  have hn4 := lowRatio_nn l Z 4 hl
  have hn8 := lowRatio_nn l Z 8 hl
  have hB4 := mul_le_mul_of_nonneg_right f2
    (show 0 ≤ 4*z*lowRatio l Z 4*(1-1/12:ℝ)*theta^2 from
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hz) hn4)
        (by norm_num)) (sq_nonneg _))
  have hB8 := mul_le_mul_of_nonneg_right f4
    (show 0 ≤ 8*z*lowRatio l Z 8*(1-4/12:ℝ)*theta^2 from
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hz) hn8)
        (by norm_num)) (sq_nonneg _))
  have hsum := first_three_reserve d m z theta hz
  unfold g
  nlinarith only [hA0,hA4,hA8,hB4,hB8,hsum]

/-- The final pointwise analytic envelope in the continuous cell,
ready to multiply by the literal signed loss and take jointExpect.
No variance reserve or reweighting hypothesis remains. -/
theorem literal_cell_envelope (d m : ℕ) (l z Z theta : ℝ) (lag : ℕ → ℕ)
    (hm : 2048 ≤ m) (hl : 0 ≤ l) (hlz : l ≤ z) (hzZ : z ≤ Z)
    (hz' : z ≤ 1/3) (ht : 0 ≤ theta) (ha : theta ≤ 1/4)
    (hcap : CapOK (d+3) m lag) :
    ‖charProduct (d+3) m z (centeredPoint z theta) lag‖ ≤
      Real.exp (-((m:ℝ)*z)*g l Z*theta^2)*q z^(lag 0) := by
  have hz := hl.trans hlz
  have h := literal_improved_q_envelope (d+2) m z theta lag hz hz' hcap ht ha
  have hG := continuous_recovered_reserve d m l z Z theta hm hl hlz hzZ ht ha
  have hq := (q_comparison z hz hz').1
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
  apply Real.exp_le_exp.mpr
  linarith only [hG]

end
end Swarm.BBFM7.RecoveredReserve

#print axioms Swarm.BBFM7.RecoveredReserve.continuous_recovered_reserve
#print axioms Swarm.BBFM7.RecoveredReserve.literal_cell_envelope
