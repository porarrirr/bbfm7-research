import Mathlib.Tactic
import BBFM.Binary.Results

/-! Scalar and finite-sum core of the two-step lower-curvature
transport estimate. See research/BBFM7/notes/lower-curvature-energy.md.
This is not a terminal result. -/

open Finset

namespace Swarm.BBFM7.LowerCurvatureEnergy

def leftWeight (_N t : ℝ) : ℝ := t*(t-1)
def rightWeight (N t : ℝ) : ℝ := (N-t)*(N-t-1)

theorem two_bit_minor_identity (N x y : ℝ) :
    leftWeight N x*rightWeight N y-rightWeight N x*leftWeight N y =
      (N-1)*(x-y)*(N*(x+y-1)-2*x*y) := by
  unfold leftWeight rightWeight
  ring

theorem two_bit_minor_upper (N x y : ℝ) (hN : 1 ≤ N)
    (hx : x ≤ N) (hy : 0 ≤ y) (hxy : y ≤ x) :
    leftWeight N x*rightWeight N y-rightWeight N x*leftWeight N y ≤
      N*(N-1)^2*(x-y) := by
  have h₂ := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (hxy.trans hx))
  have h₃ := mul_nonneg (hy.trans hxy) hy
  have hbr : N*(x+y-1)-2*x*y ≤ N*(N-1) := by nlinarith only [h₂,h₃]
  rw [two_bit_minor_identity]
  calc
    _ ≤ (N-1)*(x-y)*(N*(N-1)) :=
      mul_le_mul_of_nonneg_left hbr (mul_nonneg (by linarith) (sub_nonneg.mpr hxy))
    _ = _ := by ring

/-- Uniform lower bound on either mask weight away from its vanishing end. -/
theorem one_third_weight (N t : ℝ) (hN : 12 ≤ N) (ht : N ≤ 3*t) :
    N*(N-1) ≤ 12*leftWeight N t := by
  have ha : N/3 ≤ t := by linarith
  have hb : N/4 ≤ t-1 := by linarith
  have h := mul_le_mul ha hb (by linarith : 0≤N/4) (by linarith : 0≤t)
  unfold leftWeight
  nlinarith only [h,hN]

/-- The two-bit determinant is bounded in the interior where the two
retained binomial coefficients each pay for one third of the range. -/
theorem near_left_pair (N x y Kx Ky Jx Jy Mx My : ℝ)
    (hN : 12≤N) (hx : x≤N) (hy : 0≤y) (hxy : y≤x)
    (hthird : N≤3*y)
    (hKx : 0≤Kx) (_hKy : 0≤Ky) (hMx : 0≤Mx) (hMy : 0≤My)
    (h1 : N*(N-1)*Kx=leftWeight N x*Mx)
    (h2 : N*(N-1)*Ky=leftWeight N y*My)
    (h3 : N*(N-1)*Jx=rightWeight N x*Mx)
    (h4 : N*(N-1)*Jy=rightWeight N y*My) :
    N*(Kx*Jy-Jx*Ky) ≤ 144*(x-y)*Kx*Ky := by
  have hden : 0<N*(N-1) := mul_pos (by linarith) (by linarith)
  have hMxK : Mx≤12*Kx := by
    apply (mul_le_mul_iff_right₀ hden).mp
    have h := mul_le_mul_of_nonneg_right (one_third_weight N x hN (by linarith)) hMx
    nlinarith only [h,h1]
  have hMyK : My≤12*Ky := by
    apply (mul_le_mul_iff_right₀ hden).mp
    have h := mul_le_mul_of_nonneg_right (one_third_weight N y hN hthird) hMy
    nlinarith only [h,h2]
  have hid : (N*(N-1))^2*(Kx*Jy-Jx*Ky) =
      (leftWeight N x*rightWeight N y-rightWeight N x*leftWeight N y)*Mx*My := by
    calc
      _ = (N*(N-1)*Kx)*(N*(N-1)*Jy) -
          (N*(N-1)*Jx)*(N*(N-1)*Ky) := by ring
      _ = _ := by rw [h1,h2,h3,h4]; ring
  have hu := mul_le_mul_of_nonneg_right
    (two_bit_minor_upper N x y (by linarith) hx hy hxy) (mul_nonneg hMx hMy)
  have hv : N*(Kx*Jy-Jx*Ky) ≤ (x-y)*Mx*My := by
    have hp : 0 < (N*(N-1))^2 := by positivity
    apply (mul_le_mul_iff_right₀ hp).mp
    have hh := mul_le_mul_of_nonneg_left hu (show 0≤N by linarith)
    linear_combination hh + N*hid
  calc
    _ ≤ (x-y)*Mx*My := hv
    _ ≤ (x-y)*(12*Kx)*(12*Ky) := by
      have h := mul_le_mul hMxK hMyK hMy (by positivity : 0≤12*Kx)
      have hh := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hxy)
      nlinarith only [hh]
    _ = _ := by ring

/-- Pointwise relative ratio drops telescope multiplicatively. -/
theorem relative_drop_join (a b c : ℝ) (ha : c≤b) (hb : b≤a)
    (hc : 0<c) :
    (a/b-1)+(b/c-1) ≤ a/c-1 := by
  have hb0 : 0<b := hc.trans_le ha
  have h : 0≤(a-b)*(b-c) := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha)
  apply (mul_le_mul_iff_right₀ (mul_pos hb0 hc)).mp
  field_simp [hb0.ne',hc.ne']
  nlinarith only [h]

/-- The remote-pair term can be paid by the shorter aligned source minor. -/
theorem remote_pair_budget (N d e v M : ℝ) (hN : 12≤N)
    (hd : N<6*d) (he : 0≤e) (hv : 0≤v)
    (hm : v*e≤2*M) :
    N*(v*e) ≤ 24*(d-1)*M := by
  have hM : 0≤M := by nlinarith only [hm,mul_nonneg hv he]
  have hdist : N≤12*(d-1) := by linarith
  calc
    _ ≤ N*(2*M) := mul_le_mul_of_nonneg_left hm (by linarith)
    _ ≤ (12*(d-1))*(2*M) := mul_le_mul_of_nonneg_right hdist (by positivity)
    _ = _ := by ring

/-- The three disjoint pair classes have constants 288, 288 and 24.
The same stay mass pays each class separately; no pointwise sign
assumption on the prefix ratio is used. -/
theorem three_class_budget (N E₁ E₂ E₃ S : ℝ)
    (h₁ : N*E₁≤288*S) (h₂ : N*E₂≤288*S)
    (h₃ : N*E₃≤24*S) :
    N*(E₁+E₂+E₃)≤600*S := by nlinarith only [h₁,h₂,h₃]

/-- Normalize the raw charge by the output determinant without dividing
by any individual lower coefficient. -/
theorem curvature_energy_budget (N E S D : ℝ) (hN : 0<N)
    (hD : 0≤D) (h₁ : N*E≤600*S) (h₂ : 2*S≤(N-2)*D) :
    E≤300*D := by
  apply (mul_le_mul_iff_right₀ hN).mp
  nlinarith only [h₁,h₂,hD]

end Swarm.BBFM7.LowerCurvatureEnergy

#print axioms Swarm.BBFM7.LowerCurvatureEnergy.two_bit_minor_identity
#print axioms Swarm.BBFM7.LowerCurvatureEnergy.near_left_pair
#print axioms Swarm.BBFM7.LowerCurvatureEnergy.curvature_energy_budget
