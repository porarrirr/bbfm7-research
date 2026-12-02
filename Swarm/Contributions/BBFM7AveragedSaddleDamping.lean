import BBFM.Binary.Results
import Mathlib.Tactic

/-!
Scalar ingredients for the average-damping / signed-phase saddle argument.
The source-level Fourier analysis and the rational interval verification
are in the companion research notes, not formalized by these lemmas.
-/

namespace Swarm.BBFM7.AveragedSaddleDamping

/-- Exact square for the improved one-sided centered-deficit budget. -/
theorem shift_tail_square (s mu z : ℝ) :
    s^2 * (z-mu)^2 - mu*(2*s-mu)*z*(z-2*s) =
      ((s-mu)*z+s*mu)^2 := by
  ring

theorem shift_tail_le (s mu z : ℝ) :
    mu*(2*s-mu)*z*(z-2*s) ≤ s^2*(z-mu)^2 := by
  have h := shift_tail_square s mu z
  nlinarith only [h, sq_nonneg ((s-mu)*z+s*mu)]

theorem shift_tail_le_one (s mu z : ℝ) (h : mu ≤ s) (hz : 0 ≤ z) :
    z*(z-2*s) ≤ (z-mu)^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hz, sq_nonneg mu]

/-- Every tail coefficient of the positive exponential power series
is paid by the second rather than the first moment of the damping loss. -/
theorem pow_tail_le_square (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    a^(n+2) ≤ a^2 := by
  have hp : a^n ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      calc
        a^n*a ≤ 1*a := mul_le_mul_of_nonneg_right ih ha
        _ ≤ 1 := by simpa using ha1
  rw [pow_add]
  calc
    a^n*a^2 ≤ 1*a^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg a)
    _ = a^2 := one_mul _

/-- The polynomial reserve in the joint variance/phase Gaussian lower
plane. The proof is uniform on the entire real interval, not sampling. -/
theorem gaussian_plane_square (b : ℝ) (hb : 79/100 ≤ b) (hb1 : b ≤ 1) :
    (max 0 (3/2-11/4*b^5))^2 ≤ 2-5*b^3+3*b^5 := by
  have hb0 : 0 ≤ b := by linarith
  have hu : 0 ≤ b-79/100 := sub_nonneg.mpr hb
  have hp2 : (79/100:ℝ)^2 ≤ b^2 := by gcongr
  have hp3 : (79/100:ℝ)^3 ≤ b^3 := by gcongr
  have hpoly : (16/5:ℝ)^2 ≤ 3*b^3+6*b^2+4*b+2 := by
    nlinarith only [hp2,hp3,hb]
  have h5 : 0 ≤ b^5-(79/100:ℝ)^5-5*(79/100:ℝ)^4*(b-79/100) := by
    rw [show b^5-(79/100:ℝ)^5-5*(79/100:ℝ)^4*(b-79/100) =
      (b-79/100)^2*(10*(79/100:ℝ)^3+10*(79/100:ℝ)^2*(b-79/100)+
        5*(79/100:ℝ)*(b-79/100)^2+(b-79/100)^3) by ring]
    positivity
  have hR : 0 ≤ (16/5:ℝ)*(1-b) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr hb1)
  have hl : 3/2-11/4*b^5 ≤ (16/5:ℝ)*(1-b) := by
    nlinarith only [h5,hb]
  have hm : max 0 (3/2-11/4*b^5) ≤ (16/5:ℝ)*(1-b) :=
    max_le hR hl
  have hm0 : 0 ≤ max 0 (3/2-11/4*b^5) := le_max_left _ _
  have hs : (max 0 (3/2-11/4*b^5))^2 ≤ ((16/5:ℝ)*(1-b))^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (add_nonneg hR hm0)]
  calc
    (max 0 (3/2-11/4*b^5))^2 ≤ ((16/5:ℝ)*(1-b))^2 := hs
    _ = (1-b)^2*(16/5:ℝ)^2 := by ring
    _ ≤ (1-b)^2*(3*b^3+6*b^2+4*b+2) :=
      mul_le_mul_of_nonneg_left hpoly (sq_nonneg (1-b))
    _ = 2-5*b^3+3*b^5 := by ring

/-- Joint phase/variance lower plane before the exponential comparison. -/
theorem gaussian_plane_quadratic (b y : ℝ) (hb : 79/100 ≤ b)
    (hb1 : b ≤ 1) (hy : 0 ≤ y) :
    b^3*(5-3*b^2)/2-11/4*b^5*y ≤ 1-3*y/2+y^2/2 := by
  let a := max 0 (3/2-11/4*b^5)
  have hs : a^2 ≤ 2-5*b^3+3*b^5 := gaussian_plane_square b hb hb1
  have hya : (3/2-11/4*b^5)*y ≤ a*y :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hy
  nlinarith only [hs,hya,sq_nonneg (y-a)]

theorem gaussian_plane_small_phase (b y : ℝ) (hb : 79/100 ≤ b)
    (hb1 : b ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    b^3*(5-3*b^2)/2-11/4*b^5*y ≤ (1-y)*Real.exp (-y/2) := by
  have h := gaussian_plane_quadratic b y hb hb1 hy
  have he : 1-y/2 ≤ Real.exp (-y/2) := by
    linarith [Real.add_one_le_exp (-y/2)]
  have he' := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hy1)
  nlinarith only [h, he']

#print axioms shift_tail_le
#print axioms shift_tail_le_one
#print axioms pow_tail_le_square
#print axioms gaussian_plane_square
#print axioms gaussian_plane_quadratic
#print axioms gaussian_plane_small_phase

end Swarm.BBFM7.AveragedSaddleDamping
