import BBFM.Binary.Results
import Mathlib.Tactic

namespace Swarm.BBFM7.QuadraticEdge

/-- The joint forward-ratio estimate pays only variance and the new parity
slice, rather than an independent perturbation of all three coefficients. -/
theorem forward_variance_payment
    (a b c scale mean second boundary k eta : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ scale)
    (hm : 0 ≤ mean) (hk : 0 ≤ k) (heta : eta ≤ 1)
    (hmid : a * scale * mean ≤ b)
    (hnext : (k+1)*c ≤ a*scale^2*(k*second+(k+1)*boundary))
    (hvar : k*(second-mean^2)+(k+1)*boundary ≤ (1-eta)*mean^2) :
    (k+1)*a*c ≤ (k+1-eta)*b^2 := by
  have hpay : k*second+(k+1)*boundary ≤ (k+1-eta)*mean^2 := by
    nlinarith only [hvar]
  have hfac : 0 ≤ k+1-eta := by linarith
  have hm0 : 0 ≤ a*scale*mean := mul_nonneg (mul_nonneg ha hs) hm
  have hsum : 0 ≤ b+a*scale*mean := add_nonneg hb hm0
  have hdiff : 0 ≤ b-a*scale*mean := sub_nonneg.mpr hmid
  have hsq : (a*scale*mean)^2 ≤ b^2 := by
    nlinarith only [mul_nonneg hdiff hsum]
  calc
    (k+1)*a*c = a*((k+1)*c) := by ring
    _ ≤ a*(a*scale^2*(k*second+(k+1)*boundary)) :=
      mul_le_mul_of_nonneg_left hnext ha
    _ = (a^2*scale^2)*(k*second+(k+1)*boundary) := by ring
    _ ≤ (a^2*scale^2)*((k+1-eta)*mean^2) :=
      mul_le_mul_of_nonneg_left hpay (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = (k+1-eta)*(a*scale*mean)^2 := by ring
    _ ≤ (k+1-eta)*b^2 := mul_le_mul_of_nonneg_left hsq hfac

/-- The binomial product in each occupied slice gains at least the
h/(h+1) factor. This polynomial form avoids division by h. -/
theorem forward_binomial_payment (x h k : ℚ)
    (hx : 0 ≤ x) (hh : 0 ≤ h) (hhk : h ≤ k) :
    (k+1)*h*x*(x-1) ≤ k*(h+1)*x^2 := by
  have hk : 0 ≤ k := hh.trans hhk
  have hf : 0 ≤ (k+1)*h := mul_nonneg (by linarith) hh
  have h₁ : 0 ≤ (k-h)*x^2 := mul_nonneg (sub_nonneg.mpr hhk) (sq_nonneg _)
  have h₂ : 0 ≤ (k+1)*h*x := mul_nonneg hf hx
  nlinarith only [h₁, h₂]

/-- A nonnegative dominated lag can be centered without assuming
that the true lag law is independent or has the dominator's mean. -/
theorem dominated_shift_square (x y s : ℚ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hs : 0 ≤ s) :
    (x-s)^2 ≤ (y-s)^2+s^2 := by
  by_cases h : x ≤ s
  · have h1 : 0 ≤ x*(2*s-x) :=
      mul_nonneg hx (by linarith)
    nlinarith only [h1, sq_nonneg (y-s)]
  · have hsx : s ≤ x := le_of_lt (lt_of_not_ge h)
    have h1 : 0 ≤ (y-x)*(y+x-2*s) :=
      mul_nonneg (sub_nonneg.mpr hxy) (by linarith)
    nlinarith only [h1, sq_nonneg s]

/-- Negative cross terms can be discarded before the joint variance
sum, without doubling both second-moment estimates. -/
theorem split_square (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x-y)^2 ≤ x^2+y^2 := by
  nlinarith only [mul_nonneg hx hy]

end Swarm.BBFM7.QuadraticEdge
