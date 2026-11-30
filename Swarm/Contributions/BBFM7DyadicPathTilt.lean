import Swarm.Contributions.BBFM7MarkedPairSource
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.MarkedPairs

namespace Swarm.BBFM7.DyadicPathTilt

noncomputable section

/-- Iterate the exact two-level source expansion to an arbitrary depth.
The cap is a genuine prefix cutoff; the next cap is the selected index / 2.
With enough fuel the last row is zero. -/
def pathPoly : ℕ → ℕ → ℕ → ℤ[X]
  | 0, _, _ => 1
  | fuel+1, m, a =>
      ∑ j ∈ range (a+1), Z^j * Y^(m-j) *
        (pathPoly fuel (m/2) (j/2)).comp (X^2)

theorem pathPoly_eq_prefix (fuel m a : ℕ) (ha : a≤m) (hm : m<2^fuel) :
    pathPoly fuel m a=prefixNumerator m a := by
  induction fuel generalizing m a with
  | zero =>
    norm_num at hm
    have hm0 : m=0 := by omega
    subst m
    have ha0 : a=0 := by omega
    subst a
    simp [pathPoly,prefixNumerator,tailFactor_self,numB_zero]
  | succ fuel ih =>
    rw [pow_succ] at hm
    rw [pathPoly,prefixNumerator_eq_blocks m a ha]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hsmall : m/2<2^fuel := by omega
    rw [ih (m/2) (j/2) (by omega) hsmall,
      sourceBlock_twoLevel m j (by omega)]

theorem pathPoly_eq_source (fuel m : ℕ) (hm : m<2^fuel) :
    pathPoly fuel m m=numB (2*m) := by
  rw [pathPoly_eq_prefix fuel m m le_rfl hm,prefixNumerator,tailFactor_self,one_mul]

/-- The conditional completion weight is antitone in the lag. This
inequality bounds its shifted weighted tail by a geometric factor,
even if the completion weights are very far from log-concave. -/
theorem shifted_geometric_tail (r : ℝ) (w : ℕ → ℝ) (N s : ℕ)
    (hr : 0≤r) (hw : ∀ j, 0≤w j) (hanti : Antitone w) :
    (∑ j ∈ range (N-s), r^(j+s)*w (j+s)) ≤
      r^s * (∑ j ∈ range N, r^j*w j) := by
  calc
    _ ≤ ∑ j ∈ range (N-s), r^s*(r^j*w j) := by
      apply sum_le_sum
      intro j hj
      rw [pow_add]
      have h := mul_le_mul_of_nonneg_left
        (hanti (show j≤j+s by omega)) (mul_nonneg (pow_nonneg hr j) (pow_nonneg hr s))
      simpa only [mul_assoc, mul_comm, mul_left_comm] using h
    _ = r^s*(∑ j ∈ range (N-s), r^j*w j) := by rw [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr s)
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le N s))
        (by intro j hj hnot; exact mul_nonneg (pow_nonneg hr _) (hw _))

/-- The dyadic geometric-variance telescoping kernel. -/
theorem variance_kernel (x : ℝ) (hx : 0<x) (h1 : x<1) :
    x/(1-x)^2 - 4*x^2/(1-x^2)^2 = x/(1+x)^2 := by
  have hA : 1-x≠0 := by linarith
  have hB : 1+x≠0 := by linarith
  have hC : 1-x^2≠0 := by
    have h := mul_pos (show 0<1-x by linarith) (show 0<1+x by linarith)
    nlinarith only [h]
  field_simp [hA,hB,hC] <;> ring

def potential (z : ℝ) (i : ℕ) : ℝ :=
  ((2:ℝ)^i)^2 * z^((2:ℕ)^i)/(1-z^((2:ℕ)^i))^2

def bitVariance (z : ℝ) (i : ℕ) : ℝ :=
  ((2:ℝ)^i)^2 * z^((2:ℕ)^i)/(1+z^((2:ℕ)^i))^2

lemma bitVariance_eq (z : ℝ) (i : ℕ) (hz : 0<z) (h1 : z<1) :
    bitVariance z i=potential z i-potential z (i+1) := by
  have hp : 0<z^((2:ℕ)^i) := pow_pos hz _
  have hlt : z^((2:ℕ)^i)<1 := pow_lt_one₀ hz.le h1 (by positivity)
  have h := variance_kernel (z^((2:ℕ)^i)) hp hlt
  unfold bitVariance potential
  rw [pow_succ (2:ℝ) i,pow_succ (2:ℕ) i,pow_mul]
  linear_combination -(((2:ℝ)^i)^2)*h

/-- The second log-derivative of the dyadic uniform product is
bounded by the variance of one geometric distribution. -/
theorem dyadic_variance_sum (z : ℝ) (N : ℕ) (hz : 0<z) (h1 : z<1) :
    (∑ i ∈ range N, bitVariance z i)≤z/(1-z)^2 := by
  have he : (∑ i ∈ range N, bitVariance z i)=potential z 0-potential z N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,bitVariance_eq z n hz h1]
      ring
  rw [he]
  have hpos : 0≤potential z N := by unfold potential; positivity
  have h0 : potential z 0=z/(1-z)^2 := by simp [potential]
  rw [h0]
  linarith

/-- Scaling a triple by a positive exponential tilt leaves the Turan
determinant unchanged after a common normalization. This is the scalar
bridge from the Fourier limits, not an analytic proof of those limits. -/
theorem pc_of_tilted_ratios (p a b c z u v V : ℝ)
    (hb : 0<b) (hz : 0<z) (hV : 0<V)
    (ha : a=b*z*u) (hc : c=b/z*v)
    (hd : 0≤1-u*v)
    (hpay : (1-z*u)*(v/z-1)≤p*(1-u*v)) :
    p*(b^2-a*c)≥(b-a)*(c-b) := by
  have he : a*c=b^2*(u*v) := by
    rw [ha,hc]
    field_simp [ne_of_gt hz] <;> ring
  have he' : (b-a)*(c-b)=b^2*((1-z*u)*(v/z-1)) := by
    rw [ha,hc]
    ring
  rw [he',he]
  have h := mul_le_mul_of_nonneg_left hpay (sq_nonneg b)
  nlinarith only [h]

end
end Swarm.BBFM7.DyadicPathTilt

#print axioms Swarm.BBFM7.DyadicPathTilt.pathPoly_eq_source
#print axioms Swarm.BBFM7.DyadicPathTilt.shifted_geometric_tail
#print axioms Swarm.BBFM7.DyadicPathTilt.dyadic_variance_sum
#print axioms Swarm.BBFM7.DyadicPathTilt.pc_of_tilted_ratios
