import BBFM.Binary.Results
import Mathlib.Tactic

/-!
# A slope budget using paired kernels

The lower coefficient envelope is preserved by arbitrary nonnegative
convolution, unlike log-concavity itself. The scalar slope theorem uses
the improved lower envelope and the existing doubled power-concavity
induction's upper envelopes. See the accompanying research note for
the connection to the original source and the remaining obligations.
-/

open Polynomial Finset
namespace Swarm.BBFM7.PairedSlope

def Lower (d : ℤ) (P : ℤ[X]) : Prop :=
  ∀ k : ℕ, (d - (k : ℤ)) * P.coeff k ≤
    ((k : ℤ) + 2) * P.coeff (k + 1)

/-- The envelope does not require any concavity of the other factor. -/
theorem lower_mul (d : ℤ) (K H : ℤ[X])
    (hK : ∀ i, 0 ≤ K.coeff i) (hH : ∀ i, 0 ≤ H.coeff i)
    (h : Lower d K) : Lower d (K * H) := by
  intro k
  rw [mul_comm K H]
  simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have he : (∑ i ∈ range (k + 1 + 1), H.coeff i * K.coeff (k + 1 - i)) =
      (∑ i ∈ range (k + 1), H.coeff i * K.coeff (k + 1 - i)) +
        H.coeff (k + 1) * K.coeff 0 := by
    rw [Finset.sum_range_succ, Nat.sub_self]
  rw [he, mul_add]
  simp only [Finset.mul_sum]
  have hsum :
      (∑ i ∈ range (k + 1), (d - (k : ℤ)) *
        (H.coeff i * K.coeff (k - i))) ≤
      ∑ i ∈ range (k + 1), ((k : ℤ) + 2) *
        (H.coeff i * K.coeff (k + 1 - i)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hik : i ≤ k := by
      have := mem_range.mp hi
      omega
    have hcast : ((k - i : ℕ) : ℤ) = (k : ℤ) - (i : ℤ) := by omega
    have hidx : k - i + 1 = k + 1 - i := by omega
    have h1 := h (k - i)
    rw [hidx, hcast] at h1
    have h2 := mul_le_mul_of_nonneg_right
      (show d - (k : ℤ) ≤ d - ((k : ℤ) - (i : ℤ)) by omega)
      (hK (k - i))
    have h3 := mul_le_mul_of_nonneg_right
      (show (k : ℤ) - (i : ℤ) + 2 ≤ (k : ℤ) + 2 by omega)
      (hK (k + 1 - i))
    have hs := mul_le_mul_of_nonneg_left (h2.trans (h1.trans h3)) (hH i)
    calc
      _ = H.coeff i * ((d - (k : ℤ)) * K.coeff (k - i)) := by ring
      _ ≤ H.coeff i * (((k : ℤ) + 2) * K.coeff (k + 1 - i)) := hs
      _ = _ := by ring
  exact hsum.trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (mul_nonneg (hH _) (hK _))))

/-- The inhomogeneous Euler equation of a paired kernel implies the
lower envelope once the marked end term is bounded by the kernel. -/
theorem lower_of_euler (d s : ℤ) (K M : ℤ[X])
    (hM : ∀ i, 0 ≤ (s + 1) * M.coeff i)
    (hdom : ∀ i, (s + 1) * M.coeff i ≤ K.coeff i)
    (he : ∀ k : ℕ, ((k : ℤ) + 2) * K.coeff (k + 1) -
      (d + 1 - (k : ℤ)) * K.coeff k =
        (s + 1) * (M.coeff (k + 1) - M.coeff k)) :
    Lower d K := by
  intro k
  nlinarith only [he k, hM (k + 1), hdom k]

theorem lower_add (d : ℤ) (P Q : ℤ[X])
    (hP : Lower d P) (hQ : Lower d Q) : Lower d (P + Q) := by
  intro k
  simp only [Polynomial.coeff_add, mul_add]
  exact add_le_add (hP k) (hQ k)

/-- Adjacent ratio differences without divisions by the index. -/
theorem scaled_error (n t a b : ℝ) (ht : 1 ≤ t) (hn : 0 ≤ n)
    (haL : n - 1 - t ≤ (t + 1) * a)
    (haU : t * a ≤ n + 2 * t)
    (hbL : n + 1 - t ≤ t * b)
    (hbU : t * b ≤ n + t - 1) :
    |t * (t + 1) * (b - a)| ≤ n + 3 * t * (t + 1) := by
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 0 ≤ t + 1 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hbU ht1
  have h2 := mul_le_mul_of_nonneg_left haL ht0
  have h3 := mul_le_mul_of_nonneg_left hbL ht1
  have h4 := mul_le_mul_of_nonneg_left haU ht1
  apply abs_le.mpr
  constructor
  · nlinarith only [h3, h4, hn, ht]
  · nlinarith only [h1, h2, sq_nonneg (t + 1)]

/-- Power-concavity of the smoothing term gives a quantitative
curvature reserve. -/
theorem curvature_scaled (n k b b' : ℝ) (hk : 1 ≤ k)
    (hn : 128 * (k + 2) ≤ n)
    (hbL : n + 1 - k ≤ k * b)
    (hbU : k * b ≤ n + k - 1)
    (hpc : b' * (b + n - 2) ≤ n * b - 1) :
    9 * n / 10 ≤ k * (k + 1) * (b - b') := by
  have hk0 : 0 < k := by linarith
  have hn0 : 0 < n := by linarith
  have hl : 19 * n / 20 ≤ k * (b - 1) := by
    nlinarith only [hn, hbL, hk]
  have hb1 : 1 < b := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos hk0.le (sub_nonpos.mpr h)
    nlinarith only [hh, hl, hn0]
  have hf : 0 < b + n - 2 := by linarith
  have hdef : (b - 1)^2 ≤ (b - b') * (b + n - 2) := by
    nlinarith only [hpc]
  have hdiff : 0 ≤ b - b' := by
    by_contra! h
    have hh := mul_neg_of_neg_of_pos h hf
    nlinarith only [hdef, hh, sq_nonneg (b - 1)]
  have hupper : k * (b + n - 2) ≤ n * (k + 1) := by
    nlinarith only [hbU, hk]
  have hsquare : (19 * n / 20)^2 ≤ (k * (b - 1))^2 := by
    have hs : 0 ≤ k * (b - 1) + 19 * n / 20 := by
      linarith only [hl, hn0]
    have hh := mul_nonneg (sub_nonneg.mpr hl) hs
    nlinarith only [hh]
  have hscaled := mul_le_mul_of_nonneg_left hdef (sq_nonneg k)
  have hu := mul_le_mul_of_nonneg_left hupper (mul_nonneg hk0.le hdiff)
  have hfinal : 9 * n^2 / 10 ≤ n * (k * (k + 1) * (b - b')) := by
    nlinarith only [hsquare, hscaled, hu, sq_nonneg n]
  by_contra! h
  have hh := mul_lt_mul_of_pos_left h hn0
  nlinarith only [hh, hfinal]

/-- Budget for the product of the two adjacent ratio errors.
All constants are rational, with no asymptotic or floating-point step. -/
theorem scaled_budget (n k : ℝ) (hk : 1 ≤ k)
    (hn : 128 * (k + 2) ≤ n) (hc : 1024 * (k + 2)^3 ≤ n^2) :
    2 * (n + 3 * k * (k + 1)) * (n + 3 * (k + 1) * (k + 2)) ≤
      (k + 2) * (9 * n / 10)^2 := by
  have hn0 : 0 ≤ n := by linarith
  have hk2 : 0 ≤ k + 2 := by linarith
  have h1 := mul_nonneg (show 0 ≤ k - 1 by linarith) (sq_nonneg n)
  have h2 := mul_le_mul_of_nonneg_left hn (mul_nonneg hn0 hk2)
  have h3 := mul_nonneg hn0 (show 0 ≤ 2 * k + 3 by linarith)
  have h4 : k * (k + 1)^2 ≤ (k + 2)^3 := by
    nlinarith only [hk, sq_nonneg k]
  have h5 := mul_le_mul_of_nonneg_left h4 hk2
  have h6 := mul_le_mul_of_nonneg_left hc hk2
  have h7 := mul_nonneg hk2 (sq_nonneg n)
  nlinarith only [h1, h2, h3, h5, h6, h7]

/-- A growing region of the exact slope-proximity inequality.
Here a,a' are the geometric adjacent ratios and b,b' the smoothing
adjacent ratios. The last hypothesis is the normalized PC(n-1)
inequality on the smoothing triple. -/
theorem slope_of_ratio_bounds (n k a a' b b' : ℝ)
    (hk : 1 ≤ k) (hn : 128 * (k + 2) ≤ n)
    (hc : 1024 * (k + 2)^3 ≤ n^2)
    (haL : n - 1 - k ≤ (k + 1) * a)
    (haU : k * a ≤ n + 2 * k)
    (hbL : n + 1 - k ≤ k * b)
    (hbU : k * b ≤ n + k - 1)
    (haL' : n - 1 - (k + 1) ≤ (k + 1 + 1) * a')
    (haU' : (k + 1) * a' ≤ n + 2 * (k + 1))
    (hbL' : n + 1 - (k + 1) ≤ (k + 1) * b')
    (hbU' : (k + 1) * b' ≤ n + (k + 1) - 1)
    (hpc : b' * (b + n - 2) ≤ n * b - 1) :
    2 * (b - a) * (b' - a') ≤ a * (b - b') := by
  let e := k * (k + 1) * (b - a)
  let f := (k + 1) * (k + 1 + 1) * (b' - a')
  let r := (k + 1) * a
  let c := k * (k + 1) * (b - b')
  have hn0 : 0 ≤ n := by linarith
  have he : |e| ≤ n + 3 * k * (k + 1) :=
    scaled_error n k a b hk hn0 haL haU hbL hbU
  have hf : |f| ≤ n + 3 * (k + 1) * (k + 2) := by
    have h := scaled_error n (k + 1) a' b' (by linarith) hn0 haL' haU' hbL' hbU'
    simpa only [f, show k + 1 + 1 = k + 2 by ring] using h
  have har : 9 * n / 10 ≤ r := by
    dsimp [r]
    nlinarith only [haL, hn, hk]
  have hcr : 9 * n / 10 ≤ c := curvature_scaled n k b b' hk hn hbL hbU hpc
  have hp : e * f ≤ (n + 3 * k * (k + 1)) * (n + 3 * (k + 1) * (k + 2)) := by
    calc
      e * f ≤ |e * f| := le_abs_self _
      _ = |e| * |f| := abs_mul _ _
      _ ≤ _ := mul_le_mul he hf (abs_nonneg _) (by linarith only [he, abs_nonneg e])
  have hrc : (9 * n / 10)^2 ≤ r * c := by
    rw [pow_two]
    exact mul_le_mul har hcr (by positivity) (by linarith only [har, hn0])
  have hscale := mul_le_mul_of_nonneg_left hrc (show 0 ≤ k + 2 by linarith)
  have hbudget := scaled_budget n k hk hn hc
  have hbig : 2 * e * f ≤ (k + 2) * r * c := by
    nlinarith only [hp, hbudget, hscale]
  have hpos : 0 < k * (k + 1)^2 * (k + 2) := by positivity
  by_contra! h
  have hh := mul_lt_mul_of_pos_left h hpos
  dsimp [e, f, r, c] at hbig
  nlinarith only [hh, hbig]

/-- Unnormalized form, matching the cross-product target used by the
doubled-PC reduction. -/
theorem slope_of_triples (n k x0 x1 x2 y0 y1 y2 : ℝ)
    (hk : 1 ≤ k) (hn : 128 * (k + 2) ≤ n)
    (hc : 1024 * (k + 2)^3 ≤ n^2)
    (hx0 : 0 < x0) (hx1 : 0 < x1) (hy0 : 0 < y0) (hy1 : 0 < y1)
    (haL : (n - 1 - k) * x0 ≤ (k + 1) * x1)
    (haU : k * x1 ≤ (n + 2 * k) * x0)
    (hbL : (n + 1 - k) * y0 ≤ k * y1)
    (hbU : k * y1 ≤ (n + k - 1) * y0)
    (haL' : (n - 1 - (k + 1)) * x1 ≤ (k + 1 + 1) * x2)
    (haU' : (k + 1) * x2 ≤ (n + 2 * (k + 1)) * x1)
    (hbL' : (n + 1 - (k + 1)) * y1 ≤ (k + 1) * y2)
    (hbU' : (k + 1) * y2 ≤ (n + (k + 1) - 1) * y1)
    (hpc : y2 * (y1 + (n - 2) * y0) ≤ y1 * (n * y1 - y0)) :
    2 * (x0 * y1 - y0 * x1) * (y2 * x1 - x2 * y1) ≤
      x1^2 * (y1^2 - y0 * y2) := by
  let a := x1 / x0
  let a' := x2 / x1
  let b := y1 / y0
  let b' := y2 / y1
  have hAL : n - 1 - k ≤ (k + 1) * a := by
    dsimp [a]
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hx0).mpr haL
  have hAU : k * a ≤ n + 2 * k := by
    dsimp [a]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hx0).mpr haU
  have hBL : n + 1 - k ≤ k * b := by
    dsimp [b]
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hy0).mpr hbL
  have hBU : k * b ≤ n + k - 1 := by
    dsimp [b]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hy0).mpr hbU
  have hAL' : n - 1 - (k + 1) ≤ (k + 1 + 1) * a' := by
    dsimp [a']
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hx1).mpr haL'
  have hAU' : (k + 1) * a' ≤ n + 2 * (k + 1) := by
    dsimp [a']
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hx1).mpr haU'
  have hBL' : n + 1 - (k + 1) ≤ (k + 1) * b' := by
    dsimp [b']
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hy1).mpr hbL'
  have hBU' : (k + 1) * b' ≤ n + (k + 1) - 1 := by
    dsimp [b']
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hy1).mpr hbU'
  have hEq1 : (y0 * y1) * (b' * (b + n - 2)) =
      y2 * (y1 + (n - 2) * y0) := by
    dsimp [b, b']
    field_simp [ne_of_gt hy0, ne_of_gt hy1]
    <;> ring
  have hEq2 : (y0 * y1) * (n * b - 1) =
      y1 * (n * y1 - y0) := by
    dsimp [b]
    field_simp [ne_of_gt hy0]
    <;> ring
  have hpc' : b' * (b + n - 2) ≤ n * b - 1 := by
    by_contra! h
    have hh := mul_lt_mul_of_pos_left h (mul_pos hy0 hy1)
    rw [hEq2, hEq1] at hh
    exact (not_lt_of_ge hpc) hh
  have hs := slope_of_ratio_bounds n k a a' b b' hk hn hc
    hAL hAU hBL hBU hAL' hAU' hBL' hBU' hpc'
  have hpos : 0 < x0 * y0 * x1 * y1 := by positivity
  have hs' := mul_le_mul_of_nonneg_left hs hpos.le
  have hEq3 : (x0 * y0 * x1 * y1) * (2 * (b - a) * (b' - a')) =
      2 * (x0 * y1 - y0 * x1) * (y2 * x1 - x2 * y1) := by
    dsimp [a, a', b, b']
    field_simp [ne_of_gt hx0, ne_of_gt hx1, ne_of_gt hy0, ne_of_gt hy1]
    <;> ring
  have hEq4 : (x0 * y0 * x1 * y1) * (a * (b - b')) =
      x1^2 * (y1^2 - y0 * y2) := by
    dsimp [a, b, b']
    field_simp [ne_of_gt hx0, ne_of_gt hy0, ne_of_gt hy1]
    <;> ring
  rwa [hEq3, hEq4] at hs'

end Swarm.BBFM7.PairedSlope
