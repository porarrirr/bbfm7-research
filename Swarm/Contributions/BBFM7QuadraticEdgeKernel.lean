import BBFM.Binary.Results
import BBFM.Binary.PowerConcavity

/-!
Factorial-normalized coefficient curvature: reusable exact kernel identities
for the quadratic edge region.  The source-level moment estimates are derived
in research/BBFM7/notes/quadratic-edge-curvature.md.
-/

open Finset Polynomial BinaryResearch

namespace Swarm.BBFM7.QuadraticEdge

/-- Opposite monotonicities make both product cross terms nonpositive. -/
theorem product_second_le (hm h hp gm g gp : ℚ)
    (hhm : hm ≤ h) (hhp : h ≤ hp) (hgm : g ≤ gm) (hgp : gp ≤ g) :
    hm * gm + hp * gp - 2 * h * g ≤
      h * (gm + gp - 2 * g) + g * (hm + hp - 2 * h) := by
  have h₁ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hhm) (sub_nonneg.mpr hgm)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hhp) (sub_nonpos.mpr hgp)
  nlinarith only [h₁, h₂]

/-- First difference of the falling factorial, in its top argument. -/
lemma fall_top_difference (r d : ℕ) :
    ((r + 1).descFactorial (d + 1) : ℚ) - (r.descFactorial (d + 1) : ℚ) =
      ((d : ℚ) + 1) * (r.descFactorial d : ℚ) := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_succ_succ',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- Second difference of the falling factorial, also valid across zero support. -/
lemma fall_top_curvature (r d : ℕ) :
    ((r + 2).descFactorial (d + 2) : ℚ) +
        (r.descFactorial (d + 2) : ℚ) -
          2 * ((r + 1).descFactorial (d + 2) : ℚ) =
      ((d : ℚ) + 2) * ((d : ℚ) + 1) * (r.descFactorial d : ℚ) := by
  have h₀ := fall_top_difference r (d + 1)
  have h₁ := fall_top_difference (r + 1) (d + 1)
  have h₂ := congrArg (fun x : ℚ => ((d : ℚ) + 2) * x) (fall_top_difference r d)
  rw [show d + 1 + 1 = d + 2 by omega] at h₀ h₁
  rw [show r + 1 + 1 = r + 2 by omega] at h₁
  push_cast at h₀ h₁
  nlinarith only [h₀, h₁, h₂]

/-- Falling factorial divided by a fixed population size to its order. -/
def fallNorm (n N r : ℕ) : ℚ := (N.descFactorial r : ℚ) / (n : ℚ)^r

lemma fallNorm_nonneg (n N r : ℕ) : 0 ≤ fallNorm n N r := by
  unfold fallNorm
  positivity

lemma fallNorm_step (n N r : ℕ) (hn : 0 < n) :
    fallNorm n N (r + 1) = fallNorm n N r * ((N - r : ℕ) : ℚ) / (n : ℚ) := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp only [fallNorm, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
  field_simp [hnq]

lemma fallNorm_zero (n N r : ℕ) (hr : N < r) : fallNorm n N r = 0 := by
  simp [fallNorm, Nat.descFactorial_eq_zero_iff_lt.mpr hr]

lemma fallNorm_decreasing (n N r : ℕ) (hn : 0 < n) (hN : N ≤ n) :
    fallNorm n N (r + 1) ≤ fallNorm n N r := by
  have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
  have hq : (((N - r : ℕ) : ℚ) / (n : ℚ)) ≤ 1 := by
    apply (div_le_iff₀ hnq).2
    simpa using (show ((N - r : ℕ) : ℚ) ≤ n by
      exact_mod_cast (show N - r ≤ n by omega))
  rw [fallNorm_step n N r hn, mul_div_assoc]
  simpa using mul_le_mul_of_nonneg_left hq (fallNorm_nonneg n N r)

/-- Population deficiency controls the positive curvature of the normalized
falling factorial, uniformly through its right endpoint. -/
theorem fallNorm_curvature (n N s : ℕ) (hn : 0 < n) (hN : N ≤ n) :
    fallNorm n N s + fallNorm n N (s + 2) - 2 * fallNorm n N (s + 1) ≤
      fallNorm n N s * (((n - N + s : ℕ) : ℚ) / (n : ℚ))^2 := by
  by_cases hs : s < N
  · have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have h₁ := fallNorm_step n N s hn
    have h₂ := fallNorm_step n N (s + 1) hn
    rw [Nat.cast_sub (by omega : s ≤ N)] at h₁
    rw [Nat.cast_sub (by omega : s + 1 ≤ N)] at h₂
    push_cast at h₂
    rw [h₂, h₁]
    push_cast [Nat.cast_sub hN]
    have he :
        fallNorm n N s +
          (fallNorm n N s * ((N : ℚ) - s) / (n : ℚ)) *
            ((N : ℚ) - (s + 1)) / (n : ℚ) -
            2 * (fallNorm n N s * ((N : ℚ) - s) / (n : ℚ)) =
          fallNorm n N s * (((n : ℚ) - N + s) / (n : ℚ))^2 -
            fallNorm n N s * ((N : ℚ) - s) / (n : ℚ)^2 := by
      field_simp [hnq]
      ring
    rw [he]
    exact sub_le_self _ (by
      apply div_nonneg
      · apply mul_nonneg (fallNorm_nonneg n N s)
        exact sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_lt hs))
      · positivity)
  · by_cases he : s = N
    · subst s
      rw [fallNorm_zero n N (N + 1) (by omega),
        fallNorm_zero n N (N + 2) (by omega),
        Nat.sub_add_cancel hN]
      have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      simp [hnq]
    · rw [fallNorm_zero n N s (by omega),
        fallNorm_zero n N (s + 1) (by omega),
        fallNorm_zero n N (s + 2) (by omega)]
      norm_num

/-- A separating-point form of the binomial convolution identity. -/
theorem split_choose_sum (n s t : ℕ) :
    (∑ i ∈ range (n + 1), i.choose s * (n - i).choose t) =
      (n + 1).choose (s + t + 1) := by
  induction n generalizing s t with
  | zero =>
      cases s <;> cases t <;> simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
      cases t with
      | zero =>
          simp only [Nat.choose_zero_right, mul_one, Nat.add_zero]
          rw [sum_range_succ]
          have h := ih s 0
          simp only [Nat.choose_zero_right, mul_one, Nat.add_zero] at h
          rw [h, Nat.choose_succ_succ' (n + 1) s]
          omega
      | succ t =>
          rw [sum_range_succ]
          simp only [Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
          have he :
              (∑ i ∈ range (n + 1), i.choose s * (n + 1 - i).choose (t + 1)) =
                (∑ i ∈ range (n + 1), i.choose s * (n - i).choose t) +
                (∑ i ∈ range (n + 1), i.choose s * (n - i).choose (t + 1)) := by
            rw [← sum_add_distrib]
            apply sum_congr rfl
            intro i hi
            have hii : i ≤ n := by have := mem_range.mp hi; omega
            rw [show n + 1 - i = n - i + 1 by omega, Nat.choose_succ_succ', mul_add]
          rw [he, ih s t, ih s (t + 1)]
          rw [show s + (t + 1) + 1 = (s + t + 1) + 1 by omega]
          rw [Nat.choose_succ_succ' (n + 1) (s+t+1)]

/-- Exact unweighted second moment of the missing population. -/
theorem deficiency_square_sum (n s : ℕ) :
    (∑ i ∈ range (n + 1), (i.choose s : ℚ) * ((n - i : ℕ) : ℚ)^2) =
      2 * ((n + 1).choose (s + 3) : ℚ) + ((n + 1).choose (s + 2) : ℚ) := by
  have ht (d : ℕ) : ((d : ℚ)^2) = 2 * (d.choose 2 : ℚ) + (d.choose 1 : ℚ) := by
    cases d with
    | zero => norm_num
    | succ d =>
        have h := Nat.choose_succ_right_eq (d + 1) 1
        have hq : ((d + 1).choose 2 : ℚ) * 2 =
            ((d + 1).choose 1 : ℚ) * (d : ℚ) := by
          exact_mod_cast (show (d + 1).choose 2 * 2 = (d + 1).choose 1 * d by simpa using h)
        simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one] at hq ⊢
        nlinarith only [hq]
  simp_rw [ht, mul_add, sum_add_distrib]
  have h₂ : (∑ i ∈ range (n + 1), (i.choose s : ℚ) * ((n - i).choose 2 : ℚ)) =
      ((n + 1).choose (s + 3) : ℚ) := by
    exact_mod_cast (show (∑ i ∈ range (n + 1), i.choose s * (n - i).choose 2) =
      (n + 1).choose (s + 3) by simpa [Nat.add_assoc] using split_choose_sum n s 2)
  have h₁ : (∑ i ∈ range (n + 1), (i.choose s : ℚ) * ((n - i).choose 1 : ℚ)) =
      ((n + 1).choose (s + 2) : ℚ) := by
    exact_mod_cast (show (∑ i ∈ range (n + 1), i.choose s * (n - i).choose 1) =
      (n + 1).choose (s + 2) by simpa [Nat.add_assoc] using split_choose_sum n s 1)
  have he : (∑ i ∈ range (n + 1), (i.choose s : ℚ) * (2 * ((n - i).choose 2 : ℚ))) =
      2 * (∑ i ∈ range (n + 1), (i.choose s : ℚ) * ((n - i).choose 2 : ℚ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [he, h₂, h₁]

/-- Weighted monotonicity comparison, with no normalization or divisions. -/
theorem weighted_covariance (s : Finset ℕ) (q w f : ℕ → ℚ)
    (hq : ∀ i ∈ s, 0 ≤ q i)
    (h : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (w i - w j) * (f i - f j)) :
    (∑ i ∈ s, q i * w i) * (∑ i ∈ s, q i * f i) ≤
      (∑ i ∈ s, q i) * (∑ i ∈ s, q i * w i * f i) := by
  have hs : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, q i * q j * ((w i - w j) * (f i - f j)) := by
    apply sum_nonneg
    intro i hi
    apply sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (hq i hi) (hq j hj)) (h i hi j hj)
  have he (i : ℕ) :
      (∑ j ∈ s, q i * q j * ((w i - w j) * (f i - f j))) =
        q i * w i * f i * (∑ j ∈ s, q j) -
          q i * w i * (∑ j ∈ s, q j * f j) -
          q i * f i * (∑ j ∈ s, q j * w j) +
          q i * (∑ j ∈ s, q j * w j * f j) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    ring
  simp_rw [he] at hs
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul] at hs
  nlinarith only [hs]

/-- Arithmetic curvature of normalized coefficients gives an explicit
five-sixths fraction of the factorial Turan margin. -/
theorem scaled_curvature_margin (k a b c u v : ℚ)
    (hk : 1 ≤ k) (hb : 0 < b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hscale : k * (u * v) = (k + 1) * (a * c))
    (hcurv : 7 * k * (u + v - 2 * b) ≤ b) :
    5 * b^2 ≤ 6 * (k + 1) * (b^2 - a*c) := by
  have hk0 : 0 < k := by linarith
  have hsum : 7*k*(u+v) ≤ (14*k+1)*b := by nlinarith only [hcurv]
  have hsum0 : 0 ≤ 7*k*(u+v) + (14*k+1)*b := by positivity
  have hsquare := mul_nonneg (sub_nonneg.mpr hsum) hsum0
  have hamgm := mul_nonneg (sq_nonneg (u-v)) (sq_nonneg (7*k))
  have hcompare := mul_nonneg (show 0 ≤ 14*k-3 by linarith) (sq_nonneg b)
  have hscaled : (98*k)*(6*k*(u*v)) ≤ (98*k)*((6*k+1)*b^2) := by
    nlinarith only [hsquare, hamgm, hcompare]
  have hnorm := le_of_mul_le_mul_left hscaled (show 0 < 98*k by positivity)
  nlinarith only [hnorm, hscale]

lemma scaled_right_margin (n k b c v : ℚ) (hn : 0 < n) (hk : 1 ≤ k)
    (hb : 0 ≤ b) (hscale : n*v = (k+1)*c)
    (hinc : 100*k*(v-b) ≤ b) :
    100*(k+1)*c ≤ 101*n*b := by
  have hk0 : 0 < k := by linarith
  have hkb := mul_nonneg (show 0 ≤ k-1 by linarith) hb
  have h : k*(100*v) ≤ k*(101*b) := by nlinarith only [hinc, hkb]
  have hh := le_of_mul_le_mul_left h hk0
  have hn' := mul_le_mul_of_nonneg_left hh hn.le
  nlinarith only [hn', hscale]

lemma slope_product_le (a b c : ℚ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) :
    (b-a)*(c-b) ≤ b*c := by
  have h₁ := mul_le_mul_of_nonneg_left (show c-b ≤ c by linarith) (sub_nonneg.mpr hab)
  have h₂ := mul_le_mul_of_nonneg_right (show b-a ≤ b by linarith) hc
  nlinarith only [h₁, h₂]

/-- Large-index transfer from the two normalized curvature budgets to strict
ordinary log-concavity and the doubled source power-concavity parameter. -/
theorem large_edge_transfer (n k a b c u v : ℚ)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (hab : a ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hprod : k*(u*v) = (k+1)*(a*c)) (hright : n*v = (k+1)*c)
    (hcurv : 7*k*(u+v-2*b) ≤ b) (hinc : 100*k*(v-b) ≤ b) :
    a*c < b^2 ∧ (b-a)*(c-b) ≤ (2*n-1)*(b^2-a*c) := by
  have hgap := scaled_curvature_margin k a b c u v hk hb hu hv hprod hcurv
  have hratio := scaled_right_margin n k b c v (by linarith) hk hb.le hright hinc
  have hD : 0 < b^2-a*c := by
    by_contra! h
    have hneg := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 6*(k+1) by linarith) h
    nlinarith only [hgap, hneg, mul_pos hb hb]
  constructor
  · linarith
  · have hg := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 100*(2*n-1) by linarith)
    have hr := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 6*b by positivity)
    have hbudget := mul_nonneg (show 0 ≤ 500*(2*n-1)-606*n by linarith) (sq_nonneg b)
    have hscaled : (600*(k+1))*(b*c) ≤ (600*(k+1))*((2*n-1)*(b^2-a*c)) := by
      nlinarith only [hg, hr, hbudget]
    exact (slope_product_le a b c ha hc hab).trans
      (le_of_mul_le_mul_left hscaled (show 0 < 600*(k+1) by positivity))

/-- Small-index transfer, using the leading binomial moment margin. -/
theorem small_edge_transfer (n k a b c : ℚ)
    (hn : 4 ≤ n) (hk : 1 ≤ k) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (hab : a ≤ b)
    (hgap : 19*b^2 ≤ 20*(k+2)*(b^2-a*c))
    (hratio : 19*(k+1)*c ≤ 20*n*b) :
    a*c < b^2 ∧ (b-a)*(c-b) ≤ (2*n-1)*(b^2-a*c) := by
  have hD : 0 < b^2-a*c := by
    by_contra! h
    have hneg := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 20*(k+2) by linarith) h
    nlinarith only [hgap, hneg, mul_pos hb hb]
  constructor
  · linarith
  · have hp : 0 ≤ 2*n-1 := by linarith
    have hg := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 19*(k+1)*(2*n-1) by positivity)
    have hr := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 20*(k+2)*b by positivity)
    have h₁ := mul_nonneg (show 0 ≤ 4*(2*n-1)-7*n by linarith)
      (show 0 ≤ 361*(k+1) by positivity)
    have h₂ := mul_nonneg (show 0 ≤ k-1 by linarith) (show 0 ≤ n by linarith)
    have hbudget : 0 ≤ 361*(k+1)*(2*n-1)-400*n*(k+2) := by
      nlinarith only [h₁, h₂, show 0 ≤ n by linarith]
    have hbudget' := mul_nonneg hbudget (sq_nonneg b)
    have hscaled : (380*(k+1)*(k+2))*(b*c) ≤
        (380*(k+1)*(k+2))*((2*n-1)*(b^2-a*c)) := by
      nlinarith only [hg, hr, hbudget']
    exact (slope_product_le a b c ha hc hab).trans
      (le_of_mul_le_mul_left hscaled (show 0 < 380*(k+1)*(k+2) by positivity))

end Swarm.BBFM7.QuadraticEdge

#print axioms Swarm.BBFM7.QuadraticEdge.fallNorm_curvature
#print axioms Swarm.BBFM7.QuadraticEdge.deficiency_square_sum
#print axioms Swarm.BBFM7.QuadraticEdge.weighted_covariance
#print axioms Swarm.BBFM7.QuadraticEdge.large_edge_transfer
#print axioms Swarm.BBFM7.QuadraticEdge.small_edge_transfer
