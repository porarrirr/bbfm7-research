import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Rational witnesses for the transcendental primitives of the phase boxes in
PR #160. No floating-point computation or opaque numerical oracle is needed.
The Taylor degree and range reduction are chosen by the certificate producer;
the inequalities below independently justify their use. -/

namespace Swarm.BBFM7.RationalTranscendentals

open scoped BigOperators

def expPoly (q : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, q ^ i / (i.factorial : ℚ)

def expUpper (q : ℚ) (n : ℕ) : ℚ :=
  expPoly q n + q ^ n * ((n : ℚ) + 1) / ((n.factorial : ℚ) * (n : ℚ))

theorem exp_poly_sound (q : ℚ) (n : ℕ) (hn : 0 < n)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (expPoly q n : ℝ) ≤ Real.exp q ∧
      Real.exp q ≤ (expUpper q n : ℝ) := by
  have h0 : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : (q : ℝ) ≤ 1 := by exact_mod_cast hq'
  constructor
  · unfold expPoly
    push_cast
    exact Real.sum_le_exp_of_nonneg h0 n
  · unfold expUpper expPoly
    push_cast
    exact Real.exp_bound' h0 h1 hn

theorem exp_poly_positive (q : ℚ) (n : ℕ) (hn : 0 < n) (hq : 0 ≤ q) :
    0 < expPoly q n := by
  have h : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr hn
  have hsum : (q ^ 0 / ((0 : ℕ).factorial : ℚ)) ≤ expPoly q n := by
    unfold expPoly
    exact Finset.single_le_sum (f := fun i : ℕ => q ^ i / (i.factorial : ℚ))
      (fun i _ => by positivity) h
  exact zero_lt_one.trans_le (show 1 ≤ expPoly q n by simpa using hsum)

-- An ordinary rational power provides exact argument reduction. In a replay
-- of large boxes it can be replaced by the checked squaring step below.
def positiveExpBounds (q : ℚ) (n m : ℕ) : ℚ × ℚ :=
  (expPoly (q / m) n ^ m, expUpper (q / m) n ^ m)

theorem positive_exp_bounds_sound (q : ℚ) (n m : ℕ)
    (hn : 0 < n) (hm : 0 < m) (hq : 0 ≤ q) (hq' : q ≤ (m : ℚ)) :
    0 < (positiveExpBounds q n m).1 ∧
      ((positiveExpBounds q n m).1 : ℝ) ≤ Real.exp q ∧
      Real.exp q ≤ ((positiveExpBounds q n m).2 : ℝ) := by
  have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
  have hq0 : 0 ≤ q / (m : ℚ) := div_nonneg hq hmQ.le
  have hq1 : q / (m : ℚ) ≤ 1 := (div_le_iff₀ hmQ).2 (by simpa using hq')
  obtain ⟨hl, hu⟩ := exp_poly_sound (q / m) n hn hq0 hq1
  have hp := exp_poly_positive (q / m) n hn hq0
  have hpR : 0 < (expPoly (q / m) n : ℝ) := by exact_mod_cast hp
  have heq : Real.exp ((q / (m : ℚ) : ℚ) : ℝ) ^ m = Real.exp (q : ℝ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    field_simp
  refine ⟨pow_pos hp _, ?_, ?_⟩
  · simpa only [positiveExpBounds, Rat.cast_pow, heq] using
      (pow_le_pow_left₀ hpR.le hl m)
  · simpa only [positiveExpBounds, Rat.cast_pow, heq] using
      (pow_le_pow_left₀ (Real.exp_pos _).le hu m)

def expBounds (q : ℚ) (n m : ℕ) : ℚ × ℚ :=
  if 0 ≤ q then positiveExpBounds q n m
  else ((positiveExpBounds (-q) n m).2⁻¹, (positiveExpBounds (-q) n m).1⁻¹)

theorem exp_bounds_sound (q : ℚ) (n m : ℕ)
    (hn : 0 < n) (hm : 0 < m) (hq : |q| ≤ (m : ℚ)) :
    ((expBounds q n m).1 : ℝ) ≤ Real.exp q ∧
      Real.exp q ≤ ((expBounds q n m).2 : ℝ) := by
  by_cases h : 0 ≤ q
  · obtain ⟨_, hl, hu⟩ := positive_exp_bounds_sound q n m hn hm h
      (by simpa [abs_of_nonneg h] using hq)
    simpa [expBounds, h] using And.intro hl hu
  · have hneg : q < 0 := lt_of_not_ge h
    obtain ⟨hp, hl, hu⟩ := positive_exp_bounds_sound (-q) n m hn hm
      (by linarith) (by simpa [abs_of_neg hneg] using hq)
    have hpR : 0 < ((positiveExpBounds (-q) n m).1 : ℝ) := by exact_mod_cast hp
    have he : Real.exp (q : ℝ) = (Real.exp ((-q : ℚ) : ℝ))⁻¹ := by
      push_cast
      rw [Real.exp_neg, inv_inv]
    simp only [expBounds, h, ↓reduceIte, Rat.cast_inv, he]
    exact ⟨by simpa [one_div] using one_div_le_one_div_of_le (Real.exp_pos _) hu,
      by simpa [one_div] using one_div_le_one_div_of_le hpR hl⟩

-- Bounded witness rounding at each doubling: do not let rational
-- denominators grow exponentially when large arguments are reduced.
theorem exp_square_step (x l u L U : ℝ)
    (hl0 : 0 ≤ l) (hl : l ≤ Real.exp x) (hu : Real.exp x ≤ u)
    (hL : L ≤ l ^ 2) (hU : u ^ 2 ≤ U) :
    L ≤ Real.exp (2 * x) ∧ Real.exp (2 * x) ≤ U := by
  rw [two_mul, Real.exp_add, ← pow_two]
  exact ⟨hL.trans (pow_le_pow_left₀ hl0 hl 2),
    (pow_le_pow_left₀ (Real.exp_pos x).le hu 2).trans hU⟩

-- Direct finite checker for logarithm bounds via inverse exponentiation.
-- It handles log1p by replacing y with 1+y; no sign restriction on the
-- proposed logarithm endpoints.
def logCheck (y lo hi : ℚ) (n m : ℕ) : Bool :=
  decide (0 < y ∧ 0 < n ∧ 0 < m ∧
    |lo| ≤ (m : ℚ) ∧ |hi| ≤ (m : ℚ) ∧
    (expBounds lo n m).2 ≤ y ∧ y ≤ (expBounds hi n m).1)

theorem log_check_sound (y lo hi : ℚ) (n m : ℕ)
    (h : logCheck y lo hi n m = true) :
    (lo : ℝ) ≤ Real.log y ∧ Real.log y ≤ (hi : ℝ) := by
  unfold logCheck at h
  obtain ⟨hy, hn, hm, hL, hU, hlow, hupp⟩ := of_decide_eq_true h
  have hyR : 0 < (y : ℝ) := by exact_mod_cast hy
  have hlR : ((expBounds lo n m).2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hlow
  have huR : (y : ℝ) ≤ ((expBounds hi n m).1 : ℝ) := by exact_mod_cast hupp
  exact ⟨(Real.le_log_iff_exp_le hyR).2 ((exp_bounds_sound lo n m hn hm hL).2.trans hlR),
    (Real.log_le_iff_le_exp hyR).2 (huR.trans (exp_bounds_sound hi n m hn hm hU).1)⟩

-- A second, rapidly convergent log enclosure on [1,2]. Larger/smaller
-- positive arguments can be scaled by powers of two, using Real.log_mul.
def logOdd (q : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, q ^ (2*i+1) / (2*(i : ℚ)+1)

def logOddError (q : ℚ) (n : ℕ) : ℚ :=
  q ^ (2*n+1) / (1-q^2)

theorem log_odd_sound (q : ℚ) (n : ℕ) (hq : 0 ≤ q) (hq' : q < 1) :
    ((2 * logOdd q n : ℚ) : ℝ) ≤ Real.log ((1+(q : ℝ))/(1-(q : ℝ))) ∧
      Real.log ((1+(q : ℝ))/(1-(q : ℝ))) ≤
        ((2 * (logOdd q n + logOddError q n) : ℚ) : ℝ) := by
  have h0 : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : (q : ℝ) < 1 := by exact_mod_cast hq'
  have hl := Real.sum_range_le_log_div h0 h1 n
  have hu := Real.log_div_le_sum_range_add h0 h1 n
  unfold logOdd logOddError
  push_cast
  constructor <;> linarith

def sqrtCheck (x lo hi : ℚ) : Bool :=
  decide (0 ≤ lo ∧ 0 ≤ hi ∧ lo^2 ≤ x ∧ x ≤ hi^2)

theorem sqrt_check_sound (x lo hi : ℚ) (h : sqrtCheck x lo hi = true) :
    (lo : ℝ) ≤ Real.sqrt x ∧ Real.sqrt x ≤ (hi : ℝ) := by
  unfold sqrtCheck at h
  obtain ⟨hl, hu, h1, h2⟩ := of_decide_eq_true h
  have hlR : 0 ≤ (lo : ℝ) := by exact_mod_cast hl
  have huR : 0 ≤ (hi : ℝ) := by exact_mod_cast hu
  have h1R : (lo : ℝ)^2 ≤ (x : ℝ) := by exact_mod_cast h1
  have h2R : (x : ℝ) ≤ (hi : ℝ)^2 := by exact_mod_cast h2
  have hx : 0 ≤ (x : ℝ) := (sq_nonneg (lo : ℝ)).trans h1R
  have hs := Real.sq_sqrt hx
  have hs0 := Real.sqrt_nonneg (x : ℝ)
  exact ⟨(sq_le_sq₀ hlR hs0).1 (by simpa only [hs] using h1R),
    (sq_le_sq₀ hs0 huR).1 (by simpa only [hs] using h2R)⟩

-- Exact rational real/imaginary parts of powers of i*q and Taylor sums.
def imagTerm (q : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1,0)
  | n+1 => (-(imagTerm q n).2 * q, (imagTerm q n).1 * q)

def trigPoly (q : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0,0)
  | n+1 =>
    ((trigPoly q n).1 + (imagTerm q n).1 / (n.factorial : ℚ),
     (trigPoly q n).2 + (imagTerm q n).2 / (n.factorial : ℚ))

def pairComplex (a : ℚ × ℚ) : ℂ := ⟨a.1, a.2⟩

theorem imag_term_cast (q : ℚ) (n : ℕ) :
    pairComplex (imagTerm q n) = ((q : ℂ)*Complex.I)^n := by
  induction n with
  | zero => apply Complex.ext <;> simp [imagTerm, pairComplex]
  | succ n ih =>
    rw [pow_succ, ← ih]
    apply Complex.ext <;> simp [imagTerm, pairComplex, Complex.mul_re, Complex.mul_im]

theorem trig_poly_cast (q : ℚ) (n : ℕ) :
    pairComplex (trigPoly q n) =
      ∑ i ∈ Finset.range n, ((q : ℂ)*Complex.I)^i / (i.factorial : ℂ) := by
  induction n with
  | zero => apply Complex.ext <;> simp [trigPoly, pairComplex]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, ← imag_term_cast]
    apply Complex.ext <;> simp [trigPoly, pairComplex]

def trigError (q : ℚ) (n : ℕ) : ℚ :=
  |q|^n / (n.factorial : ℚ) * 2

theorem trig_poly_sound (q : ℚ) (n : ℕ)
    (h : |q| / ((n : ℚ)+1) ≤ 1/2) :
    |Real.cos q - ((trigPoly q n).1 : ℝ)| ≤ (trigError q n : ℝ) ∧
    |Real.sin q - ((trigPoly q n).2 : ℝ)| ≤ (trigError q n : ℝ) := by
  have hR : |(q : ℝ)| / ((n : ℝ)+1) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr h
  have hnrm : ‖(q : ℂ)*Complex.I‖ = |(q : ℝ)| := by
    simp
  have harg : ‖(q : ℂ)*Complex.I‖ / (n.succ : ℝ) ≤ 1/2 := by
    simpa [hnrm, Nat.cast_succ] using hR
  have hh := Complex.exp_bound' (x := (q : ℂ)*Complex.I) (n := n) harg
  rw [← trig_poly_cast, hnrm] at hh
  have hcos := (Complex.abs_re_le_norm
    (Complex.exp ((q : ℂ)*Complex.I) - pairComplex (trigPoly q n))).trans hh
  have hsin := (Complex.abs_im_le_norm
    (Complex.exp ((q : ℂ)*Complex.I) - pairComplex (trigPoly q n))).trans hh
  constructor
  · simpa [pairComplex, trigError, ← Complex.ofReal_ratCast,
      Complex.exp_ofReal_mul_I_re] using hcos
  · simpa [pairComplex, trigError, ← Complex.ofReal_ratCast,
      Complex.exp_ofReal_mul_I_im] using hsin

-- Arbitrary angle boxes from a rational midpoint and a rational radius.
theorem trig_box_sound (q : ℚ) (n : ℕ) (x radius : ℝ)
    (h : |q| / ((n : ℚ)+1) ≤ 1/2) (hx : |x-(q : ℝ)| ≤ radius) :
    |Real.cos x - ((trigPoly q n).1 : ℝ)| ≤ (trigError q n : ℝ)+radius ∧
    |Real.sin x - ((trigPoly q n).2 : ℝ)| ≤ (trigError q n : ℝ)+radius := by
  obtain ⟨hc, hs⟩ := trig_poly_sound q n h
  constructor
  · calc
      _ ≤ |Real.cos x - Real.cos q| +
          |Real.cos q - ((trigPoly q n).1 : ℝ)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith [(Real.abs_cos_sub_cos_le x q).trans hx]
  · calc
      _ ≤ |Real.sin x - Real.sin q| +
          |Real.sin q - ((trigPoly q n).2 : ℝ)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith [(Real.abs_sin_sub_sin_le x q).trans hx]

-- Exact range reduction by repeated angle doubling. The certificate can
-- clamp approximate centers to [-1,1] and round them outward at each
-- step; the 4e bound is uniform in the original angle.
private theorem product_error (a b c d e : ℝ)
    (ha : |a| ≤ 1) (hd : |d| ≤ 1)
    (h1 : |a-c| ≤ e) (h2 : |b-d| ≤ e) :
    |a*b-c*d| ≤ 2*e := by
  have hA : |a| * |b-d| ≤ e := by
    calc
      _ ≤ 1 * |b-d| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ ≤ e := by simpa using h2
  have hB : |a-c| * |d| ≤ e := by
    calc
      _ ≤ |a-c| * 1 := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ ≤ e := by simpa using h1
  calc
    |a*b-c*d| = |a*(b-d)+(a-c)*d| := by congr 1; ring
    _ ≤ |a*(b-d)| + |(a-c)*d| := abs_add_le _ _
    _ = |a| * |b-d| + |a-c| * |d| := by rw [abs_mul, abs_mul]
    _ ≤ 2*e := by linarith

theorem trig_double_step (x c s e : ℝ)
    (hc : |Real.cos x-c| ≤ e) (hs : |Real.sin x-s| ≤ e)
    (hcb : |c| ≤ 1) :
    |Real.cos (2*x)-(2*c^2-1)| ≤ 4*e ∧
      |Real.sin (2*x)-2*s*c| ≤ 4*e := by
  have hcc := product_error (Real.cos x) (Real.cos x) c c e
    (Real.abs_cos_le_one x) hcb hc hc
  have hsc := product_error (Real.sin x) (Real.cos x) s c e
    (Real.abs_sin_le_one x) hcb hs hc
  constructor
  · rw [Real.cos_two_mul]
    calc
      _ = |2*(Real.cos x*Real.cos x-c*c)| := by congr 1; ring
      _ = 2*|Real.cos x*Real.cos x-c*c| := by rw [abs_mul]; norm_num
      _ ≤ _ := by linarith
  · rw [Real.sin_two_mul]
    calc
      _ = |2*(Real.sin x*Real.cos x-s*c)| := by congr 1; ring
      _ = 2*|Real.sin x*Real.cos x-s*c| := by rw [abs_mul]; norm_num
      _ ≤ _ := by linarith

-- Principal branch test using only a coarse angle bound and positivity of
-- its certified cosine. This permits endpoint atan checks near pi/2.
theorem principal_of_cos_pos (a : ℝ) (ha : |a| ≤ 2) (hc : 0 < Real.cos a) :
    -(Real.pi/2) < a ∧ a < Real.pi/2 := by
  have hab := abs_le.mp ha
  have hp := Real.two_le_pi
  constructor
  · by_contra! h
    have hneg := Real.cos_nonpos_of_pi_div_two_le_of_le
      (x := -a) (by linarith) (by linarith)
    rw [Real.cos_neg] at hneg
    linarith
  · by_contra! h
    have hneg := Real.cos_nonpos_of_pi_div_two_le_of_le
      (x := a) h (by linarith)
    linarith

theorem arctan_lower (a x : ℝ) (ha : |a| ≤ 2) (hc : 0 < Real.cos a)
    (h : Real.sin a ≤ x * Real.cos a) : a ≤ Real.arctan x := by
  obtain ⟨hl, hu⟩ := principal_of_cos_pos a ha hc
  rw [← Real.arctan_tan hl hu]
  apply Real.arctan_mono
  rw [Real.tan_eq_sin_div_cos]
  exact (div_le_iff₀ hc).2 h

theorem arctan_upper (a x : ℝ) (ha : |a| ≤ 2) (hc : 0 < Real.cos a)
    (h : x * Real.cos a ≤ Real.sin a) : Real.arctan x ≤ a := by
  obtain ⟨hl, hu⟩ := principal_of_cos_pos a ha hc
  rw [← Real.arctan_tan hl hu]
  apply Real.arctan_mono
  rw [Real.tan_eq_sin_div_cos]
  exact (le_div_iff₀ hc).2 h

-- Fully rational tests of the two endpoint inequalities for arctangent.
-- The sign of x matters when selecting a cosine enclosure.
def atanLowerCheck (x a : ℚ) (n : ℕ) : Bool :=
  let c := (trigPoly a n).1
  let s := (trigPoly a n).2
  let e := trigError a n
  decide (|a| ≤ 2 ∧ |a| / ((n : ℚ)+1) ≤ 1/2 ∧
    0 < c-e ∧ s+e ≤ x * (if 0 ≤ x then c-e else c+e))

def atanUpperCheck (x a : ℚ) (n : ℕ) : Bool :=
  let c := (trigPoly a n).1
  let s := (trigPoly a n).2
  let e := trigError a n
  decide (|a| ≤ 2 ∧ |a| / ((n : ℚ)+1) ≤ 1/2 ∧
    0 < c-e ∧ x * (if 0 ≤ x then c+e else c-e) ≤ s-e)

theorem atan_lower_check_sound (x a : ℚ) (n : ℕ)
    (h : atanLowerCheck x a n = true) : (a : ℝ) ≤ Real.arctan x := by
  unfold atanLowerCheck at h
  obtain ⟨ha, hn, hpos, htest⟩ := of_decide_eq_true h
  obtain ⟨hc, hs⟩ := trig_poly_sound a n hn
  have haR : |(a : ℝ)| ≤ 2 := by exact_mod_cast ha
  have hp : 0 < ((trigPoly a n).1 : ℝ) - (trigError a n : ℝ) := by
    exact_mod_cast hpos
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  obtain ⟨_, hs2⟩ := abs_le.mp hs
  apply arctan_lower _ _ haR (by linarith)
  by_cases hx : 0 ≤ x
  · have hxR : 0 ≤ (x : ℝ) := by exact_mod_cast hx
    simp only [hx, ↓reduceIte] at htest
    have ht : ((trigPoly a n).2 : ℝ) + (trigError a n : ℝ) ≤
        (x : ℝ) * (((trigPoly a n).1 : ℝ) - (trigError a n : ℝ)) := by
      exact_mod_cast htest
    exact (by linarith : Real.sin a ≤ ((trigPoly a n).2 : ℝ) + (trigError a n : ℝ)).trans
      (ht.trans (mul_le_mul_of_nonneg_left (by linarith) hxR))
  · have hxR : (x : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hx)
    simp only [hx, ↓reduceIte] at htest
    have ht : ((trigPoly a n).2 : ℝ) + (trigError a n : ℝ) ≤
        (x : ℝ) * (((trigPoly a n).1 : ℝ) + (trigError a n : ℝ)) := by
      exact_mod_cast htest
    exact (by linarith : Real.sin a ≤ ((trigPoly a n).2 : ℝ) + (trigError a n : ℝ)).trans
      (ht.trans (mul_le_mul_of_nonpos_left (by linarith) hxR))

theorem atan_upper_check_sound (x a : ℚ) (n : ℕ)
    (h : atanUpperCheck x a n = true) : Real.arctan x ≤ (a : ℝ) := by
  unfold atanUpperCheck at h
  obtain ⟨ha, hn, hpos, htest⟩ := of_decide_eq_true h
  obtain ⟨hc, hs⟩ := trig_poly_sound a n hn
  have haR : |(a : ℝ)| ≤ 2 := by exact_mod_cast ha
  have hp : 0 < ((trigPoly a n).1 : ℝ) - (trigError a n : ℝ) := by
    exact_mod_cast hpos
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  obtain ⟨hs1, _⟩ := abs_le.mp hs
  apply arctan_upper _ _ haR (by linarith)
  by_cases hx : 0 ≤ x
  · have hxR : 0 ≤ (x : ℝ) := by exact_mod_cast hx
    simp only [hx, ↓reduceIte] at htest
    have ht : (x : ℝ) * (((trigPoly a n).1 : ℝ) + (trigError a n : ℝ)) ≤
        ((trigPoly a n).2 : ℝ) - (trigError a n : ℝ) := by
      exact_mod_cast htest
    exact (mul_le_mul_of_nonneg_left (by linarith) hxR).trans
      (ht.trans (by linarith))
  · have hxR : (x : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hx)
    simp only [hx, ↓reduceIte] at htest
    have ht : (x : ℝ) * (((trigPoly a n).1 : ℝ) - (trigError a n : ℝ)) ≤
        ((trigPoly a n).2 : ℝ) - (trigError a n : ℝ) := by
      exact_mod_cast htest
    exact (mul_le_mul_of_nonpos_left (by linarith) hxR).trans
      (ht.trans (by linarith))

-- Small closed, kernel-reducible acceptance checks. These are examples,
-- not the large #160 certificate.
example : sqrtCheck 2 (1414213/1000000) (1414214/1000000) = true := by
  norm_num [sqrtCheck]
example : logCheck 2 (6931/10000) (6932/10000) 12 1 = true := by
  norm_num [logCheck, expBounds, positiveExpBounds, expUpper, expPoly, Finset.sum_range_succ, Nat.factorial]
example : logCheck (1/2) (-6932/10000) (-6931/10000) 12 1 = true := by
  norm_num [logCheck, expBounds, positiveExpBounds, expUpper, expPoly, Finset.sum_range_succ, Nat.factorial]
example : atanLowerCheck 1 (7853/10000) 12 = true := by
  norm_num [atanLowerCheck, trigPoly, imagTerm, trigError, Nat.factorial]
example : atanUpperCheck 1 (7854/10000) 12 = true := by
  norm_num [atanUpperCheck, trigPoly, imagTerm, trigError, Nat.factorial]
example : atanLowerCheck (-1) (-7854/10000) 12 = true := by
  norm_num [atanLowerCheck, trigPoly, imagTerm, trigError, Nat.factorial]
example : atanUpperCheck (-1) (-7853/10000) 12 = true := by
  norm_num [atanUpperCheck, trigPoly, imagTerm, trigError, Nat.factorial]

end Swarm.BBFM7.RationalTranscendentals
