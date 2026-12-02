import Swarm.Contributions.BBFM7SingleGeometricLedger
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Real-to-rational soundness for all directed rounding, exponential,
Gaussian moment, Gaussian tail, and high-frequency volume primitives in
`SingleGeometricLedger`. -/

open MeasureTheory Finset
open scoped BigOperators Interval

namespace Swarm.BBFM7.ModerateRationalBounds
open SingleGeometricLedger
noncomputable section

lemma down_le_real (x : ℚ) : (down x : ℝ) ≤ (x : ℝ) := by
  exact_mod_cast down_le x

lemma le_up_real (x : ℚ) : (x : ℝ) ≤ (up x : ℝ) := by
  exact_mod_cast le_up x

lemma sl_nonneg (x : ℚ) : (0 : ℝ) ≤ (sl x : ℝ) := by
  unfold sl
  push_cast
  positivity

lemma su_nonneg (x : ℚ) : (0 : ℝ) ≤ (su x : ℝ) := by
  unfold su
  push_cast
  have h := sl_nonneg x
  positivity

lemma sl_sq_le (x : ℚ) (hx : 0 ≤ x) : ((sl x : ℝ))^2 ≤ (x : ℝ) := by
  have hq : (sl x)^2 ≤ x := by
    unfold sl
    have hden : (0 : ℚ) < (x.den : ℚ) := Nat.cast_pos.mpr x.den_pos
    have hnum : (x.num.toNat : ℚ) = (x.num : ℚ) := by
      have h0 : 0 ≤ x.num := Rat.num_nonneg.mpr hx
      exact_mod_cast Int.toNat_of_nonneg h0
    have hx_eq : x = (x.num.toNat : ℚ) / (x.den : ℚ) := by
      rw [hnum]
      exact (Rat.num_div_den x).symm
    have hsq_nat : (Nat.sqrt (x.num.toNat * grid * grid / x.den)) ^ 2 ≤
        x.num.toNat * grid * grid / x.den := by
      simpa [sq] using Nat.sqrt_le (x.num.toNat * grid * grid / x.den)
    have hsq : ((Nat.sqrt (x.num.toNat * grid * grid / x.den) : ℕ) : ℚ)^2 ≤
        ((x.num.toNat * grid * grid / x.den : ℕ) : ℚ) := by
      exact_mod_cast hsq_nat
    have hdiv : ((x.num.toNat * grid * grid / x.den : ℕ) : ℚ) ≤
        ((x.num.toNat * grid * grid : ℕ) : ℚ) / (x.den : ℚ) := by
      rw [le_div_iff₀ hden]
      exact_mod_cast Nat.div_mul_le_self (x.num.toNat * grid * grid) x.den
    have hg : (0 : ℚ) < (grid : ℚ) := by norm_num [grid]
    rw [div_pow, div_le_iff₀ (pow_pos hg 2)]
    calc
      ((Nat.sqrt (x.num.toNat * grid * grid / x.den) : ℕ) : ℚ) ^ 2
        ≤ ((x.num.toNat * grid * grid / x.den : ℕ) : ℚ) := hsq
      _ ≤ ((x.num.toNat * grid * grid : ℕ) : ℚ) / (x.den : ℚ) := hdiv
      _ = x * (grid : ℚ) ^ 2 := by
        conv_rhs => rw [hx_eq]
        push_cast
        ring
  exact_mod_cast hq

lemma sl_le_sqrt (x : ℚ) (hx : 0 ≤ x) : (sl x : ℝ) ≤ Real.sqrt (x : ℝ) := by
  rw [← Real.sqrt_sq (sl_nonneg x)]
  exact Real.sqrt_le_sqrt (sl_sq_le x hx)

lemma le_su_sq (x : ℚ) (hx : 0 ≤ x) : (x : ℝ) ≤ ((su x : ℝ))^2 := by
  have hq : x ≤ (su x)^2 := by
    unfold su sl
    have hden : (0 : ℚ) < (x.den : ℚ) := Nat.cast_pos.mpr x.den_pos
    have hnum : (x.num.toNat : ℚ) = (x.num : ℚ) := by
      have h0 : 0 ≤ x.num := Rat.num_nonneg.mpr hx
      exact_mod_cast Int.toNat_of_nonneg h0
    have hx_eq : x = (x.num.toNat : ℚ) / (x.den : ℚ) := by
      rw [hnum]
      exact (Rat.num_div_den x).symm
    have hlt : x.num.toNat * grid * grid / x.den <
        (Nat.sqrt (x.num.toNat * grid * grid / x.den) + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt (x.num.toNat * grid * grid / x.den)
    have hle_nat : x.num.toNat * grid * grid / x.den + 1 ≤
        (Nat.sqrt (x.num.toNat * grid * grid / x.den) + 1) ^ 2 := hlt
    have hdiv_lt : (x.num.toNat * grid * grid : ℚ) / (x.den : ℚ) <
        ((x.num.toNat * grid * grid / x.den : ℕ) : ℚ) + 1 := by
      rw [div_lt_iff₀ hden]
      have hdm : x.num.toNat * grid * grid <
          (x.num.toNat * grid * grid / x.den + 1) * x.den := by
        have := Nat.div_add_mod (x.num.toNat * grid * grid) x.den
        have hm := Nat.mod_lt (x.num.toNat * grid * grid) x.den_pos
        nlinarith
      exact_mod_cast hdm
    have hg : (0 : ℚ) < (grid : ℚ) := by norm_num [grid]
    have hcomb : (Nat.sqrt (x.num.toNat * grid * grid / x.den) : ℚ) / (grid : ℚ) +
        1 / (grid : ℚ) =
        (((Nat.sqrt (x.num.toNat * grid * grid / x.den) + 1 : ℕ) : ℚ)) / (grid : ℚ) := by
      push_cast
      ring
    rw [hcomb, div_pow, le_div_iff₀ (pow_pos hg 2)]
    calc
      x * (grid : ℚ) ^ 2 = (x.num.toNat * grid * grid : ℚ) / (x.den : ℚ) := by
        conv_lhs => rw [hx_eq]
        ring
      _ ≤ ((x.num.toNat * grid * grid / x.den : ℕ) : ℚ) + 1 := hdiv_lt.le
      _ ≤ (((Nat.sqrt (x.num.toNat * grid * grid / x.den) + 1 : ℕ) : ℚ)) ^ 2 := by
        exact_mod_cast hle_nat
  exact_mod_cast hq

lemma sqrt_le_su (x : ℚ) (hx : 0 ≤ x) : Real.sqrt (x : ℝ) ≤ (su x : ℝ) := by
  rw [← Real.sqrt_sq (su_nonneg x)]
  exact Real.sqrt_le_sqrt (le_su_sq x hx)

lemma sumQ_foldl_eq (xs : List ℚ) (acc : ℚ) :
    xs.foldl (· + ·) acc = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    ring

lemma sumQ_eq_sum (xs : List ℚ) : sumQ xs = xs.sum := by
  unfold sumQ
  rw [sumQ_foldl_eq, zero_add]

lemma sumQ_map_range_real (n : ℕ) (f : ℕ → ℚ) :
    (sumQ ((List.range n).map f) : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  rw [sumQ_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, Rat.cast_add, ih]

lemma exp_neg_le_foldl_sq (n : ℕ) (p : ℚ) (y : ℝ)
    (hy : 0 ≤ y) (hp : Real.exp (-y) ≤ (p : ℝ)) :
    Real.exp (-((2 : ℝ) ^ n * y)) ≤
      (((List.range n).foldl (fun q _ => up (q * q)) p : ℚ) : ℝ) := by
  induction n generalizing p y with
  | zero => simpa using hp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hih := ih p y hy hp
    have h0 : 0 ≤ Real.exp (-((2 : ℝ) ^ n * y)) := (Real.exp_pos _).le
    have hsq : Real.exp (-((2 : ℝ) ^ (n + 1) * y)) ≤
        ((((List.range n).foldl (fun q _ => up (q * q)) p : ℚ) : ℝ)) ^ 2 := by
      have he : Real.exp (-((2 : ℝ) ^ (n + 1) * y)) =
          (Real.exp (-((2 : ℝ) ^ n * y))) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [he]
      exact pow_le_pow_left₀ h0 hih 2
    have hup : ((((List.range n).foldl (fun q _ => up (q * q)) p : ℚ) : ℝ)) ^ 2 ≤
        ((up (((List.range n).foldl (fun q _ => up (q * q)) p) *
          ((List.range n).foldl (fun q _ => up (q * q)) p)) : ℚ) : ℝ) := by
      have := le_up_real (((List.range n).foldl (fun q _ => up (q * q)) p) *
        ((List.range n).foldl (fun q _ => up (q * q)) p))
      push_cast at this
      simpa [sq] using this
    exact hsq.trans hup

lemma exp_neg_le_expUpper (x : ℚ) (hx : 0 ≤ x) :
    Real.exp (-(x : ℝ)) ≤ (expUpper x : ℝ) := by
  unfold expUpper
  have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hy : 0 ≤ (x : ℝ) / (2 : ℝ) ^ 32 := by positivity
  have hbase : Real.exp (-((x : ℝ) / (2 : ℝ) ^ 32)) ≤
      ((up (1 / (1 + x / 2 ^ 32)) : ℚ) : ℝ) := by
    have h1 : Real.exp (-((x : ℝ) / (2 : ℝ) ^ 32)) ≤ 1 / (1 + (x : ℝ) / (2 : ℝ) ^ 32) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp ((x : ℝ) / (2 : ℝ) ^ 32)])
    have h2 := le_up_real (1 / (1 + x / 2 ^ 32))
    push_cast at h2
    exact h1.trans h2
  have h := exp_neg_le_foldl_sq 32 (up (1 / (1 + x / 2 ^ 32))) ((x : ℝ) / (2 : ℝ) ^ 32) hy hbase
  have hmul : (2 : ℝ) ^ 32 * ((x : ℝ) / (2 : ℝ) ^ 32) = (x : ℝ) := by ring
  simpa [hmul] using h

lemma pi_lt_22_div_7 : Real.pi < (22 / 7 : ℝ) := by
  have := Real.pi_lt_d4
  linarith

lemma pi_gt_25_div_8 : (25 / 8 : ℝ) < Real.pi := by
  have := Real.pi_gt_d2
  linarith

/-! ### Gaussian moments and tails -/

lemma integral_Ioi_exp_neg_mul_sq (d : ℝ) (hd : 0 < d) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-d * t ^ 2) = Real.sqrt (Real.pi / (4 * d)) := by
  have hfull := integral_gaussian d
  have heven : ∫ t : ℝ, Real.exp (-d * t ^ 2) =
      2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-d * t ^ 2) := by
    have hint : Integrable (fun t : ℝ => Real.exp (-d * t ^ 2)) :=
      integrable_exp_neg_mul_sq hd
    have h1 := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
    rw [Set.compl_Ioi] at h1
    have hsym : ∫ t in Set.Iic (0 : ℝ), Real.exp (-d * t ^ 2) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-d * t ^ 2) := by
      have hmp := MeasureTheory.Measure.measurePreserving_neg (MeasureTheory.volume : MeasureTheory.Measure ℝ)
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext t; simp
      have hneg := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun t : ℝ => Real.exp (-d * t ^ 2)) (Set.Ioi (0 : ℝ))
      rw [hpre] at hneg
      have heq : ∫ t in Set.Iio (0 : ℝ), Real.exp (-d * (-t) ^ 2) =
          ∫ t in Set.Iio (0 : ℝ), Real.exp (-d * t ^ 2) := by
        congr 1; ext t; simp
      rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic, ← heq, hneg]
    linarith
  have hsq : Real.sqrt (Real.pi / d) / 2 = Real.sqrt (Real.pi / (4 * d)) := by
    rw [show Real.pi / (4 * d) = (Real.pi / d) / 4 by ring,
      Real.sqrt_div (by positivity : 0 ≤ Real.pi / d),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

lemma hasDerivAt_gauss_step (d : ℝ) (hd : 0 < d) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => -(x ^ (2 * k + 1) * Real.exp (-d * x ^ 2)) / (2 * d))
      (t ^ (2 * k + 2) * Real.exp (-d * t ^ 2) -
        ((2 * (k : ℝ) + 1) / (2 * d)) * (t ^ (2 * k) * Real.exp (-d * t ^ 2))) t := by
  have hd1 : HasDerivAt (fun x : ℝ => x ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t := by
    simpa using hasDerivAt_pow (2 * k + 1) t
  have hd2 : HasDerivAt (fun x : ℝ => Real.exp (-d * x ^ 2))
      (Real.exp (-d * t ^ 2) * (-d * (2 * t))) t := by
    have h := ((hasDerivAt_pow 2 t).const_mul (-d)).exp
    simpa [pow_one] using h
  have hneg := ((hd1.mul hd2).neg).div_const (2 * d)
  refine hneg.congr_deriv ?_
  push_cast
  have hpow : t ^ (2 * k + 2) = t ^ (2 * k + 1) * t := by rw [pow_succ]
  rw [hpow]
  field_simp [hd.ne']; ring

lemma intervalIntegral_gauss_step (d b : ℝ) (hd : 0 < d) (k : ℕ) :
    ∫ t in (0 : ℝ)..b, t ^ (2 * k + 2) * Real.exp (-d * t ^ 2) =
      ((2 * (k : ℝ) + 1) / (2 * d)) *
        (∫ t in (0 : ℝ)..b, t ^ (2 * k) * Real.exp (-d * t ^ 2)) -
      b ^ (2 * k + 1) * Real.exp (-d * b ^ 2) / (2 * d) := by
  let F : ℝ → ℝ := fun x => -(x ^ (2 * k + 1) * Real.exp (-d * x ^ 2)) / (2 * d)
  let g1 : ℝ → ℝ := fun t => t ^ (2 * k + 2) * Real.exp (-d * t ^ 2)
  let g2 : ℝ → ℝ := fun t => ((2 * (k : ℝ) + 1) / (2 * d)) * (t ^ (2 * k) * Real.exp (-d * t ^ 2))
  have hg1 : IntervalIntegrable g1 MeasureTheory.volume 0 b :=
    ((continuous_pow (2 * k + 2)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).intervalIntegrable 0 b
  have hg2 : IntervalIntegrable g2 MeasureTheory.volume 0 b :=
    (continuous_const.mul ((continuous_pow (2 * k)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))))).intervalIntegrable 0 b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (a := 0) (b := b)
    (fun x _ => hasDerivAt_gauss_step d hd k x)
    (hg1.sub hg2)
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  have hsplit : ∫ t in (0 : ℝ)..b, (g1 t - g2 t) =
      (∫ t in (0 : ℝ)..b, g1 t) - (∫ t in (0 : ℝ)..b, g2 t) :=
    intervalIntegral.integral_sub hg1 hg2
  have hconst : ∫ t in (0 : ℝ)..b, g2 t =
      ((2 * (k : ℝ) + 1) / (2 * d)) *
        (∫ t in (0 : ℝ)..b, t ^ (2 * k) * Real.exp (-d * t ^ 2)) :=
    intervalIntegral.integral_const_mul _ _
  have hF : F b = -(b ^ (2 * k + 1) * Real.exp (-d * b ^ 2) / (2 * d)) := by
    simp [F, neg_div]
  change ∫ t in (0 : ℝ)..b, (g1 t - g2 t) = F b at hftc
  rw [hsplit, hconst, hF] at hftc
  linarith

lemma intervalIntegral_gauss_step_le (d b : ℝ) (hd : 0 < d) (hb : 0 ≤ b) (k : ℕ) :
    ∫ t in (0 : ℝ)..b, t ^ (2 * k + 2) * Real.exp (-d * t ^ 2) ≤
      ((2 * (k : ℝ) + 1) / (2 * d)) *
        (∫ t in (0 : ℝ)..b, t ^ (2 * k) * Real.exp (-d * t ^ 2)) := by
  rw [intervalIntegral_gauss_step d b hd k]
  have hnn : 0 ≤ b ^ (2 * k + 1) * Real.exp (-d * b ^ 2) / (2 * d) := by positivity
  linarith

lemma intervalIntegral_gauss_0_le (d b : ℝ) (hd : 0 < d) (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..b, Real.exp (-d * t ^ 2) ≤ Real.sqrt (Real.pi / (4 * d)) := by
  rw [← integral_Ioi_exp_neg_mul_sq d hd, intervalIntegral.integral_of_le hb]
  exact setIntegral_mono_set (integrable_exp_neg_mul_sq hd).integrableOn
    (ae_of_all _ (fun t => (Real.exp_pos _).le))
    (Filter.Eventually.of_forall (fun t ht => ht.1))

lemma intervalIntegral_gauss_le_gaussianI_foldl (d init : ℚ) (hd : 0 < d) (b : ℝ) (hb : 0 ≤ b)
    (hinit : ∫ t in (0 : ℝ)..b, Real.exp (-(d : ℝ) * t ^ 2) ≤ (init : ℝ)) (n : ℕ) :
    ∫ t in (0 : ℝ)..b, t ^ (2 * n) * Real.exp (-(d : ℝ) * t ^ 2) ≤
      (((List.range n).foldl (fun (v : ℚ) (k : ℕ) => up (v * (2 * (k : ℚ) + 1) / (2 * d)))
        init : ℚ) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  induction n with
  | zero =>
    simpa only [mul_zero, pow_zero, one_mul, List.range_zero, List.foldl_nil] using hinit
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hstep := intervalIntegral_gauss_step_le (d : ℝ) b hdR hb k
    let v : ℚ := (List.range k).foldl (fun (v : ℚ) (j : ℕ) => up (v * (2 * (j : ℚ) + 1) / (2 * d))) init
    change ∫ t in (0 : ℝ)..b, t ^ (2 * k) * Real.exp (-(d : ℝ) * t ^ 2) ≤ (v : ℝ) at ih
    have hmul : ((2 * (k : ℝ) + 1) / (2 * (d : ℝ))) *
        (∫ t in (0 : ℝ)..b, t ^ (2 * k) * Real.exp (-(d : ℝ) * t ^ 2)) ≤
        (v : ℝ) * (2 * (k : ℝ) + 1) / (2 * (d : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left ih
        (show (0 : ℝ) ≤ (2 * (k : ℝ) + 1) / (2 * (d : ℝ)) by positivity)
      linarith [show ((2 * (k : ℝ) + 1) / (2 * (d : ℝ))) * (v : ℝ) =
        (v : ℝ) * (2 * (k : ℝ) + 1) / (2 * (d : ℝ)) by ring]
    have hup := le_up_real (v * (2 * (k : ℚ) + 1) / (2 * d))
    push_cast at hup
    have h2k : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [h2k]
    exact hstep.trans (hmul.trans hup)

lemma list_bind_pure_eq_map (xs : List ℕ) :
    (do let a ← xs; pure (a : ℚ)) = xs.map (fun a : ℕ => (a : ℚ)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (List.cons (a : ℚ)) ih

lemma intervalIntegral_gauss_le_gaussianI (d : ℚ) (hd : 0 < d) (b : ℝ) (hb : 0 ≤ b) (n : ℕ) :
    ∫ t in (0 : ℝ)..b, t ^ (2 * n) * Real.exp (-(d : ℝ) * t ^ 2) ≤
      (gaussianI d (2 * n) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hinit : ∫ t in (0 : ℝ)..b, Real.exp (-(d : ℝ) * t ^ 2) ≤
      (su ((22 / 7 : ℚ) / (4 * d)) : ℝ) := by
    calc
      ∫ t in (0 : ℝ)..b, Real.exp (-(d : ℝ) * t ^ 2)
        ≤ Real.sqrt (Real.pi / (4 * (d : ℝ))) := intervalIntegral_gauss_0_le d b hdR hb
      _ ≤ Real.sqrt (((22 / 7 : ℚ) / (4 * d) : ℚ) : ℝ) := by
        apply Real.sqrt_le_sqrt
        push_cast
        exact div_le_div_of_nonneg_right pi_lt_22_div_7.le (by positivity)
      _ ≤ (su ((22 / 7 : ℚ) / (4 * d)) : ℝ) :=
        sqrt_le_su _ (by positivity)
  rw [gaussianI, show 2 * n / 2 = n by omega, list_bind_pure_eq_map, List.foldl_map]
  exact intervalIntegral_gauss_le_gaussianI_foldl d (su ((22 / 7 : ℚ) / (4 * d))) hd b hb hinit n

lemma hasDerivAt_exp_tail_poly (c b t : ℝ) (hc : 0 < c) :
    HasDerivAt (fun x : ℝ => -Real.exp (-c * (x - b)) * (x ^ 2 / c + 2 * x / c ^ 2 + 2 / c ^ 3))
      (t ^ 2 * Real.exp (-c * (t - b))) t := by
  have he : HasDerivAt (fun x : ℝ => -Real.exp (-c * (x - b)))
      (-(Real.exp (-c * (t - b)) * (-c * 1))) t := by
    have h1 : HasDerivAt (fun x : ℝ => -c * (x - b)) (-c * 1) t :=
      ((hasDerivAt_id t).sub_const b).const_mul (-c)
    exact (h1.exp).neg
  have hp : HasDerivAt (fun x : ℝ => x ^ 2 / c + 2 * x / c ^ 2 + 2 / c ^ 3)
      (2 * t / c + 2 / c ^ 2 + 0) t := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / c) (2 * t / c) t := by
      simpa [pow_one] using (hasDerivAt_pow 2 t).div_const c
    have h2 : HasDerivAt (fun x : ℝ => 2 * x / c ^ 2) (2 / c ^ 2) t := by
      simpa using (((hasDerivAt_id t).const_mul 2).div_const (c ^ 2))
    exact (h1.add h2).add (hasDerivAt_const t (2 / c ^ 3))
  refine (he.mul hp).congr_deriv ?_
  field_simp [hc.ne']
  ring

lemma intervalIntegral_gauss_tail_le_real (d b T : ℝ) (hd : 0 < d) (hb : 0 < b) (hT : b ≤ T) :
    ∫ t in b..T, t ^ 2 * Real.exp (-d * t ^ 2) ≤
      Real.exp (-d * b ^ 2) * (b ^ 2 / (2 * d * b) + 2 * b / (2 * d * b) ^ 2 + 2 / (2 * d * b) ^ 3) := by
  let c := 2 * d * b
  have hc : 0 < c := by positivity
  have hpt : ∀ t ∈ Set.uIcc b T,
      t ^ 2 * Real.exp (-d * t ^ 2) ≤
        Real.exp (-d * b ^ 2) * (t ^ 2 * Real.exp (-c * (t - b))) := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have hexp : -d * t ^ 2 ≤ -d * b ^ 2 + (-c * (t - b)) := by
      dsimp [c]
      nlinarith [sq_nonneg (t - b)]
    calc
      t ^ 2 * Real.exp (-d * t ^ 2)
        ≤ t ^ 2 * Real.exp (-d * b ^ 2 + (-c * (t - b))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (sq_nonneg t)
      _ = Real.exp (-d * b ^ 2) * (t ^ 2 * Real.exp (-c * (t - b))) := by
        rw [Real.exp_add]; ring
  have hle : ∫ t in b..T, t ^ 2 * Real.exp (-d * t ^ 2) ≤
      Real.exp (-d * b ^ 2) * ∫ t in b..T, t ^ 2 * Real.exp (-c * (t - b)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hT
    · exact ((continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).intervalIntegrable b T
    · exact (continuous_const.mul ((continuous_pow 2).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))))).intervalIntegrable b T
    · intro t ht
      exact hpt t (by rwa [Set.uIcc_of_le hT])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := b) (b := T)
    (fun x _ => hasDerivAt_exp_tail_poly c b x hc)
    (((continuous_pow 2).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable b T)
  have hTnonneg : 0 ≤ Real.exp (-(c * (T - b))) * (T ^ 2 / c + 2 * T / c ^ 2 + 2 / c ^ 3) := by
    have hT0 : 0 ≤ T := hb.le.trans hT
    positivity
  have hint_le : ∫ t in b..T, t ^ 2 * Real.exp (-c * (t - b)) ≤
      b ^ 2 / c + 2 * b / c ^ 2 + 2 / c ^ 3 := by
    rw [hftc]
    simp only [sub_self, mul_zero, Real.exp_zero, neg_mul, one_mul, sub_neg_eq_add]
    linarith
  exact hle.trans (mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le)

lemma intervalIntegral_gauss_tail_le (d b : ℚ) (hd : 0 < d) (hb : 0 < b)
    (b' T : ℝ) (hb' : (b : ℝ) ≤ b') (hT : b' ≤ T) :
    ∫ t in b'..T, t ^ 2 * Real.exp (-(d : ℝ) * t ^ 2) ≤ (gaussianTail d b : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hcont : Continuous (fun t : ℝ => t ^ 2 * Real.exp (-(d : ℝ) * t ^ 2)) :=
    (continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hsub : ∫ t in b'..T, t ^ 2 * Real.exp (-(d : ℝ) * t ^ 2) ≤
      ∫ t in (b : ℝ)..T, t ^ 2 * Real.exp (-(d : ℝ) * t ^ 2) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (b : ℝ) b')
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) b' T)
    have hnn : 0 ≤ ∫ t in (b : ℝ)..b', t ^ 2 * Real.exp (-(d : ℝ) * t ^ 2) :=
      intervalIntegral.integral_nonneg hb' (fun t _ => by positivity)
    linarith
  have htail := intervalIntegral_gauss_tail_le_real (d : ℝ) (b : ℝ) T hdR hbR (hb'.trans hT)
  have hexp : Real.exp (-(d : ℝ) * (b : ℝ) ^ 2) ≤ (expUpper (d * b * b) : ℝ) := by
    have h := exp_neg_le_expUpper (d * b * b) (by positivity)
    push_cast at h
    convert h using 2
    ring
  have hpoly : 0 ≤ (b : ℝ) ^ 2 / (2 * (d : ℝ) * (b : ℝ)) +
      2 * (b : ℝ) / (2 * (d : ℝ) * (b : ℝ)) ^ 2 + 2 / (2 * (d : ℝ) * (b : ℝ)) ^ 3 := by
    positivity
  have hup := le_up_real (expUpper (d * b * b) *
    (b * b / (2 * d * b) + 2 * b / (2 * d * b) ^ 2 + 2 / (2 * d * b) ^ 3))
  unfold gaussianTail
  calc
    ∫ t in b'..T, t ^ 2 * Real.exp (-(d : ℝ) * t ^ 2)
      ≤ ∫ t in (b : ℝ)..T, t ^ 2 * Real.exp (-(d : ℝ) * t ^ 2) := hsub
    _ ≤ Real.exp (-(d : ℝ) * (b : ℝ) ^ 2) *
        ((b : ℝ) ^ 2 / (2 * (d : ℝ) * (b : ℝ)) +
          2 * (b : ℝ) / (2 * (d : ℝ) * (b : ℝ)) ^ 2 +
          2 / (2 * (d : ℝ) * (b : ℝ)) ^ 3) := htail
    _ ≤ (expUpper (d * b * b) : ℝ) *
        ((b : ℝ) ^ 2 / (2 * (d : ℝ) * (b : ℝ)) +
          2 * (b : ℝ) / (2 * (d : ℝ) * (b : ℝ)) ^ 2 +
          2 / (2 * (d : ℝ) * (b : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_right hexp hpoly
    _ ≤ _ := by
      push_cast at hup
      convert hup using 1
      ring

/-- Main Gaussian lower bound on `[0, b']`:
`∫_0^{b'} t^2 exp(-t^2/2) dt ≥ 5/4 - gaussianTail (1/2) b` for `0 < b ≤ b'`. -/
lemma main_gaussian_lower (b : ℚ) (hb : 0 < b) (b' : ℝ) (hb' : (b : ℝ) ≤ b') :
    (5 / 4 : ℝ) - (gaussianTail (1 / 2) b : ℝ) ≤
      ∫ t in (0 : ℝ)..b', t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  have hmain_full : (5 / 4 : ℝ) < Real.sqrt (Real.pi / 2) := by
    have h54 : (5 / 4 : ℝ) = Real.sqrt ((5 / 4 : ℝ) ^ 2) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)).symm
    rw [h54]
    apply Real.sqrt_lt_sqrt (by positivity)
    linarith [pi_gt_25_div_8]
  have hlim : Filter.Tendsto
      (fun T : ℝ => ∫ t in (0 : ℝ)..T, Real.exp (-(1 / 2 : ℝ) * t ^ 2))
      Filter.atTop (nhds (Real.sqrt (Real.pi / 2))) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
      Filter.tendsto_id
    have h2 := integral_Ioi_exp_neg_mul_sq (1 / 2) (by norm_num)
    rw [show 4 * (1 / 2 : ℝ) = 2 by norm_num] at h2
    rwa [h2] at h1
  have hlim2 : Filter.Tendsto (fun T : ℝ => T * Real.exp (-(1 / 2 : ℝ) * T ^ 2))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun T : ℝ => (1 : ℝ) / ((1 / 2 : ℝ) * T)) Filter.atTop (nhds 0) := by
      have := tendsto_const_nhds (x := (2 : ℝ)).div_atTop Filter.tendsto_id
      refine this.congr (fun T => by dsimp; field_simp)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp : 1 + (1 / 2 : ℝ) * T ^ 2 ≤ Real.exp ((1 / 2 : ℝ) * T ^ 2) := by
      linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * T ^ 2)]
    have hmul : (1 / 2 : ℝ) * T ^ 2 ≤ Real.exp ((1 / 2 : ℝ) * T ^ 2) := by linarith
    rw [show -(1 / 2 : ℝ) * T ^ 2 = -((1 / 2 : ℝ) * T ^ 2) by ring, Real.exp_neg]
    calc
      T * (Real.exp ((1 / 2 : ℝ) * T ^ 2))⁻¹
        ≤ T * ((1 / 2 : ℝ) * T ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hmul) hT.le
      _ = 1 / ((1 / 2 : ℝ) * T) := by field_simp [hT.ne']
  have hsub_lim : Filter.Tendsto
      (fun T : ℝ => (∫ t in (0 : ℝ)..T, Real.exp (-(1 / 2 : ℝ) * t ^ 2)) -
        T * Real.exp (-(1 / 2 : ℝ) * T ^ 2))
      Filter.atTop (nhds (Real.sqrt (Real.pi / 2))) := by
    simpa using hlim.sub hlim2
  have hev : ∀ᶠ T : ℝ in Filter.atTop,
      (5 / 4 : ℝ) < (∫ t in (0 : ℝ)..T, Real.exp (-(1 / 2 : ℝ) * t ^ 2)) -
        T * Real.exp (-(1 / 2 : ℝ) * T ^ 2) :=
    hsub_lim.eventually (Ioi_mem_nhds hmain_full)
  obtain ⟨T, hTgt, hTb⟩ := (hev.and (Filter.eventually_ge_atTop b')).exists
  have hstep := intervalIntegral_gauss_step (1 / 2) T (by norm_num) 0
  simp only [mul_zero, pow_zero, one_mul, Nat.cast_zero, zero_add, pow_one] at hstep
  have hstep' : ∫ t in (0 : ℝ)..T, t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) =
      (∫ t in (0 : ℝ)..T, Real.exp (-(1 / 2 : ℝ) * t ^ 2)) -
        T * Real.exp (-(1 / 2 : ℝ) * T ^ 2) := by
    have h2 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
    simpa [h2] using hstep
  have hcont : Continuous (fun t : ℝ => t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
    (continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) b')
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) b' T)
  have htail := intervalIntegral_gauss_tail_le (1 / 2) b (by norm_num) hb b' T hb' hTb
  linarith

/-- High-frequency volume bound: `m^(3/2) exp(-c*m)` is decreasing for `m ≥ M` when `2 ≤ c*M`. -/
lemma volume_decay (c M m : ℝ) (hM : 0 < M) (hm : M ≤ m) (hc : 2 ≤ c * M) :
    Real.exp (-c * m) * (Real.sqrt m) ^ 3 ≤ Real.exp (-c * M) * (Real.sqrt M) ^ 3 := by
  have hm0 : 0 < m := hM.trans_le hm
  have hc0 : 0 < c := by nlinarith
  let x := (m - M) / M
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hm) hM.le
  have hratio : m / M = 1 + x := by dsimp [x]; field_simp [hM.ne']; ring
  have h1 : (1 + x) ^ 3 ≤ Real.exp (3 * x) := by
    have hexp1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h := pow_le_pow_left₀ (by linarith) hexp1 3
    rwa [← Real.exp_nat_mul] at h
  have h2 : Real.exp (3 * x) ≤ Real.exp (2 * c * (m - M)) := by
    apply Real.exp_le_exp.mpr
    have hxm : 2 * c * (m - M) = 2 * (c * M) * x := by dsimp [x]; field_simp [hM.ne']
    rw [hxm]
    nlinarith
  have h3 : (m / M) ^ 3 ≤ Real.exp (2 * c * (m - M)) := by
    rw [hratio]; exact h1.trans h2
  have hsqrt : (Real.sqrt m / Real.sqrt M) ^ 3 ≤ Real.exp (c * (m - M)) := by
    have hsq : ((Real.sqrt m / Real.sqrt M) ^ 3) ^ 2 ≤ (Real.exp (c * (m - M))) ^ 2 := by
      have hlhs : ((Real.sqrt m / Real.sqrt M) ^ 3) ^ 2 = (m / M) ^ 3 := by
        rw [div_pow, div_pow, ← pow_mul, ← pow_mul, show 3 * 2 = 2 * 3 by norm_num,
          pow_mul, pow_mul, Real.sq_sqrt hm0.le, Real.sq_sqrt hM.le, div_pow]
      have hrhs : (Real.exp (c * (m - M))) ^ 2 = Real.exp (2 * c * (m - M)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hlhs, hrhs]
      exact h3
    nlinarith [sq_nonneg ((Real.sqrt m / Real.sqrt M) ^ 3 - Real.exp (c * (m - M))),
      show 0 ≤ (Real.sqrt m / Real.sqrt M) ^ 3 by positivity, Real.exp_pos (c * (m - M))]
  have hdiv := (div_le_iff₀ (pow_pos (Real.sqrt_pos.mpr hM) 3)).mp (by simpa [div_pow] using hsqrt)
  have hmul := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos (-c * m)).le
  have hexp_eq : Real.exp (-c * m) * Real.exp (c * (m - M)) = Real.exp (-c * M) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    Real.exp (-c * m) * (Real.sqrt m) ^ 3
      ≤ Real.exp (-c * m) * (Real.exp (c * (m - M)) * (Real.sqrt M) ^ 3) := hmul
    _ = Real.exp (-c * M) * (Real.sqrt M) ^ 3 := by rw [← mul_assoc, hexp_eq]

lemma volume_integral_le (c vu : ℚ) (M m : ℕ) (V : ℝ)
    (hM : 0 < M) (hm : M ≤ m) (hvu : 0 < vu) (hc : (2 : ℚ) ≤ c * (M : ℚ))
    (hV0 : 0 ≤ V) (hV : V ≤ (vu : ℝ) * (m : ℝ)) :
    V ^ ((3 : ℝ) / 2) * ∫ t in (1 : ℝ)..Real.pi, t ^ 2 * Real.exp (-(c : ℝ) * (m : ℝ)) ≤
      (SingleGeometricLedger.volume c vu M : ℝ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmR : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hvuR : (0 : ℝ) < (vu : ℝ) := by exact_mod_cast hvu
  have hcR : (2 : ℝ) ≤ (c : ℝ) * (M : ℝ) := by exact_mod_cast hc
  have hc0 : (0 : ℚ) ≤ c := by
    have : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
    nlinarith
  have hint : ∫ t in (1 : ℝ)..Real.pi, t ^ 2 * Real.exp (-(c : ℝ) * (m : ℝ)) ≤
      Real.pi ^ 3 / 3 * Real.exp (-(c : ℝ) * (m : ℝ)) := by
    rw [intervalIntegral.integral_mul_const]
    have hp : ∫ t in (1 : ℝ)..Real.pi, t ^ 2 = (Real.pi ^ 3 - 1) / 3 := by
      rw [integral_pow]
      norm_num
    rw [hp]
    have h1 : (Real.pi ^ 3 - 1) / 3 ≤ Real.pi ^ 3 / 3 := by linarith
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hVpow : V ^ ((3 : ℝ) / 2) = (Real.sqrt V) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hV0]
    norm_num
  have hVsqrt : (Real.sqrt V) ^ 3 ≤ (Real.sqrt ((vu : ℝ) * (m : ℝ))) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hV) 3
  have hdec := volume_decay (c : ℝ) (M : ℝ) (m : ℝ) hMR hmR hcR
  have hsqrt_mul : Real.sqrt ((vu : ℝ) * (m : ℝ)) = Real.sqrt (vu : ℝ) * Real.sqrt (m : ℝ) :=
    Real.sqrt_mul hvuR.le (m : ℝ)
  have hsqrt_M : Real.sqrt ((vu : ℝ) * (M : ℝ)) = Real.sqrt (vu : ℝ) * Real.sqrt (M : ℝ) :=
    Real.sqrt_mul hvuR.le (M : ℝ)
  have hsu : Real.sqrt ((vu : ℝ) * (M : ℝ)) ≤ (su (vu * (M : ℚ)) : ℝ) := by
    have h := sqrt_le_su (vu * (M : ℚ)) (by positivity)
    push_cast at h
    exact h
  have hexp : Real.exp (-(c : ℝ) * (M : ℝ)) ≤ (expUpper (c * (M : ℚ)) : ℝ) := by
    have h := exp_neg_le_expUpper (c * (M : ℚ)) (by positivity)
    push_cast at h
    simpa [neg_mul] using h
  have hpi : Real.pi * Real.sqrt ((vu : ℝ) * (M : ℝ)) ≤
      (22 / 7 : ℝ) * (su (vu * (M : ℚ)) : ℝ) :=
    mul_le_mul pi_lt_22_div_7.le hsu (Real.sqrt_nonneg _) (by positivity)
  have hup := le_up_real (expUpper (c * (M : ℚ)) * ((22 / 7 : ℚ) * su (vu * (M : ℚ))) ^ 3 / 3)
  unfold SingleGeometricLedger.volume
  calc
    V ^ ((3 : ℝ) / 2) * ∫ t in (1 : ℝ)..Real.pi, t ^ 2 * Real.exp (-(c : ℝ) * (m : ℝ))
      ≤ (Real.sqrt V) ^ 3 * (Real.pi ^ 3 / 3 * Real.exp (-(c : ℝ) * (m : ℝ))) := by
        rw [hVpow]
        exact mul_le_mul_of_nonneg_left hint (pow_nonneg (Real.sqrt_nonneg _) 3)
    _ ≤ (Real.sqrt ((vu : ℝ) * (m : ℝ))) ^ 3 * (Real.pi ^ 3 / 3 * Real.exp (-(c : ℝ) * (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hVsqrt (by positivity)
    _ = Real.pi ^ 3 / 3 * (Real.sqrt (vu : ℝ)) ^ 3 *
        (Real.exp (-(c : ℝ) * (m : ℝ)) * (Real.sqrt (m : ℝ)) ^ 3) := by
        rw [hsqrt_mul, mul_pow]; ring
    _ ≤ Real.pi ^ 3 / 3 * (Real.sqrt (vu : ℝ)) ^ 3 *
        (Real.exp (-(c : ℝ) * (M : ℝ)) * (Real.sqrt (M : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left hdec (by positivity)
    _ = Real.exp (-(c : ℝ) * (M : ℝ)) * (Real.pi * Real.sqrt ((vu : ℝ) * (M : ℝ))) ^ 3 / 3 := by
        rw [hsqrt_M, mul_pow, mul_pow]; ring
    _ ≤ (expUpper (c * (M : ℚ)) : ℝ) * ((22 / 7 : ℝ) * (su (vu * (M : ℚ)) : ℝ)) ^ 3 / 3 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul hexp (pow_le_pow_left₀ (by positivity) hpi 3)
          (by positivity) ((Real.exp_pos _).le.trans hexp)
    _ ≤ _ := by
      push_cast at hup
      exact hup

end
#print axioms sl_le_sqrt
#print axioms sqrt_le_su
#print axioms exp_neg_le_expUpper
#print axioms intervalIntegral_gauss_le_gaussianI
#print axioms intervalIntegral_gauss_tail_le
#print axioms main_gaussian_lower
#print axioms volume_integral_le
end Swarm.BBFM7.ModerateRationalBounds
