import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Sharp cutoff-dependent Gaussian tail estimates for the outer saddle
certificates. Unlike whole-line moment estimates, these bounds retain the
exponentially small factor at the actual truncation point. -/

namespace BBFM7GaussianCutoffTail

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

def integrand (d : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  x ^ n * Real.exp (-d * x ^ 2)

def finiteMoment (d a b : ℝ) (n : ℕ) : ℝ :=
  ∫ x in a..b, integrand d n x

def tailMoment (d a : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Ioi a, integrand d n x

private theorem cont (d : ℝ) (n : ℕ) : Continuous (integrand d n) := by
  unfold integrand
  fun_prop

private theorem exp_deriv (d x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-d * y ^ 2))
      ((-2 * d * x) * Real.exp (-d * x ^ 2)) x := by
  exact (((hasDerivAt_pow 2 x).const_mul (-d)).exp).congr_deriv (by ring)

private theorem primitive_deriv (d x : ℝ) (n : ℕ) :
    HasDerivAt (integrand d (n + 1))
      (((n : ℝ) + 1) * integrand d n x -
        (2 * d) * integrand d (n + 2) x) x := by
  unfold integrand
  exact ((hasDerivAt_pow (n + 1) x).mul (exp_deriv d x)).congr_deriv (by
    simp [pow_succ]
    ring)

/-- The exact finite first-moment identity, including the endpoint term. -/
theorem finite_first_identity (d a b : ℝ) :
    2 * d * finiteMoment d a b 1 =
      Real.exp (-d * a ^ 2) - Real.exp (-d * b ^ 2) := by
  have hd (x : ℝ) : HasDerivAt
      (fun y : ℝ => -Real.exp (-d * y ^ 2))
      (2 * d * integrand d 1 x) x := by
    show HasDerivAt (-fun y : ℝ => Real.exp (-d * y ^ 2))
      (2 * d * integrand d 1 x) x
    exact (exp_deriv d x).neg.congr_deriv (by
      simp [integrand]
      ring)
  have hc : Continuous (fun x : ℝ => 2 * d * integrand d 1 x) :=
    continuous_const.mul (cont d 1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc a b) => hd x) (hc.intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul] at h
  change 2 * d * finiteMoment d a b 1 =
    -Real.exp (-d * b ^ 2) - -Real.exp (-d * a ^ 2) at h
  linarith only [h]

/-- Integration by parts yields the exact recurrence, before discarding
the nonnegative upper endpoint term. -/
theorem finite_recurrence (d a b : ℝ) (n : ℕ) :
    2 * d * finiteMoment d a b (n + 2) =
      ((n : ℝ) + 1) * finiteMoment d a b n +
        integrand d (n + 1) a - integrand d (n + 1) b := by
  have h₀ : Continuous (fun x : ℝ => ((n : ℝ) + 1) * integrand d n x) :=
    continuous_const.mul (cont d n)
  have h₂ : Continuous (fun x : ℝ => (2 * d) * integrand d (n + 2) x) :=
    continuous_const.mul (cont d (n + 2))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ uIcc a b) => primitive_deriv d x n)
    ((h₀.sub h₂).intervalIntegrable a b)
  rw [intervalIntegral.integral_sub (h₀.intervalIntegrable a b)
    (h₂.intervalIntegrable a b), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  change ((n : ℝ) + 1) * finiteMoment d a b n -
    2 * d * finiteMoment d a b (n + 2) =
    integrand d (n + 1) b - integrand d (n + 1) a at h
  linarith only [h]

private theorem moment_integrable (d a : ℝ) (n : ℕ) (hd : 0 < d)
    (ha : 0 ≤ a) : IntegrableOn (integrand d n) (Ioi a) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h : IntegrableOn (integrand d n) (Ioi (0 : ℝ)) := by
    unfold integrand
    simpa only [Real.rpow_natCast] using
      (integrableOn_rpow_mul_exp_neg_mul_sq hd hn)
  exact h.mono_set (fun _ hx => lt_of_le_of_lt ha hx)

private theorem moment_limit (d a : ℝ) (n : ℕ) (hd : 0 < d)
    (ha : 0 ≤ a) :
    Tendsto (fun b : ℝ => finiteMoment d a b n) atTop
      (𝓝 (tailMoment d a n)) := by
  exact intervalIntegral_tendsto_integral_Ioi a
    (moment_integrable d a n hd ha) tendsto_id

/-- The unweighted Mills-type estimate on the actual finite interval. -/
theorem finite_zero_bound (d a b : ℝ) (hd : 0 < d) (ha : 0 < a)
    (hab : a ≤ b) :
    finiteMoment d a b 0 ≤ Real.exp (-d * a ^ 2) / (2 * d * a) := by
  have hc : Continuous (fun x : ℝ => a * integrand d 0 x) :=
    continuous_const.mul (cont d 0)
  have hm := intervalIntegral.integral_mono_on (μ := volume) hab
    (hc.intervalIntegrable a b) ((cont d 1).intervalIntegrable a b)
    (fun x hx => by
      simp only [integrand, pow_zero, one_mul, pow_one]
      exact mul_le_mul_of_nonneg_right hx.1 (Real.exp_pos _).le)
  rw [intervalIntegral.integral_const_mul] at hm
  change a * finiteMoment d a b 0 ≤ finiteMoment d a b 1 at hm
  have hmul := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * d by positivity)
  have hfirst := finite_first_identity d a b
  apply (le_div_iff₀ (show 0 < 2 * d * a by positivity)).2
  nlinarith only [hmul, hfirst, (Real.exp_pos (-d * b ^ 2)).le]

/-- Unweighted Gaussian tail bound used in the outer certificate. -/
theorem tail_zero_bound (d a : ℝ) (hd : 0 < d) (ha : 0 < a) :
    tailMoment d a 0 ≤ Real.exp (-d * a ^ 2) / (2 * d * a) := by
  apply le_of_tendsto (moment_limit d a 0 hd ha.le)
  exact eventually_atTop.2 ⟨a, fun b hb => finite_zero_bound d a b hd ha hb⟩

/-- Uniform recurrence inequality for all higher moments, on the actual
infinite tail. Both integrals exist; no quadrature is assumed. -/
theorem tail_recurrence_bound (d a : ℝ) (n : ℕ) (hd : 0 < d)
    (ha : 0 ≤ a) :
    2 * d * tailMoment d a (n + 2) ≤
      ((n : ℝ) + 1) * tailMoment d a n + integrand d (n + 1) a := by
  apply le_of_tendsto_of_tendsto
    ((moment_limit d a (n + 2) hd ha).const_mul (2 * d))
    (((moment_limit d a n hd ha).const_mul ((n : ℝ) + 1)).add
      tendsto_const_nhds)
  refine eventually_atTop.2 ⟨a, fun b hb => ?_⟩
  have h := finite_recurrence d a b n
  have hnon : 0 ≤ integrand d (n + 1) b := by
    unfold integrand
    exact mul_nonneg (pow_nonneg (ha.trans hb) _) (Real.exp_pos _).le
  linarith only [h, hnon]

/-- The exact second-moment upper budget used in the outer saddle proof. -/
theorem tail_two_bound (d a : ℝ) (hd : 0 < d) (ha : 0 < a) :
    tailMoment d a 2 ≤
      Real.exp (-d * a ^ 2) * (a / (2 * d) + 1 / (4 * d ^ 2 * a)) := by
  have hr := tail_recurrence_bound d a 0 hd ha.le
  norm_num [integrand] at hr
  have hz := tail_zero_bound d a hd ha
  have hz' : tailMoment d a 0 ≤ Real.exp (-(d * a ^ 2)) / (2 * d * a) := by
    rw [show Real.exp (-(d * a ^ 2)) = Real.exp (-d * a ^ 2) by ring_nf]
    exact hz
  have h : tailMoment d a 2 ≤
      (Real.exp (-(d * a ^ 2)) / (2 * d * a) +
        a * Real.exp (-(d * a ^ 2))) / (2 * d) := by
    apply (le_div_iff₀ (show 0 < 2 * d by positivity)).2
    rw [mul_comm (tailMoment d a 2) (2 * d)]
    exact hr.trans (add_le_add_left hz' (a * Real.exp (-(d * a ^ 2))))
  convert h using 1
  field_simp [hd.ne', ha.ne']
  all_goals ring

/-- Compatibility with the wider TG(d,a,2) budget in the low-row
saddle certificate: the sharper Gaussian bound suffices without changing
the certificate's numerical constants. -/
theorem tail_two_tangent_budget (d a : ℝ) (hd : 0 < d) (ha : 0 < a) :
    tailMoment d a 2 ≤ Real.exp (-d * a ^ 2) *
      (a / (2 * d) + 1 / (2 * d ^ 2 * a) + 1 / (4 * d ^ 3 * a ^ 3)) := by
  have hpos : 0 ≤ 1 / (4 * d ^ 2 * a) := by positivity
  have hpos' : 0 ≤ 1 / (4 * d ^ 3 * a ^ 3) := by positivity
  have heq : 1 / (2 * d ^ 2 * a) = 2 * (1 / (4 * d ^ 2 * a)) := by
    field_simp [hd.ne', ha.ne']
    all_goals ring
  refine (tail_two_bound d a hd ha).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [heq]
  linarith only [hpos, hpos']

/-- Recursively computable even-moment coefficients. The Gaussian exponential
factor is separated so it can be bounded by a rational interval evaluator. -/
def evenBudget (d a : ℝ) : ℕ → ℝ
  | 0 => 1 / (2 * d * a)
  | n + 1 => (((2 * (n : ℝ) + 1) * evenBudget d a n) +
      a ^ (2 * n + 1)) / (2 * d)

/-- The explicit recursive budget bounds every even tail moment. -/
theorem tail_even_bound (d a : ℝ) (hd : 0 < d) (ha : 0 < a) (n : ℕ) :
    tailMoment d a (2 * n) ≤ Real.exp (-d * a ^ 2) * evenBudget d a n := by
  induction n with
  | zero =>
    simpa [evenBudget, div_eq_mul_inv] using tail_zero_bound d a hd ha
  | succ n ih =>
    have h := tail_recurrence_bound d a (2 * n) hd ha.le
    have hmul := mul_le_mul_of_nonneg_left ih
      (show 0 ≤ 2 * (n : ℝ) + 1 by positivity)
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, evenBudget]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (show 0 < 2 * d by positivity)).2
    simp only [integrand, Nat.cast_mul, Nat.cast_ofNat] at h
    nlinarith only [h, hmul]

end

#print axioms tail_zero_bound
#print axioms tail_two_bound
#print axioms tail_two_tangent_budget
#print axioms tail_even_bound

end BBFM7GaussianCutoffTail
