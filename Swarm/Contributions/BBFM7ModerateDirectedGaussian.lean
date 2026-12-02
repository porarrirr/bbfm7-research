import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Interval
namespace Swarm.BBFM7.ModerateDirectedGaussian
noncomputable section

/-- An improved Gaussian slab bound, obtained by differentiating the
Mills majorant rather than bounding the Gaussian by a tangent exponential. -/
theorem gaussian_slab_mills (d b B : ℝ) (hd : 0 < d) (hb : 0 < b) (hB : b ≤ B) :
    (∫ s in b..B, s^2 * Real.exp (-d*s^2)) ≤
      Real.exp (-d*b^2)*(b/(2*d)+1/(4*d^2*b)) := by
  let F : ℝ → ℝ := fun s => -Real.exp (-d*s^2)*(s/(2*d)+1/(4*d^2*s))
  let f : ℝ → ℝ := fun s => Real.exp (-d*s^2)*(s^2+1/(4*d^2*s^2))
  have hder (s : ℝ) (hs : 0 < s) : HasDerivAt F (f s) s := by
    have hsq : HasDerivAt (fun x : ℝ => -d*x^2) (-d*(2*s)) s :=
      ((hasDerivAt_pow 2 s).const_mul (-d)).congr_deriv (by ring)
    have he : HasDerivAt (fun x : ℝ => Real.exp (-d*x^2))
        (Real.exp (-d*s^2)*(-d*(2*s))) s := hsq.exp
    have hlin := (hasDerivAt_id s).div_const (2*d)
    have hinv := (hasDerivAt_id s).inv hs.ne'
    have hinv' := hinv.const_mul (1/(4*d^2))
    have hh := he.neg.mul (hlin.add hinv')
    have hF : F = (-fun x : ℝ => Real.exp (-d*x^2)) *
        ((fun x => id x/(2*d)) + fun x => 1/(4*d^2)*id⁻¹ x) := by
      funext x
      simp [F, Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, div_eq_mul_inv, mul_left_comm, mul_comm]
    rw [hF]
    apply hh.congr_deriv
    simp only [f, Pi.add_apply, Pi.neg_apply, Pi.inv_apply, id_eq]
    field_simp [hd.ne',hs.ne']
    ring
  have hcont : ContinuousOn f (uIcc b B) := by
    rw [uIcc_of_le hB]
    have hsne : ∀ s ∈ Icc b B, s^2 ≠ 0 := by
      intro s hs
      exact pow_ne_zero 2 (hb.trans_le hs.1).ne'
    have hinv : ContinuousOn (fun s : ℝ => (1/(4*d^2))*(s^2)⁻¹) (Icc b B) :=
      continuousOn_const.mul ((continuousOn_pow 2).inv₀ hsne)
    have hterm : ContinuousOn (fun s : ℝ => 1/(4*d^2*s^2)) (Icc b B) := by
      apply hinv.congr
      intro s hs
      field_simp [hd.ne',hsne s hs]
    apply ContinuousOn.mul (by fun_prop)
    exact ContinuousOn.add (continuousOn_pow 2) hterm
  have hfi : IntervalIntegrable f volume b B := hcont.intervalIntegrable
  have hg : IntervalIntegrable (fun s : ℝ => s^2 * Real.exp (-d*s^2)) volume b B :=
    (by fun_prop : Continuous (fun s : ℝ => s^2 * Real.exp (-d*s^2))).intervalIntegrable _ _
  have hle : ∀ s ∈ Icc b B, s^2*Real.exp (-d*s^2) ≤ f s := by
    intro s _
    dsimp [f]
    have hp : 0 ≤ Real.exp (-d*s^2) * (1/(4*d^2*s^2)) := by positivity
    nlinarith only [hp]
  have hmono := intervalIntegral.integral_mono_on hB hg hfi hle
  have heq : (∫ s in b..B, f s) = F B - F b := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      rw [uIcc_of_le hB] at hs
      exact hder s (hb.trans_le hs.1)
    · exact hfi
  rw [heq] at hmono
  have hF : F B ≤ 0 := by
    dsimp [F]
    have hB0 := hb.trans_le hB
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) (by positivity)
  dsimp [F] at hmono hF
  linarith only [hmono,hF]

/-- The same estimate on the entire omitted reference half-line. -/
theorem gaussian_tail_mills (d b : ℝ) (hd : 0 < d) (hb : 0 < b) :
    (∫ s in Ioi b, s^2 * Real.exp (-d*s^2)) ≤
      Real.exp (-d*b^2)*(b/(2*d)+1/(4*d^2*b)) := by
  have hi : Integrable (fun s : ℝ => s^2 * Real.exp (-d*s^2)) := by
    simpa only [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq hd (s := (2:ℝ)) (by norm_num)
  have hlim := intervalIntegral_tendsto_integral_Ioi b hi.integrableOn
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop b] with B hB
  exact gaussian_slab_mills d b B hd hb hB

/-- This compares the stronger analytic bound with the original
unrounded Gaussian tail expression in the 460-cell ledger. -/
theorem mills_le_ledger (d b : ℝ) (hd : 0 < d) (hb : 0 < b) :
    Real.exp (-d*b^2)*(b/(2*d)+1/(4*d^2*b)) ≤
      Real.exp (-d*b^2)*
        (b*b/(2*d*b)+2*b/(2*d*b)^2+2/(2*d*b)^3) := by
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have he : b*b/(2*d*b)+2*b/(2*d*b)^2+2/(2*d*b)^3 -
      (b/(2*d)+1/(4*d^2*b)) = 1/(4*d^2*b)+2/(2*d*b)^3 := by
    field_simp [hd.ne',hb.ne']
    ring
  have hp : 0 ≤ 1/(4*d^2*b)+2/(2*d*b)^3 := by positivity
  linarith only [he,hp]

/-- Exact normalization of an actual curvature-weighted Gaussian slab.
The lower endpoint may be rounded down independently of the upper
endpoint; no upper bound on the row count or the normalized width. -/
theorem normalized_slab (V d A B b : ℝ)
    (hV : 0 < V) (hd : 0 < d) (hb : 0 < b)
    (hA : b ≤ Real.sqrt V*A) (hAB : A ≤ B) :
    (Real.sqrt V)^3 * (∫ t in A..B,
      2*(1-Real.cos t)*Real.exp (-d*V*t^2)) ≤
      Real.exp (-d*b^2)*(b/(2*d)+1/(4*d^2*b)) := by
  let r := Real.sqrt V
  let g : ℝ → ℝ := fun s => s^2*Real.exp (-d*s^2)
  have hr : 0 < r := Real.sqrt_pos.2 hV
  have hr2 : r^2 = V := Real.sq_sqrt hV.le
  have hscaled : r*A ≤ r*B := mul_le_mul_of_nonneg_left hAB hr.le
  have hcomp := intervalIntegral.integral_comp_mul_left (a := A) (b := B) (c := r) g hr.ne'
  have heq : r^3 * (∫ t in A..B, t^2*Real.exp (-d*V*t^2)) =
      ∫ s in r*A..r*B, g s := by
    have hsub : (∫ s in r*A..r*B, g s) = r*(∫ t in A..B, g (r*t)) := by
      rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    have hf : (fun t : ℝ => g (r*t)) =
        fun t => r^2*(t^2*Real.exp (-d*V*t^2)) := by
      funext t
      dsimp [g]
      rw [mul_pow, hr2]
      ring
    rw [hsub, hf, intervalIntegral.integral_const_mul]
    ring
  have hmono : (∫ t in A..B, 2*(1-Real.cos t)*Real.exp (-d*V*t^2)) ≤
      ∫ t in A..B, t^2*Real.exp (-d*V*t^2) := by
    apply intervalIntegral.integral_mono_on hAB
    · exact (by fun_prop : Continuous (fun t : ℝ => 2*(1-Real.cos t)*Real.exp (-d*V*t^2))).intervalIntegrable _ _
    · exact (by fun_prop : Continuous (fun t : ℝ => t^2*Real.exp (-d*V*t^2))).intervalIntegrable _ _
    · intro t _
      have ht := Real.one_sub_sq_div_two_le_cos (x := t)
      exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (Real.exp_pos _).le
  have hfirst := mul_le_mul_of_nonneg_left hmono (pow_nonneg hr.le 3)
  change r^3 * _ ≤ r^3 * _ at hfirst
  rw [heq] at hfirst
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hsecond : (∫ s in r*A..r*B, g s) ≤ ∫ s in b..r*B, g s := by
    apply intervalIntegral.integral_mono_interval hA hscaled le_rfl
    · exact ae_of_all _ (fun s => by dsimp [g]; positivity)
    · exact hg.intervalIntegrable _ _
  exact hfirst.trans (hsecond.trans (gaussian_slab_mills d b (r*B) hd hb (hA.trans hscaled)))

/-- The unbounded final row band never pays more than its lower endpoint
in the normalized high-frequency volume charge. -/
theorem volume_endpoint (m M c v : ℝ) (hM : 0 < M) (hm : M ≤ m)
    (hc : 2 ≤ c*M) :
    Real.exp (-c*m)*(Real.sqrt (v*m))^3 ≤
      Real.exp (-c*M)*(Real.sqrt (v*M))^3 := by
  let r : ℝ := m/M
  have hr : 1 ≤ r := (le_div_iff₀ hM).2 (by simpa using hm)
  have hr0 : 0 ≤ r := by linarith
  have hrm : r*M = m := by dsimp [r]; field_simp
  have hdiff : 2*(r-1) ≤ c*(m-M) := by
    calc
      _ ≤ (c*M)*(r-1) := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hr)
      _ = c*(r*M-M) := by ring
      _ = _ := by rw [hrm]
  have hlin : r ≤ Real.exp (r-1) := by linarith only [Real.add_one_le_exp (r-1)]
  have hpow : r^2 ≤ Real.exp (2*(r-1)) := by
    calc
      r^2 ≤ Real.exp (r-1)^2 := pow_le_pow_left₀ hr0 hlin 2
      _ = Real.exp (2*(r-1)) := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hroot : Real.sqrt r ≤ r := by
    have hsq : r ≤ r^2 := by nlinarith only [mul_nonneg hr0 (sub_nonneg.mpr hr)]
    calc
      Real.sqrt r ≤ Real.sqrt (r^2) := Real.sqrt_le_sqrt hsq
      _ = r := Real.sqrt_sq hr0
  have hroot3 : (Real.sqrt r)^3 ≤ r^2 := by
    rw [pow_succ, Real.sq_sqrt hr0]
    simpa [pow_two] using mul_le_mul_of_nonneg_left hroot hr0
  have hexp : Real.exp (-c*m)*(Real.sqrt r)^3 ≤ Real.exp (-c*M) := by
    calc
      _ ≤ Real.exp (-c*m)*r^2 := mul_le_mul_of_nonneg_left hroot3 (Real.exp_pos _).le
      _ ≤ Real.exp (-c*m)*Real.exp (2*(r-1)) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (-c*m+2*(r-1)) := by rw [Real.exp_add]
      _ ≤ Real.exp (-c*M) := Real.exp_le_exp.mpr (by linarith only [hdiff])
  have heq : v*m = r*(v*M) := by rw [← hrm]; ring
  rw [heq, Real.sqrt_mul hr0, mul_pow]
  calc
    _ = (Real.exp (-c*m)*(Real.sqrt r)^3)*(Real.sqrt (v*M))^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp (by positivity)

end
#print axioms gaussian_slab_mills
#print axioms gaussian_tail_mills
#print axioms mills_le_ledger
#print axioms normalized_slab
#print axioms volume_endpoint
end Swarm.BBFM7.ModerateDirectedGaussian