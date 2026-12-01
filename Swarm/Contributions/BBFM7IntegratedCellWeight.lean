import Swarm.Contributions.BBFM7ExactFourierInversion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Signed integrated polynomial weights for direct-source Fourier
certificates. Only nonnegative total curvature is needed for LC of the
literal source: density normalization and quantitative margin are not
necessary for this route. Pointwise phase enclosures and tail bounds
are still required. -/

open Polynomial Finset MeasureTheory
open scoped Interval

namespace Swarm.BBFM7.IntegratedCellWeight

open Swarm.BBFM7.ExactFourier

/-- Executable rational payment. It has no square root, trigonometric
call, density calculation or floating-point comparison. -/
def qPay (a b U L : ℚ) : ℚ :=
  if 0 ≤ L then L*((b^3-a^3)/3-U^2/12*((b^5-a^5)/5))
  else L*((b^3-a^3)/3)

def qTotal (x L : ℕ → ℚ) (n : ℕ) (U T : ℚ) : ℚ :=
  (∑ i ∈ range n, qPay (x i) (x (i+1)) U (L i))-T

noncomputable section

def w2 (a b : ℝ) : ℝ := (b^3-a^3)/3
def w4 (a b : ℝ) : ℝ := (b^5-a^5)/5

def pay (a b U L : ℝ) : ℝ :=
  if 0 ≤ L then L*(w2 a b-U^2/12*w4 a b) else L*w2 a b

def multiplier (lam t : ℝ) : ℝ :=
  2*(1-Real.cos (lam*t))/lam^2

/-- The quartic lower bound follows by squaring the cubic sine lower
bound at the half angle; no numerical trigonometric premise. -/
theorem cosine_quartic (x : ℝ) (hx : 0 ≤ x) (hhi : x ≤ 2) :
    x^2-x^4/12 ≤ 2*(1-Real.cos x) := by
  let y := x/2
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hy1 : y ≤ 1 := by dsimp [y]; linarith
  have hy2 : y^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy1) (add_nonneg hy zero_le_one)]
  have hb : 0 ≤ y-y^3/6 := by
    nlinarith only [mul_nonneg hy (show 0 ≤ 6-y^2 by linarith)]
  have hs := Real.sin_ge_sub_cube hy
  have hsq : (y-y^3/6)^2 ≤ (Real.sin y)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs)
      (add_nonneg hb (hb.trans hs))]
  have he := Real.sin_sq_eq_half_sub y
  have hxy : 2*y=x := by dsimp [y]; ring
  rw [hxy] at he
  have hlow : 4*y^2-4*y^4/3 ≤ 4*(Real.sin y)^2 := by
    nlinarith only [hsq, sq_nonneg (y^3)]
  dsimp [y] at hlow he
  nlinarith only [hlow, he]

theorem multiplier_bounds (lam U t : ℝ)
    (hl : 0 < lam) (hU : lam ≤ U) (ht : 0 ≤ t) (hdom : U*t ≤ 2) :
    0 ≤ multiplier lam t ∧
    t^2-U^2/12*t^4 ≤ multiplier lam t ∧ multiplier lam t ≤ t^2 := by
  have hx := mul_nonneg hl.le ht
  have hxhi : lam*t ≤ 2 := (mul_le_mul_of_nonneg_right hU ht).trans hdom
  have hq := cosine_quartic (lam*t) hx hxhi
  have hc := Real.one_sub_sq_div_two_le_cos (x := lam*t)
  have hu2 : lam^2 ≤ U^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hU)
      (add_nonneg hl.le (hl.le.trans hU))]
  have hdiff := mul_nonneg (sub_nonneg.mpr hu2) (sq_nonneg (t^2))
  have hd : 0 < lam^2 := pow_pos hl 2
  refine ⟨?_, ?_, ?_⟩
  · unfold multiplier
    exact div_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (Real.cos_le_one _))) hd.le
  · unfold multiplier
    apply (le_div_iff₀ hd).2
    have hpay := mul_nonneg (show 0 ≤ (U^2-lam^2)*t^4 by
      nlinarith only [hdiff]) (sq_nonneg lam)
    nlinarith only [hq, hpay]
  · unfold multiplier
    apply (div_le_iff₀ hd).2
    nlinarith only [hc]

theorem signed_integrand (lam U t L f : ℝ)
    (hl : 0 < lam) (hU : lam ≤ U) (ht : 0 ≤ t) (hdom : U*t ≤ 2)
    (hf : L ≤ f) :
    (if 0 ≤ L then L*(t^2-U^2/12*t^4) else L*t^2) ≤
      multiplier lam t*f := by
  obtain ⟨h0,hlo,hhi⟩ := multiplier_bounds lam U t hl hU ht hdom
  have h := mul_le_mul_of_nonneg_right hf h0
  split_ifs with hL
  · calc
      _ ≤ L*multiplier lam t := mul_le_mul_of_nonneg_left hlo hL
      _ ≤ _ := by simpa only [mul_comm] using h
  · calc
      _ ≤ L*multiplier lam t :=
        mul_le_mul_of_nonpos_left hhi (le_of_not_ge hL)
      _ ≤ _ := by simpa only [mul_comm] using h

theorem integrated_pay (a b U L : ℝ) :
    (∫ t in a..b, if 0 ≤ L then L*(t^2-U^2/12*t^4) else L*t^2) =
      pay a b U L := by
  by_cases h : 0 ≤ L
  · simp only [pay, h, ite_true]
    rw [intervalIntegral.integral_const_mul]
    have hfc : Continuous (fun x : ℝ => x^2) := by fun_prop
    have hgc : Continuous (fun x : ℝ => U^2/12*x^4) := by fun_prop
    rw [intervalIntegral.integral_sub
      (hfc.intervalIntegrable a b) (hgc.intervalIntegrable a b),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    norm_num [w2,w4]
  · simp only [pay, h, ite_false]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num [w2]

/-- Integrate the polynomial multiplier rather than bounding it by
its worst endpoint. The input is an entire-cell phase lower bound. -/
theorem cell_lower (f : ℝ → ℝ) (hf : Continuous f)
    (a b lam U L : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hl : 0 < lam) (hU : lam ≤ U) (hb : U*b ≤ 2)
    (hL : ∀ t ∈ Set.Icc a b, L ≤ f t) :
    pay a b U L ≤ ∫ t in a..b, multiplier lam t*f t := by
  have hw : Continuous (multiplier lam) := by
    unfold multiplier
    fun_prop
  have hg : Continuous (fun t : ℝ => multiplier lam t*f t) := hw.mul hf
  have hp : Continuous (fun t : ℝ =>
      if 0 ≤ L then L*(t^2-U^2/12*t^4) else L*t^2) := by
    by_cases h : 0 ≤ L
    · simp only [h, ite_true]
      fun_prop
    · simp only [h, ite_false]
      fun_prop
  rw [← integrated_pay]
  apply intervalIntegral.integral_mono_on hab
    (hp.intervalIntegrable a b) (hg.intervalIntegrable a b)
  intro t ht
  exact signed_integrand lam U t L (f t) hl hU (ha.trans ht.1)
    ((mul_le_mul_of_nonneg_left ht.2 (hl.le.trans hU)).trans hb) (hL t ht)

theorem mesh_lower (f : ℝ → ℝ) (hf : Continuous f)
    (x L : ℕ → ℝ) (n : ℕ) (lam U : ℝ)
    (hl : 0 < lam) (hU : lam ≤ U)
    (hx : ∀ i < n, 0 ≤ x i ∧ x i ≤ x (i+1) ∧ U*x (i+1) ≤ 2)
    (hL : ∀ i < n, ∀ t ∈ Set.Icc (x i) (x (i+1)), L i ≤ f t) :
    (∑ i ∈ range n, pay (x i) (x (i+1)) U (L i)) ≤
      ∫ t in x 0..x n, multiplier lam t*f t := by
  have hw : Continuous (multiplier lam) := by
    unfold multiplier
    fun_prop
  have hg : Continuous (fun t : ℝ => multiplier lam t*f t) := hw.mul hf
  rw [← intervalIntegral.sum_integral_adjacent_intervals
    (fun i _ => hg.intervalIntegrable (μ := volume) (x i) (x (i+1)))]
  apply Finset.sum_le_sum
  intro i hi
  have h := hx i (Finset.mem_range.mp hi)
  exact cell_lower f hf (x i) (x (i+1)) lam U (L i)
    h.1 h.2.1 hl hU h.2.2 (hL i (Finset.mem_range.mp hi))

theorem qPay_cast (a b U L : ℚ) :
    (qPay a b U L : ℝ) = pay (a : ℝ) b U L := by
  unfold qPay pay w2 w4
  by_cases h : 0 ≤ L
  · have hr : 0 ≤ (L : ℝ) := by exact_mod_cast h
    simp only [h, hr, ite_true]
    push_cast; ring
  · have hr : ¬ 0 ≤ (L : ℝ) := by exact_mod_cast h
    simp only [h, hr, ite_false]
    push_cast; ring

/-- Direct curvature suffices: exact inversion makes the tilted
coefficient triple arithmetic-concave. AM-GM then gives LC, and
the exponential tilt cancels in the original Turan inequality. -/
theorem lc_of_nonnegative_curvature (P : ℤ[X]) (z lam : ℝ) (k : ℕ)
    (hk : 1 ≤ k) (hz : 0 < z) (hl : 0 < lam) (hm : 0 < mass P z)
    (hn : ∀ j, 0 ≤ P.coeff j)
    (hcurv : 0 ≤ ∫ t in (0 : ℝ)..Real.pi/lam, curve P z k (lam*t)/lam^2) :
    P.coeff (k-1)*P.coeff (k+1) ≤ (P.coeff k)^2 := by
  have h := mul_nonneg (pow_nonneg hl.le 3) hcurv
  rw [scaled_curve_integral P z lam k hk hl] at h
  have hD := (mul_nonneg_iff_of_pos_left Real.pi_pos).mp h
  have hL := weight_nonneg P z hz hm hn (k-1)
  have hC := weight_nonneg P z hz hm hn k
  have hR := weight_nonneg P z hz hm hn (k+1)
  have hLC : weight P z (k-1)*weight P z (k+1) ≤ weight P z k^2 := by
    have hprod := mul_nonneg hD
      (show 0 ≤ 2*weight P z k+weight P z (k-1)+weight P z (k+1) by
        linarith only [hL,hC,hR])
    nlinarith only [hprod, sq_nonneg (weight P z (k-1)-weight P z (k+1))]
  let t := z^(k-1)/mass P z
  have ht : 0 < t := div_pos (pow_pos hz _) hm
  have hpow : z^k=z^(k-1)*z := by
    conv_lhs => rw [show k=k-1+1 by omega, pow_succ]
  have hpow' : z^(k+1)=z^(k-1)*z^2 := by
    rw [pow_succ,hpow,pow_two]
    ring
  have heL : weight P z (k-1)=(P.coeff (k-1):ℝ)*t := by
    unfold weight t
    ring
  have heC : weight P z k=(P.coeff k:ℝ)*t*z := by
    unfold weight t
    rw [hpow]
    ring
  have heR : weight P z (k+1)=(P.coeff (k+1):ℝ)*t*z^2 := by
    unfold weight t
    rw [hpow']
    ring
  rw [heL,heC,heR] at hLC
  have hs : (t*z)^2*((P.coeff (k-1):ℝ)*(P.coeff (k+1):ℝ)) ≤
      (t*z)^2*(P.coeff k:ℝ)^2 := by nlinarith only [hLC]
  exact_mod_cast le_of_mul_le_mul_left hs (pow_pos (mul_pos ht hz) 2)

/-- A source-linked rational mesh/tail check implies the original
integer inequality, without a density premise or a prescribed margin.
The only analytic premises are whole-cell phase bounds and the tail
bound, which must be independently established for each parameter box. -/
theorem lc_of_mesh (P : ℤ[X]) (z lam : ℝ) (k : ℕ)
    (x L : ℕ → ℚ) (n : ℕ) (U T : ℚ)
    (hk : 1 ≤ k) (hz : 0 < z) (hl : 0 < lam) (hm : 0 < mass P z)
    (hn : ∀ j, 0 ≤ P.coeff j)
    (hU : lam ≤ (U : ℝ)) (hx0 : x 0=0)
    (hx : ∀ i < n, 0 ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (x (i+1) : ℝ) ∧
      (U : ℝ)*(x (i+1) : ℝ) ≤ 2)
    (hL : ∀ i < n, ∀ t ∈ Set.Icc (x i : ℝ) (x (i+1) : ℝ),
      (L i : ℝ) ≤ phase P z k (lam*t))
    (hT : -(T : ℝ) ≤ ∫ t in (x n : ℝ)..Real.pi/lam,
      multiplier lam t*phase P z k (lam*t))
    (hcheck : 0 ≤ qTotal x L n U T) :
    P.coeff (k-1)*P.coeff (k+1) ≤ (P.coeff k)^2 := by
  have hf : Continuous (fun t : ℝ => phase P z k (lam*t)) :=
    (phase_continuous P z k).comp (continuous_const.mul continuous_id)
  have hmesh := mesh_lower _ hf (fun i => (x i : ℝ)) (fun i => (L i : ℝ))
    n lam (U : ℝ) hl hU hx hL
  have hw : Continuous (multiplier lam) := by
    unfold multiplier
    fun_prop
  have hcont : Continuous (fun t : ℝ => multiplier lam t*phase P z k (lam*t)) := hw.mul hf
  have hsum := add_le_add hmesh hT
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (x 0 : ℝ) (x n : ℝ))
    (hcont.intervalIntegrable (x n : ℝ) (Real.pi/lam))] at hsum
  have hqc : 0 ≤ (qTotal x L n U T : ℝ) := by exact_mod_cast hcheck
  unfold qTotal at hqc
  push_cast at hqc
  simp only [qPay_cast] at hqc
  have hcurv : 0 ≤ ∫ t in (0 : ℝ)..Real.pi/lam, curve P z k (lam*t)/lam^2 := by
    have hh : 0 ≤ ∫ t in (x 0 : ℝ)..Real.pi/lam,
        multiplier lam t*phase P z k (lam*t) := by
      linarith only [hqc, hsum]
    rw [hx0, Rat.cast_zero] at hh
    simpa only [curve, multiplier, div_mul_eq_mul_div] using hh
  exact lc_of_nonnegative_curvature P z lam k hk hz hl hm hn hcurv

end

end Swarm.BBFM7.IntegratedCellWeight

#print axioms Swarm.BBFM7.IntegratedCellWeight.cell_lower
#print axioms Swarm.BBFM7.IntegratedCellWeight.lc_of_mesh
