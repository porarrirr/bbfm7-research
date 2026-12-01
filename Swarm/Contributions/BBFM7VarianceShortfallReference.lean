import Swarm.Contributions.BBFM7OuterUnconditionalCurvature
import Swarm.Contributions.BBFM7GlobalVariancePotential

/-! Literal Gaussian truncation and lattice payment using one global variance
shortfall, without selecting angular recovery levels for the Gaussian term.
The negative variance budget uses only the verified marginal first moments
and the actual floor capacities. The half-line lower bound is the same
signed Gaussian theorem used by the small-tilt scalar certificate. -/

open Finset Polynomial BinaryResearch MeasureTheory Set
open scoped BigOperators Interval
namespace Swarm.BBFM7.VarianceShortfallReference
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open RetainedFourier.SignedError RetainedFourier.OneSided RetainedFourier.SourceTaylor
open RetainedFourier.LogisticSigns
open ActualSignedArc128 ReferenceVariance ExactShiftedGaussian ActualGaussianIntegral
open OuterReferenceMoments OuterDependentMoments OuterFourierDamping
open AllTiltDisplacement
noncomputable section
set_option maxHeartbeats 4000000

private lemma quad_sub_two_one_sub_cos_bounds (x : ℝ) :
    0 ≤ x ^ 2 - 2 * (1 - Real.cos x) ∧ x ^ 2 - 2 * (1 - Real.cos x) ≤ x ^ 4 / 12 := by
  constructor
  · have h := Real.one_sub_sq_div_two_le_cos (x := x)
    linarith only [h]
  · -- Prove cos x <= 1 - x^2/2 + x^4/24 for all x (even function, sufficient for x >= 0)
    have hcos_ub : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
      intro t ht
      -- f4(t) = 1 - t^2/2 + t^4/24 - cos t >= 0 on [0, ∞) via iterated monotonicity
      have h1 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sin u := by
        intro u hu
        have hm : MonotoneOn (fun y => y - Real.sin y) (Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (by fun_prop)
            (fun y _ => ((hasDerivAt_id' y).sub (Real.hasDerivAt_sin y)).differentiableAt.differentiableWithinAt)
            (fun y _ => by
              have hd : HasDerivAt (fun z => z - Real.sin z) (1 - Real.cos y) y :=
                (hasDerivAt_id' y).sub (Real.hasDerivAt_sin y)
              rw [hd.deriv]
              linarith [Real.cos_le_one y])
        have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
        simpa using this
      have h2 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 2 / 2 - (1 - Real.cos u) := by
        intro u hu
        have hm : MonotoneOn (fun y => y ^ 2 / 2 - (1 - Real.cos y)) (Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (by fun_prop)
            (fun y _ => (((hasDerivAt_pow 2 y).div_const 2).sub
              ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y))).differentiableAt.differentiableWithinAt)
            (fun y hy => by
              have hd : HasDerivAt (fun z => z ^ 2 / 2 - (1 - Real.cos z)) (y - Real.sin y) y := by
                exact (((hasDerivAt_pow 2 y).div_const 2).sub
                  ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y))).congr_deriv (by ring)
              rw [hd.deriv]
              exact h1 y (interior_subset hy))
        have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
        simpa using this
      have h3 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 3 / 6 - (u - Real.sin u) := by
        intro u hu
        have hm : MonotoneOn (fun y => y ^ 3 / 6 - (y - Real.sin y)) (Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (by fun_prop)
            (fun y _ => (((hasDerivAt_pow 3 y).div_const 6).sub
              ((hasDerivAt_id' y).sub (Real.hasDerivAt_sin y))).differentiableAt.differentiableWithinAt)
            (fun y hy => by
              have hd : HasDerivAt (fun z => z ^ 3 / 6 - (z - Real.sin z))
                  (y ^ 2 / 2 - (1 - Real.cos y)) y := by
                exact (((hasDerivAt_pow 3 y).div_const 6).sub
                  ((hasDerivAt_id' y).sub (Real.hasDerivAt_sin y))).congr_deriv (by ring)
              rw [hd.deriv]
              exact h2 y (interior_subset hy))
        have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
        simpa using this
      have h4 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u ^ 4 / 24 - (u ^ 2 / 2 - (1 - Real.cos u)) := by
        intro u hu
        have hm : MonotoneOn (fun y => y ^ 4 / 24 - (y ^ 2 / 2 - (1 - Real.cos y))) (Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (by fun_prop)
            (fun y _ => (((hasDerivAt_pow 4 y).div_const 24).sub
              (((hasDerivAt_pow 2 y).div_const 2).sub
                ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)))).differentiableAt.differentiableWithinAt)
            (fun y hy => by
              have hd : HasDerivAt (fun z => z ^ 4 / 24 - (z ^ 2 / 2 - (1 - Real.cos z)))
                  (y ^ 3 / 6 - (y - Real.sin y)) y := by
                exact (((hasDerivAt_pow 4 y).div_const 24).sub
                  (((hasDerivAt_pow 2 y).div_const 2).sub
                    ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)))).congr_deriv (by ring)
              rw [hd.deriv]
              exact h3 y (interior_subset hy))
        have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
        simpa using this
      linarith only [h4 t ht]
    have h := hcos_ub |x| (abs_nonneg x)
    have hx4 : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [Real.cos_abs, sq_abs, hx4] at h
    linarith only [h]


private lemma continuous_jointExpect :
    ∀ (d m a b : ℕ) (z : ℝ) (f : ℝ → (ℕ → ℕ) → ℝ),
      (∀ l, Continuous (fun t => f t l)) →
      Continuous (fun t => jointExpect d m a b z (f t)) := by
  intro d
  induction d with
  | zero => intro m a b z f hf; simp only [jointExpect]; exact hf _
  | succ d ih =>
    intro m a b z f hf
    simp only [jointExpect, conditional, weighted]
    exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
      (ih _ _ _ _ (fun t tail => f t (consLag (m - a + j) tail)) (fun tail => hf _)))).div_const _

/-- Only the negative part of the variance displacement is relevant to
the upper Gaussian damping envelope. -/
def lossCoeff (i : ℕ) (z : ℝ) : ℝ :=
  ((2:ℝ)^i)^2 * max 0
    (2*variance (probability (levelTilt i z)) -
      4*variance (probability ((levelTilt i z)^2)))

def negativeBudget (d m : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range d, lossCoeff i z *
    min (levelRow i m:ℝ) ((3/2)/SmallTilt.prob (levelTilt i z))

theorem literal_negative_shift_le (d m : ℕ) (z : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) :
    jointExpect d m m 0 z (fun l => max 0 (-varShift d z l)) ≤
      negativeBudget d m z := by
  have hpw (l : ℕ → ℕ) : max 0 (-varShift d z l) ≤
      ∑ i ∈ range d, lossCoeff i z*(l i:ℝ) := by
    apply max_le
    · exact Finset.sum_nonneg (fun i _ => mul_nonneg
        (mul_nonneg (sq_nonneg _) (le_max_left _ _)) (Nat.cast_nonneg _))
    · rw [varShift, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (le_max_right (0:ℝ)
            (2*variance (probability (levelTilt i z)) -
              4*variance (probability ((levelTilt i z)^2))))
          (Nat.cast_nonneg (l i))) (sq_nonneg ((2:ℝ)^i))
      unfold lossCoeff
      linarith only [h]
  have h := joint_mono_cap d m m 0 le_rfl z hz.le _ _ (fun l _ => hpw l)
  rw [joint_finset_sum (range d) d m m 0 le_rfl z hz.le] at h
  refine h.trans ?_
  unfold negativeBudget
  apply Finset.sum_le_sum
  intro i hi
  let p := SmallTilt.prob (levelTilt i z)
  have hp : 0 < p := SmallTilt.prob_pos _ (tilt_all i z hz hz1).1
  have hcapacity := joint_mono_cap d m m 0 le_rfl z hz.le
    (fun l => (l i:ℝ)) (fun _ => (levelRow i m:ℝ)) (fun l hl => by
      rw [levelRow_div]
      exact_mod_cast hl i (mem_range.mp hi))
  rw [joint_const d m m 0 le_rfl z hz.le] at hcapacity
  have hmoment : jointExpect d m m 0 z (fun l => p*(l i:ℝ)) ≤ 3/2 := by
    rw [joint_marginal d i m m 0 (mem_range.mp hi) le_rfl z hz.le (fun n : ℕ => p*(n:ℝ))]
    exact (actual_scaled_lag_moments i m 0 z hz hz1).1
  rw [joint_scale d m m 0 le_rfl z hz.le] at hmoment
  have hmean : jointExpect d m m 0 z (fun l => (l i:ℝ)) ≤ (3/2)/p := by
    apply (le_div_iff₀ hp).2
    linarith only [hmoment]
  rw [joint_scale d m m 0 le_rfl z hz.le]
  exact mul_le_mul_of_nonneg_left (le_min hcapacity hmean)
    (mul_nonneg (sq_nonneg _) (le_max_left _ _))

/-- The normalized shortfall clipped at zero; on supported paths it lies
in [0,1] because of the deterministic reserve. -/
def shortfall (d : ℕ) (z V : ℝ) (l : ℕ → ℕ) : ℝ :=
  max 0 (-varShift d z l) / ((9/25)*V)

def shortfallUpper (d m : ℕ) (z V : ℝ) : ℝ :=
  min 1 (negativeBudget d m z / ((9/25)*V))

lemma shortfall_path_bounds (d m : ℕ) (z V : ℝ) (hV : 0 < V)
    (hVref : V = refVariance d m z)
    (hres : (16/25)*V ≤ varianceReserve d m z)
    (l : ℕ → ℕ) (hl : CapOK d m l) :
    0 ≤ shortfall d z V l ∧ shortfall d z V l ≤ 1 := by
  have hd : 0 < (9/25:ℝ)*V := by positivity
  have hv := hres.trans (actual_variance_ge_reserve d m z l hl)
  rw [actual_variance d m z l hl, ← hVref] at hv
  unfold shortfall
  exact ⟨div_nonneg (le_max_left _ _) hd.le,
    (div_le_one hd).2 (max_le (by positivity) (by linarith only [hv]))⟩

lemma shortfall_mean (d m : ℕ) (z V : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hV : 0 < V) (hVref : V = refVariance d m z)
    (hres : (16/25)*V ≤ varianceReserve d m z) :
    0 ≤ shortfallUpper d m z V ∧ shortfallUpper d m z V ≤ 1 ∧
    jointExpect d m m 0 z (shortfall d z V) ≤ shortfallUpper d m z V := by
  have hd : 0 < (9/25:ℝ)*V := by positivity
  have h0 := joint_nonneg_all d m m 0 le_rfl z hz.le (shortfall d z V)
    (fun l => div_nonneg (le_max_left _ _) hd.le)
  have h1 := joint_mono_cap d m m 0 le_rfl z hz.le (shortfall d z V)
    (fun _ => 1) (fun l hl => (shortfall_path_bounds d m z V hV hVref hres l hl).2)
  rw [joint_const d m m 0 le_rfl z hz.le] at h1
  have he : shortfall d z V =
      (fun l => (1/((9/25:ℝ)*V))*max 0 (-varShift d z l)) := by
    funext l
    unfold shortfall
    ring
  have h2 := mul_le_mul_of_nonneg_left (literal_negative_shift_le d m z hz hz1)
    (show 0 ≤ 1/((9/25:ℝ)*V) by positivity)
  have h2' : jointExpect d m m 0 z (shortfall d z V) ≤
      negativeBudget d m z/((9/25)*V) := by
    rw [he, joint_scale d m m 0 le_rfl z hz.le]
    ring_nf at h2 ⊢
    linarith only [h2]
  have hle : jointExpect d m m 0 z (shortfall d z V) ≤ shortfallUpper d m z V :=
    le_min h1 h2'
  exact ⟨h0.trans hle, min_le_left _ _, hle⟩

/-- The two-point envelope in normalized frequency. -/
def chordWeight (f s : ℝ) : ℝ :=
  (1-f)*Real.exp (-(1/2)*s^2)+f*Real.exp (-(8/25)*s^2)

lemma chordWeight_nonneg (f s : ℝ) (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    0 ≤ chordWeight f s := by
  unfold chordWeight
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hf1) (Real.exp_pos _).le)
    (mul_nonneg hf (Real.exp_pos _).le)

lemma chordWeight_mono (s f g : ℝ) (h : f ≤ g) :
    chordWeight f s ≤ chordWeight g s := by
  have he : Real.exp (-(1/2:ℝ)*s^2) ≤ Real.exp (-(8/25:ℝ)*s^2) :=
    Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg s])
  have hm := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr he)
  unfold chordWeight
  linarith only [hm]

/-- This is a pointwise bound on the actual Gaussian mixture, with its
actual conditional variances and means; no independent law or selected
angular group is used. -/
theorem literal_gaussian_abs (d m k : ℕ) (z V theta : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hV : 0 < V)
    (hVref : V = refVariance d m z)
    (hres : (16/25)*V ≤ varianceReserve d m z) :
    |mixGaussian d m z theta k| ≤
      chordWeight (shortfallUpper d m z V) (Real.sqrt V*theta) := by
  let a := Real.exp (-(1/2:ℝ)*V*theta^2)
  let b := Real.exp (-(8/25:ℝ)*V*theta^2)
  have hab : a ≤ b := Real.exp_le_exp.mpr
    (by nlinarith only [mul_nonneg hV.le (sq_nonneg theta)])
  have hpw (l : ℕ → ℕ) (hl : CapOK d m l) :
      |shiftedGaussian (actualBits d m z l) theta (k:ℝ)| ≤
        (b-a)*shortfall d z V l + 0*shortfall d z V l+a := by
    let f := shortfall d z V l
    have hf := shortfall_path_bounds d m z V hV hVref hres l hl
    have heq : ((9/25:ℝ)*V)*f = max 0 (-varShift d z l) := by
      dsimp [f,shortfall]
      field_simp [hV.ne']
    have hv : V-((9/25:ℝ)*V)*f ≤ bitsVariance (actualBits d m z l) := by
      rw [actual_variance d m z l hl, ← hVref, heq]
      linarith only [le_max_right (0:ℝ) (-varShift d z l)]
    have hs := mul_le_mul_of_nonneg_right hv (sq_nonneg theta)
    have hexp : Real.exp (-(bitsVariance (actualBits d m z l)*theta^2/2)) ≤
        Real.exp ((1-f)*(-(1/2:ℝ)*V*theta^2)+f*(-(8/25:ℝ)*V*theta^2)) := by
      apply Real.exp_le_exp.mpr
      linarith only [hs]
    have hc := JointGaussianRecoveredDamping.exp_secant
      (-(1/2:ℝ)*V*theta^2) (-(8/25:ℝ)*V*theta^2) f hf.1 hf.2
    have hmag : |shiftedGaussian (actualBits d m z l) theta (k:ℝ)| ≤
        Real.exp (-(bitsVariance (actualBits d m z l)*theta^2/2)) := by
      unfold shiftedGaussian
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (Real.abs_cos_le_one _) (Real.exp_pos _).le
    have ht := hmag.trans (hexp.trans hc)
    change _ ≤ (1-f)*a+f*b at ht
    change _ ≤ (b-a)*f+0*f+a
    linarith only [ht]
  have h := joint_abs_cap d m z hz.le
    (fun l => shiftedGaussian (actualBits d m z l) theta (k:ℝ))
    (fun l => (b-a)*shortfall d z V l+0*shortfall d z V l+a) hpw
  rw [joint_linear d m m 0 le_rfl z hz.le] at h
  have hm := mul_le_mul_of_nonneg_left
    (shortfall_mean d m z V hz hz1 hV hVref hres).2.2 (sub_nonneg.mpr hab)
  change |mixGaussian d m z theta k| ≤ _
  unfold chordWeight
  rw [mul_pow, Real.sq_sqrt hV.le]
  have ha : Real.exp (-(1/2:ℝ)*(V*theta^2)) = a := by dsimp [a]; congr 1; ring
  have hb : Real.exp (-(8/25:ℝ)*(V*theta^2)) = b := by dsimp [b]; congr 1; ring
  rw [ha,hb]
  change |mixGaussian d m z theta k| ≤ _ at h
  linarith only [h,hm]

/-- Exact identity between the normalized curve and the original mixture. -/
lemma normalized_curve_eq (d m k : ℕ) (z V s : ℝ)
    (hz : 0 ≤ z) (hV : 0 < V) :
    normalizedCurve d m z V k s =
      s^2*mixGaussian d m z (s/Real.sqrt V) k := by
  unfold normalizedCurve mixGaussian
  rw [← joint_scale d m m 0 le_rfl z hz]
  congr 1
  funext l
  unfold gc normalizedA normalizedB shiftedGaussian
  have hr : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  have he : Real.exp (-(bitsVariance (actualBits d m z l)/V/2)*s^2) =
      Real.exp (-(bitsVariance (actualBits d m z l)*(s/Real.sqrt V)^2/2)) := by
    congr 1
    rw [div_pow,Real.sq_sqrt hV.le]
    field_simp [hV.ne']
  have hc : Real.cos ((bitsMean (actualBits d m z l)-(k:ℝ))/Real.sqrt V*s) =
      Real.cos ((bitsMean (actualBits d m z l)-(k:ℝ))*(s/Real.sqrt V)) := by
    congr 1
    field_simp [hr.ne']
  rw [he,hc]
  ring

lemma chord_moment_integrable (f : ℝ) (n : ℕ) :
    IntegrableOn (fun s : ℝ => s^n*chordWeight f s) (Ioi 0) := by
  have ha : IntegrableOn (fun s : ℝ => (1-f)*(s^n*Real.exp (-(1/2:ℝ)*s^2))) (Ioi 0) :=
    (gauss_moment_integrable (by norm_num : (0:ℝ)<1/2) n).const_mul (1-f)
  have hb : IntegrableOn (fun s : ℝ => f*(s^n*Real.exp (-(8/25:ℝ)*s^2))) (Ioi 0) :=
    (gauss_moment_integrable (by norm_num : (0:ℝ)<8/25) n).const_mul f
  exact (ha.add hb).congr_fun (fun s _ => by dsimp [chordWeight]; ring) measurableSet_Ioi

def referencePayment (f s0 V : ℝ) : ℝ :=
  (∫ s in Ioi s0, s^2*chordWeight f s)+
    (1/(12*V))*(∫ s in Ioi (0:ℝ), s^4*chordWeight f s)

/-- Exact two-moment expression, ready for outward scalar evaluation.
The positive coefficients make interval transport monotone. -/
theorem referencePayment_eq (f s0 V : ℝ) (hs : 0 ≤ s0) :
    referencePayment f s0 V =
      (1-f)*(∫ s in Ioi s0,s^2*Real.exp (-(1/2:ℝ)*s^2))+
      f*(∫ s in Ioi s0,s^2*Real.exp (-(8/25:ℝ)*s^2))+
      (1/(12*V))*((1-f)*(∫ s in Ioi (0:ℝ),s^4*Real.exp (-(1/2:ℝ)*s^2))+
        f*(∫ s in Ioi (0:ℝ),s^4*Real.exp (-(8/25:ℝ)*s^2))) := by
  have hsplit (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
      (∫ s in Ioi a,s^n*chordWeight f s) =
        (1-f)*(∫ s in Ioi a,s^n*Real.exp (-(1/2:ℝ)*s^2))+
        f*(∫ s in Ioi a,s^n*Real.exp (-(8/25:ℝ)*s^2)) := by
    have h0 := (gauss_moment_integrable (by norm_num : (0:ℝ)<1/2) n).mono_set
      (Ioi_subset_Ioi ha)
    have h1 := (gauss_moment_integrable (by norm_num : (0:ℝ)<8/25) n).mono_set
      (Ioi_subset_Ioi ha)
    calc
      _ = ∫ s in Ioi a,(1-f)*(s^n*Real.exp (-(1/2:ℝ)*s^2))+
          f*(s^n*Real.exp (-(8/25:ℝ)*s^2)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s _
        unfold chordWeight
        ring
      _ = _ := by
        rw [integral_add (h0.const_mul _) (h1.const_mul _),integral_const_mul,integral_const_mul]
  unfold referencePayment
  rw [hsplit 2 s0 hs,hsplit 4 0 le_rfl]

/-- The exact Gaussian part of the small-tilt signed integral on the
original polynomial's actual joint law. No free Gaussian tail,
variance-moment, lattice-error, or integrability premise remains.
The only numerical input used by the proof is the verified 16/25
reserve, supplied by the global analytic theorem in the specialization. -/
theorem low_arc_gaussian_of_reserve (d m k : ℕ) (z V a : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hV : 0 < V) (hVref : V = refVariance d m z)
    (hres : (16/25)*V ≤ varianceReserve d m z) (ha : 0 ≤ a) :
    Real.sqrt (Real.pi/2)*gaussianScore d m z V k -
      referencePayment (shortfallUpper d m z V) (Real.sqrt V*a) V ≤
    V^((3:ℝ)/2)*(∫ theta in (0:ℝ)..a,
      2*(1-Real.cos theta)*mixGaussian d m z theta k) := by
  let f := shortfallUpper d m z V
  let s0 := Real.sqrt V*a
  let g := fun t => mixGaussian d m z t k
  let nc := normalizedCurve d m z V k
  let w := chordWeight f
  let err := fun t => t^4/12*w (Real.sqrt V*t)
  have hF := shortfall_mean d m z V hz hz1 hV hVref hres
  have hs : 0 ≤ s0 := by dsimp [s0]; positivity
  have hr : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  have hV32 : V^((3:ℝ)/2) = V*Real.sqrt V := by
    rw [show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add hV,Real.rpow_one,← Real.sqrt_eq_rpow]
  have hw : Continuous w := by
    change Continuous fun s : ℝ => chordWeight f s
    unfold chordWeight
    fun_prop
  have hg : Continuous g := continuous_jointExpect d m m 0 z
    (fun t l => shiftedGaussian (actualBits d m z l) t (k:ℝ))
    (fun l => by unfold shiftedGaussian; fun_prop)
  have hga (t : ℝ) : |g t| ≤ w (Real.sqrt V*t) :=
    literal_gaussian_abs d m k z V t hz hz1 hV hVref hres
  have hwn (s : ℝ) : 0 ≤ w s := chordWeight_nonneg f s hF.1 hF.2.1
  have hnc (s : ℝ) : nc s = s^2*g (s/Real.sqrt V) :=
    normalized_curve_eq d m k z V s hz.le hV
  have hnc_abs (s : ℝ) : |nc s| ≤ s^2*w s := by
    rw [hnc,abs_mul,abs_of_nonneg (sq_nonneg s)]
    have he : Real.sqrt V*(s/Real.sqrt V)=s := by field_simp [hr.ne']
    have h := hga (s/Real.sqrt V)
    rw [he] at h
    exact mul_le_mul_of_nonneg_left h (sq_nonneg s)
  have hc : Continuous nc := by
    have he : nc = fun s => s^2*g (s/Real.sqrt V) := funext hnc
    rw [he]
    exact (continuous_pow 2).mul (hg.comp (continuous_id.div_const _))
  have hdom : IntegrableOn (fun s : ℝ => s^2*w s) (Ioi 0) :=
    chord_moment_integrable f 2
  have hnc_int : IntegrableOn nc (Ioi 0) := by
    refine hdom.mono' hc.aestronglyMeasurable (ae_of_all _ (fun s => ?_))
    rw [Real.norm_eq_abs]
    exact hnc_abs s
  have hsplit : (∫ s in Ioi (0:ℝ),nc s) =
      (∫ s in (0:ℝ)..s0,nc s)+(∫ s in Ioi s0,nc s) := by
    rw [intervalIntegral.integral_of_le hs,
      ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hnc_int.mono_set Ioc_subset_Ioi_self)
        (hnc_int.mono_set (Ioi_subset_Ioi hs)),Set.Ioc_union_Ioi_eq_Ioi hs]
  have htail : (∫ s in Ioi s0,nc s) ≤ ∫ s in Ioi s0,s^2*w s := by
    apply setIntegral_mono_on (hnc_int.mono_set (Ioi_subset_Ioi hs))
      (hdom.mono_set (Ioi_subset_Ioi hs)) measurableSet_Ioi
    intro s _
    exact (le_abs_self _).trans (hnc_abs s)
  have hpoint (t : ℝ) : t^2*g t-err t ≤ 2*(1-Real.cos t)*g t := by
    have hd := quad_sub_two_one_sub_cos_bounds t
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self (g t)) hd.1
    have h2 := mul_le_mul hd.2 (hga t) (abs_nonneg _) (by positivity : 0 ≤ t^4/12)
    dsimp [err]
    linarith only [h1,h2]
  have herr_cont : Continuous err := by dsimp [err]; fun_prop
  let mgfun : ℝ → ℝ := fun t => t^2*g t
  have hmgcont : Continuous mgfun := by
    dsimp [mgfun]
    exact (continuous_pow 2).mul hg
  have hint := intervalIntegral.integral_mono_on ha
    (((hmgcont.sub herr_cont).intervalIntegrable (μ := volume) 0 a))
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 a)
    (fun t _ => hpoint t)
  change (∫ u : ℝ in 0..a, mgfun u - err u) ≤ _ at hint
  rw [intervalIntegral.integral_sub (hmgcont.intervalIntegrable (μ := volume) 0 a)
    (herr_cont.intervalIntegrable (μ := volume) 0 a)] at hint
  have hmain_eq : V^((3:ℝ)/2)*(∫ t in (0:ℝ)..a,t^2*g t) =
      ∫ s in (0:ℝ)..s0,nc s := by
    have hcomp := intervalIntegral.integral_comp_mul_left (a:=(0:ℝ)) (b:=a)
      (c:=Real.sqrt V) nc
    simp only [mul_zero] at hcomp
    have hinv : (∫ s in (0:ℝ)..s0,nc s) =
        Real.sqrt V*∫ t in (0:ℝ)..a,nc (Real.sqrt V*t) := by
      dsimp [s0]
      rw [hcomp hr.ne',smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
    have he : (fun t => nc (Real.sqrt V*t)) = (fun t => V*(t^2*g t)) := by
      funext t
      rw [hnc,mul_pow,Real.sq_sqrt hV.le]
      have ht : Real.sqrt V*t/Real.sqrt V=t := by field_simp [hr.ne']
      rw [ht]
      ring
    rw [hinv,he,intervalIntegral.integral_const_mul,hV32]
    ring
  have hdef_eq : V^((3:ℝ)/2)*(∫ t in (0:ℝ)..a,err t) =
      (1/(12*V))*(∫ s in (0:ℝ)..s0,s^4*w s) := by
    let p := fun s : ℝ => s^4*w s
    have hcomp := intervalIntegral.integral_comp_mul_left (a:=(0:ℝ)) (b:=a)
      (c:=Real.sqrt V) p
    simp only [mul_zero] at hcomp
    have hinv : (∫ s in (0:ℝ)..s0,p s) =
        Real.sqrt V*∫ t in (0:ℝ)..a,p (Real.sqrt V*t) := by
      dsimp [s0]
      rw [hcomp hr.ne',smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
    have he : (fun t => p (Real.sqrt V*t)) = (fun t => (12*V^2)*err t) := by
      funext t
      have h4 : (Real.sqrt V)^4=V^2 := by
        rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt hV.le]
      dsimp [p,err]
      rw [mul_pow,h4]
      ring
    change _ = (1/(12*V))*(∫ s in (0:ℝ)..s0,p s)
    rw [hinv,he,intervalIntegral.integral_const_mul,hV32]
    field_simp [hV.ne']
  have hdef_le : (∫ s in (0:ℝ)..s0,s^4*w s) ≤
      ∫ s in Ioi (0:ℝ),s^4*w s := by
    rw [intervalIntegral.integral_of_le hs]
    exact setIntegral_mono_set (chord_moment_integrable f 4)
      (ae_of_all _ (fun s => mul_nonneg (show 0 ≤ s^4 by positivity) (hwn s)))
      (Filter.Eventually.of_forall (fun s hs => hs.1))
  have hfull := actual_gaussian_integral_lower d m z V k hz.le hV hVref hres
  change _ ≤ ∫ s in Ioi (0:ℝ),nc s at hfull
  have hmul := mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg hV.le ((3:ℝ)/2))
  rw [mul_sub,hmain_eq,hdef_eq] at hmul
  have hdef := mul_le_mul_of_nonneg_left hdef_le (show 0 ≤ 1/(12*V) by positivity)
  change Real.sqrt (Real.pi/2)*gaussianScore d m z V k-referencePayment f s0 V ≤
    V^((3:ℝ)/2)*(∫ t in (0:ℝ)..a,2*(1-Real.cos t)*g t)
  unfold referencePayment
  linarith only [hfull,hsplit,htail,hmul,hdef]

/-- Small-tilt Gaussian low-arc endpoint on the literal log-depth.
All variance reserve hypotheses are derived by #420. -/
theorem literal_small_tilt_gaussian_payment (m k : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1/8) (hN : 128 ≤ (m:ℝ)*lam) :
    let d := Nat.log 2 m+1
    let z := Real.exp (-lam)
    let V0 := V m lam
    let a := 9*lam/32
    Real.sqrt (Real.pi/2)*gaussianScore d m z V0 k -
      referencePayment (shortfallUpper d m z V0) (Real.sqrt V0*a) V0 ≤
    V0^((3:ℝ)/2)*(∫ theta in (0:ℝ)..a,
      2*(1-Real.cos theta)*mixGaussian d m z theta k) := by
  dsimp only
  have hm : 0 < (m:ℝ) := by
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn hl.le
    linarith only [hN,hh]
  have hVlo := GlobalVariancePotential.variance_lower m lam hl hl8 hN
  have hV : 0 < V m lam := (show 0 < (23/18:ℝ)*(m:ℝ)/lam by positivity).trans_le hVlo
  have hVref := (refVariance_eq_V m lam).symm
  have hres := GlobalVariancePotential.actual_reserve m lam hl hl8 hN
  rw [refVariance_eq_V m lam] at hres
  exact low_arc_gaussian_of_reserve _ _ _ _ _ _ (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by linarith)) hV hVref hres (by positivity)

#print axioms literal_negative_shift_le
#print axioms literal_gaussian_abs
#print axioms literal_small_tilt_gaussian_payment

end
end Swarm.BBFM7.VarianceShortfallReference
