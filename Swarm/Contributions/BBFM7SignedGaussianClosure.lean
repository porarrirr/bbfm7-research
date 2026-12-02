import Swarm.Contributions.BBFM7SignedSlabPayments

/-! Gaussian reference correction at the literal shift-four saddle.
The full signed Gaussian lower bound, absolute high-frequency
Gaussian tail, and lattice multiplier defect are connected to the
same one-layer real quadrature used by the low and middle source arcs.
No Gaussian integral lower bound is supplied as a premise. -/

open Finset Set MeasureTheory Polynomial BinaryResearch
open scoped BigOperators Interval

namespace Swarm.BBFM7.SignedGaussianClosure

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.SignedError
open ReferenceVariance OuterReferenceMoments OuterDependentMoments
open ActualGaussianIntegral ActualSignedArc128 ExactShiftedGaussian
open OuterFourierDamping SlabSourceBounds SlabQuadrature SignedSlabPayments

noncomputable section
set_option maxHeartbeats 4000000

structure GaussianOK (m : ℕ) (lam : ℝ) (w : AngularCell) : Prop where
  index : w.j < depth m
  row : 0 < levelRow w.j m
  dampMin : 8/25 ≤ w.damp
  extraNonneg : 0 ≤ w.extra
  fracNonneg : 0 ≤ w.frac
  fracLe : w.frac ≤ 1
  fracBound : min 1 ((3/2)/(SmallTilt.prob (levelTilt w.j (ztilt lam))*
    (levelRow w.j m:ℝ))) ≤ w.frac
  originalBound : ∀ i < depth m, w.o i ≤ 2*variance (probability (levelTilt i (ztilt lam)))
  mergedBound : ∀ i < depth m, w.g i ≤ 4*variance (probability ((levelTilt i (ztilt lam))^2))
  baseBound : w.damp*V m lam ≤ groupBase (depth m) m w.o w.g
  extraBound : w.extra*V m lam ≤ (levelRow w.j m:ℝ)*((2:ℝ)^w.j)^2/2*
    max 0 (w.o w.j-w.g w.j)

def mixAt (m k : ℕ) (lam s : ℝ) : ℝ :=
  mixGaussian (depth m) m (ztilt lam) (s/R m lam) k

theorem mixAt_cont (m k : ℕ) (lam : ℝ) : Continuous (mixAt m k lam) := by
  unfold mixAt mixGaussian
  apply joint_continuous
  intro p
  unfold shiftedGaussian
  fun_prop

theorem actual_reserve_of_gaussian_cell (m : ℕ) (lam : ℝ) (w : AngularCell)
    (hv : 0 < V m lam) (hw : GaussianOK m lam w) :
    (16/25)*V m lam ≤ varianceReserve (depth m) m (ztilt lam) := by
  have h : 2*groupBase (depth m) m w.o w.g ≤
      varianceReserve (depth m) m (ztilt lam) := by
    rw [groupBase,varianceReserve,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hh := mul_le_mul_of_nonneg_left
      (min_le_min (hw.originalBound i (mem_range.mp hi)) (hw.mergedBound i (mem_range.mp hi)))
      (show 0 ≤ (levelRow i m:ℝ)*((2:ℝ)^i)^2 by positivity)
    nlinarith only [hh]
  have h2 := mul_le_mul_of_nonneg_right hw.dampMin hv.le
  linarith only [h,hw.baseBound,h2]

/-- Literal absolute Gaussian weighted by an even power, using the
same selected layer and mean chord as the actual Fourier arcs. -/
theorem gaussian_weighted_abs (m k : ℕ) (lam s : ℝ) (w : AngularCell)
    (hl : 0 < lam) (hv : 0 < V m lam) (hw : GaussianOK m lam w) (n : ℕ) :
    s^(2*n)*|mixAt m k lam s| ≤ chord w n s := by
  have hz : 0 < ztilt lam := Real.exp_pos _
  have hz1 : ztilt lam ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hphase : |mixAt m k lam s| ≤ Real.exp (-w.damp*s^2)*E m lam (W m w s) := by
    unfold mixAt mixGaussian
    rw [← joint_scale (depth m) m m 0 le_rfl (ztilt lam) hz.le]
    refine joint_abs_cap (depth m) m (ztilt lam) hz.le _ _ ?_
    intro p hp
    exact single_layer_gaussian (depth m) m w.j (ztilt lam) (V m lam) w.damp
      w.extra s w.o w.g p k hv hw.index hp hw.originalBound hw.mergedBound hw.baseBound hw.extraBound
  have hmean := (lag_fraction_mean (depth m) m w.j hw.index hw.row
    (ztilt lam) hz hz1).trans hw.fracBound
  have hr := reward_chord (depth m) m w.j hw.index (ztilt lam) w.extra s w.frac
    hz.le hw.extraNonneg hmean
  have h := mul_le_mul_of_nonneg_right hr (Real.exp_nonneg (-w.damp*s^2))
  have hscaled : Real.exp (-w.damp*s^2)*E m lam (W m w s) ≤
      Real.exp (-w.damp*s^2)*(w.frac+(1-w.frac)*Real.exp (-(w.extra*s^2))) := by
    unfold E W
    simpa only [mul_comm] using h
  have hp := mul_le_mul_of_nonneg_left (hphase.trans hscaled)
    (show 0 ≤ s^(2*n) by rw [pow_mul]; positivity)
  unfold chord H
  rw [show -(w.damp+w.extra)*s^2 = -w.damp*s^2+ -(w.extra*s^2) by ring,Real.exp_add]
  nlinarith only [hp]

private lemma chord_integrable (w : AngularCell) (n : ℕ) (a : ℝ)
    (hd : 0 < w.damp) (hc : 0 ≤ w.extra) (ha : 0 ≤ a) :
    IntegrableOn (chord w n) (Ioi a) := by
  unfold chord H
  exact (((gauss_moment_integrable hd (2*n)).mono_set (Ioi_subset_Ioi ha)).const_mul
    w.frac).add (((gauss_moment_integrable (by linarith : 0 < w.damp+w.extra)
      (2*n)).mono_set (Ioi_subset_Ioi ha)).const_mul (1-w.frac))

private lemma chord_tail_payment (w : AngularCell) (n : ℕ) (a l : ℝ)
    (hd : 0 < w.damp) (hc : 0 ≤ w.extra) (hf : 0 ≤ w.frac) (hf1 : w.frac ≤ 1)
    (ha : 0 ≤ a) (hal : a ≤ l) :
    (∫ s in Ioi l,chord w n s) ≤ rewardPayment w a none n := by
  have hl : 0 ≤ l := ha.trans hal
  have h1 := evenMoment_tail_sound w.damp a l n hd ha hal
  have h2 := evenMoment_tail_sound (w.damp+w.extra) a l n (by linarith) ha hal
  unfold chord H rewardPayment
  rw [integral_add (((gauss_moment_integrable hd (2*n)).mono_set
    (Ioi_subset_Ioi hl)).const_mul w.frac)
    (((gauss_moment_integrable (by linarith : 0 < w.damp+w.extra) (2*n)).mono_set
      (Ioi_subset_Ioi hl)).const_mul (1-w.frac)),integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hf)
    (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hf1))

theorem gaussian_curve_eq (m k : ℕ) (lam s : ℝ) (hv : 0 < V m lam) :
    normalizedCurve (depth m) m (ztilt lam) (V m lam) k s =
      s^2*mixAt m k lam s := by
  have hr := Real.sqrt_pos.2 hv
  unfold normalizedCurve mixAt mixGaussian
  rw [← joint_scale (depth m) m m 0 le_rfl (ztilt lam) (Real.exp_pos _).le]
  apply congrArg (jointExpect (depth m) m m 0 (ztilt lam))
  funext p
  unfold gc normalizedA normalizedB shiftedGaussian
  have he : Real.exp (-(bitsVariance (actualBits (depth m) m (ztilt lam) p)/
      V m lam/2)*s^2) =
      Real.exp (-(bitsVariance (actualBits (depth m) m (ztilt lam) p)*
        (s/R m lam)^2/2)) := by
    congr 1
    rw [div_pow,Real.sq_sqrt hv.le]
    field_simp [hv.ne']
  have hc : Real.cos ((bitsMean (actualBits (depth m) m (ztilt lam) p)-(k:ℝ))/
      R m lam*s) = Real.cos ((bitsMean (actualBits (depth m) m (ztilt lam) p)-
        (k:ℝ))*(s/R m lam)) := by
    congr 1
    ring
  rw [he,hc]
  ring

private lemma gaussian_curve_integrable (m k : ℕ) (lam : ℝ) (w : AngularCell)
    (hl : 0 < lam) (hv : 0 < V m lam) (hw : GaussianOK m lam w) :
    IntegrableOn (normalizedCurve (depth m) m (ztilt lam) (V m lam) k) (Ioi 0) := by
  have hcont : Continuous (normalizedCurve (depth m) m (ztilt lam) (V m lam) k) := by
    have he : normalizedCurve (depth m) m (ztilt lam) (V m lam) k =
        fun s => s^2*mixAt m k lam s := funext (fun s => gaussian_curve_eq m k lam s hv)
    rw [he]
    exact (continuous_pow 2).mul (mixAt_cont m k lam)
  refine (chord_integrable w 1 0 (by linarith [hw.dampMin]) hw.extraNonneg le_rfl).mono'
    hcont.aestronglyMeasurable (ae_of_all _ (fun s => ?_))
  rw [Real.norm_eq_abs,gaussian_curve_eq m k lam s hv,abs_mul,abs_of_nonneg (sq_nonneg s)]
  exact gaussian_weighted_abs m k lam s w hl hv hw 1

theorem gaussian_reference_tail (m k : ℕ) (lam a s0 : ℝ) (w : AngularCell)
    (hl : 0 < lam) (hv : 0 < V m lam) (hw : GaussianOK m lam w)
    (ha : 0 ≤ a) (has : a ≤ s0) :
    (∫ s in Ioi s0,normalizedCurve (depth m) m (ztilt lam) (V m lam) k s) ≤
      rewardPayment w a none 1 := by
  have hs : 0 ≤ s0 := ha.trans has
  have h1 := setIntegral_mono_on
    ((gaussian_curve_integrable m k lam w hl hv hw).mono_set (Ioi_subset_Ioi hs))
    (chord_integrable w 1 s0 (by linarith [hw.dampMin]) hw.extraNonneg hs)
    measurableSet_Ioi (fun s _ => by
      rw [gaussian_curve_eq m k lam s hv]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg s)).trans
        (gaussian_weighted_abs m k lam s w hl hv hw 1))
  exact h1.trans (chord_tail_payment w 1 a s0 (by linarith [hw.dampMin])
    hw.extraNonneg hw.fracNonneg hw.fracLe ha has)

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



theorem lattice_defect_bounds (m : ℕ) (lam s : ℝ) (hv : 0 < V m lam) :
    0 ≤ s^2-multiplier m lam s ∧
      s^2-multiplier m lam s ≤ s^4/(12*V m lam) := by
  have h := quad_sub_two_one_sub_cos_bounds (s/R m lam)
  have he : V m lam*(s/R m lam)^2=s^2 := by
    rw [div_pow,Real.sq_sqrt hv.le]
    field_simp [hv.ne']
  have hR4 : (R m lam)^4=V m lam^2 := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,Real.sq_sqrt hv.le]
  have he4 : V m lam*((s/R m lam)^4/12)=s^4/(12*V m lam) := by
    rw [div_pow,hR4]
    field_simp [hv.ne']
  have h1 := mul_le_mul_of_nonneg_left h.2 hv.le
  unfold multiplier
  exact ⟨sub_nonneg.mpr (multiplier_bounds m lam s hv).2,by linarith only [he,he4,h1]⟩

/-- Lattice loss is bounded by the absolute Gaussian envelope, not by
the signed Gaussian. This is exactly the checker r=4 payment. -/
theorem gaussian_lattice_payment (m k : ℕ) (lam s0 : ℝ) (w : AngularCell)
    (hl : 0 < lam) (hv : 0 < V m lam) (hw : GaussianOK m lam w)
    (hs : 0 ≤ s0) :
    (∫ s in (0:ℝ)..s0,(s^2-multiplier m lam s)*mixAt m k lam s) ≤
      (1/(12*V m lam))*rewardPayment w 0 none 2 := by
  have hm : Continuous (multiplier m lam) := by unfold multiplier; fun_prop
  have hF : Continuous (fun s => (s^2-multiplier m lam s)*mixAt m k lam s) :=
    ((continuous_pow 2).sub hm).mul (mixAt_cont m k lam)
  have hG : Continuous (fun s => (1/(12*V m lam))*chord w 2 s) := by
    unfold chord H; fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) hs
    (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _)
    (fun s _ => by
      have hd := lattice_defect_bounds m lam s hv
      have h1 := mul_le_mul_of_nonneg_left (le_abs_self (mixAt m k lam s)) hd.1
      have h2 := mul_le_mul_of_nonneg_right hd.2 (abs_nonneg (mixAt m k lam s))
      have h3 := mul_le_mul_of_nonneg_left (gaussian_weighted_abs m k lam s w hl hv hw 2)
        (show 0 ≤ 1/(12*V m lam) by positivity)
      ring_nf at h1 h2 h3 ⊢
      nlinarith only [h1,h2,h3])
  rw [intervalIntegral.integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (rewardPayment_sound w 0 0 s0 none 2 (by linarith [hw.dampMin]) hw.extraNonneg
      hw.fracNonneg hw.fracLe le_rfl le_rfl hs (by simp)) (by positivity))

/-- The actual score lower bound with normalized displacement moments.
The constants here are just the two signed moment upper bounds
required by the checker, not a lower bound on an unknown integral. -/
theorem gaussian_score_from_moments (m k : ℕ) (lam D0 A0 : ℝ)
    (hl : 0 < lam) (hv : 0 < V m lam)
    (hk : (k:ℝ)=refMean (depth m) m (ztilt lam)-4/lam)
    (hD : E m lam (fun p => varShift (depth m) (ztilt lam) p/(V m lam)) ≤ D0)
    (hA : E m lam (fun p => ((lam*meanLoss (depth m) (ztilt lam) p-4)/
      (lam*R m lam))^2) ≤ A0^2) :
    1-(3/2)*D0-(13/5)*A0^2 ≤ gaussianScore (depth m) m (ztilt lam) (V m lam) k := by
  let f := fun p => varShift (depth m) (ztilt lam) p/(V m lam)
  let g := fun p => ((lam*meanLoss (depth m) (ztilt lam) p-4)/(lam*R m lam))^2
  have hr := Real.sqrt_pos.2 hv
  have hz := (Real.exp_pos (-lam)).le
  have he : (fun p => 1-(3/2)*(varShift (depth m) (ztilt lam) p/(V m lam))-
      (13/5)*((refMean (depth m) m (ztilt lam)-(k:ℝ)-meanLoss (depth m) (ztilt lam) p)/
        R m lam)^2) = (fun p => (-(3/2))*f p+ (-(13/5))*g p+1) := by
    funext p
    dsimp [f,g]
    rw [hk]
    have hh : (refMean (depth m) m (ztilt lam)-
        (refMean (depth m) m (ztilt lam)-4/lam)-meanLoss (depth m) (ztilt lam) p)/
          R m lam = -((lam*meanLoss (depth m) (ztilt lam) p-4)/(lam*R m lam)) := by
      field_simp [hl.ne',hr.ne']
      ring
    rw [hh,neg_sq]
    ring
  unfold gaussianScore
  rw [he,joint_linear (depth m) m m 0 le_rfl (ztilt lam) hz]
  change _ ≤ -(3/2)*E m lam f + -(13/5)*E m lam g+1
  linarith only [hD,hA]

/-- This is the full Gaussian term G in the scalar checker.
The reserve is derived from the actual group table. -/
theorem full_gaussian_lower (m k : ℕ) (lam D0 A0 : ℝ) (w : AngularCell)
    (hl : 0 < lam) (hv : 0 < V m lam) (hw : GaussianOK m lam w)
    (hk : (k:ℝ)=refMean (depth m) m (ztilt lam)-4/lam)
    (hD : E m lam (fun p => varShift (depth m) (ztilt lam) p/(V m lam)) ≤ D0)
    (hA : E m lam (fun p => ((lam*meanLoss (depth m) (ztilt lam) p-4)/
      (lam*R m lam))^2) ≤ A0^2)
    (hG : 0 ≤ 1-(3/2)*D0-(13/5)*A0^2) :
    (1253/1000)*(1-(3/2)*D0-(13/5)*A0^2) ≤
      ∫ s in Ioi (0:ℝ),normalizedCurve (depth m) m (ztilt lam) (V m lam) k s := by
  have hres := actual_reserve_of_gaussian_cell m lam w hv hw
  have h := actual_gaussian_integral_lower (depth m) m (ztilt lam) (V m lam) k
    (Real.exp_pos _).le hv (refVariance_eq_V m lam).symm hres
  have hs := gaussian_score_from_moments m k lam D0 A0 hl hv hk hD hA
  have hp : (1253/1000:ℝ) ≤ Real.sqrt (Real.pi/2) := by
    calc
      _ = Real.sqrt ((1253/1000:ℝ)^2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_d4])
  exact (mul_le_mul hp hs hG (Real.sqrt_nonneg _)).trans h

/-- The exact truncated signed Gaussian lower bound used in the
final assembly. Tail and lattice can select different layers. -/
theorem truncated_gaussian_lower (m k : ℕ) (lam s0 a D0 A0 : ℝ)
    (wt wd : AngularCell) (hl : 0 < lam) (hv : 0 < V m lam)
    (ht : GaussianOK m lam wt) (hd : GaussianOK m lam wd)
    (ha : 0 ≤ a) (has : a ≤ s0)
    (hk : (k:ℝ)=refMean (depth m) m (ztilt lam)-4/lam)
    (hD : E m lam (fun p => varShift (depth m) (ztilt lam) p/(V m lam)) ≤ D0)
    (hA : E m lam (fun p => ((lam*meanLoss (depth m) (ztilt lam) p-4)/
      (lam*R m lam))^2) ≤ A0^2)
    (hG : 0 ≤ 1-(3/2)*D0-(13/5)*A0^2) :
    (1253/1000)*(1-(3/2)*D0-(13/5)*A0^2)-
      rewardPayment wt a none 1-(1/(12*V m lam))*rewardPayment wd 0 none 2 ≤
    ∫ s in (0:ℝ)..s0,multiplier m lam s*mixAt m k lam s := by
  have hs : 0 ≤ s0 := ha.trans has
  have hi := gaussian_curve_integrable m k lam wt hl hv ht
  have hsplit : (∫ s in Ioi (0:ℝ),normalizedCurve (depth m) m (ztilt lam) (V m lam) k s) =
      (∫ s in (0:ℝ)..s0,normalizedCurve (depth m) m (ztilt lam) (V m lam) k s)+
      (∫ s in Ioi s0,normalizedCurve (depth m) m (ztilt lam) (V m lam) k s) := by
    rw [intervalIntegral.integral_of_le hs,
      ← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hs)),
      Set.Ioc_union_Ioi_eq_Ioi hs]
  have h1 := full_gaussian_lower m k lam D0 A0 wt hl hv ht hk hD hA hG
  have h2 := gaussian_reference_tail m k lam a s0 wt hl hv ht ha has
  have h3 := gaussian_lattice_payment m k lam s0 wd hl hv hd hs
  have he : (fun s => normalizedCurve (depth m) m (ztilt lam) (V m lam) k s) =
      (fun s => multiplier m lam s*mixAt m k lam s+
        (s^2-multiplier m lam s)*mixAt m k lam s) := by
    funext s
    rw [gaussian_curve_eq m k lam s hv]
    ring
  have hsplit2 : (∫ s in (0:ℝ)..s0,normalizedCurve (depth m) m (ztilt lam) (V m lam) k s) =
      (∫ s in (0:ℝ)..s0,multiplier m lam s*mixAt m k lam s)+
      (∫ s in (0:ℝ)..s0,(s^2-multiplier m lam s)*mixAt m k lam s) := by
    rw [he]
    have hm : Continuous (multiplier m lam) := by unfold multiplier; fun_prop
    exact intervalIntegral.integral_add ((hm.mul (mixAt_cont m k lam)).intervalIntegrable _ _)
      ((((continuous_pow 2).sub hm).mul (mixAt_cont m k lam)).intervalIntegrable _ _)
  linarith only [h1,h2,h3,hsplit,hsplit2]

end

#print axioms actual_reserve_of_gaussian_cell
#print axioms gaussian_reference_tail
#print axioms gaussian_lattice_payment
#print axioms truncated_gaussian_lower

end Swarm.BBFM7.SignedGaussianClosure
