import Swarm.Contributions.BBFM7OuterReferenceMoments

/-! Global analytic dyadic potential for the literal small-tilt variance reserve.
The nonnegative twelfth derivative replaces the pivot search and all interval
checks. The absolute variation estimate is the exact proof from the verified
#410 module, exposed without its old reference-variance lower bound. -/

open Finset MeasureTheory Set
open scoped BigOperators

namespace Swarm.BBFM7.GlobalVariancePotential
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open RetainedFourier.SignedError RetainedFourier.SourceTaylor
open ReferenceVariance ExactShiftedGaussian ActualGaussianIntegral
open ActualSignedArc128 OuterReferenceMoments

noncomputable section
set_option maxHeartbeats 4000000

private lemma D_eq_two_pow (i : ℕ) : D i = (2 : ℝ) ^ i := by
  unfold D stride; push_cast; rfl

private lemma hasDerivAt_sinh' (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have h1 : HasDerivAt (fun y => (Real.exp y - Real.exp (-y)) / 2)
      ((Real.exp x - Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  convert h1 using 1
  · funext y; exact Real.sinh_eq y
  · rw [Real.cosh_eq]; ring

private lemma hasDerivAt_cosh' (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have h1 : HasDerivAt (fun y => (Real.exp y + Real.exp (-y)) / 2)
      ((Real.exp x + Real.exp (-x) * (-1)) / 2) x :=
    ((Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2
  convert h1 using 1
  · funext y; exact Real.cosh_eq y
  · rw [Real.sinh_eq]; ring

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith only [h]

private lemma one_le_cosh' (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
  have h1 : 2 * Real.exp x ≤ Real.exp x ^ 2 + 1 := by nlinarith only [hsq]
  have h2 : 2 ≤ Real.exp x + (Real.exp x)⁻¹ := by
    apply le_of_mul_le_mul_right _ hpos
    have hR : (Real.exp x + (Real.exp x)⁻¹) * Real.exp x = Real.exp x ^ 2 + 1 := by
      field_simp [hpos.ne']
    rw [hR]; exact h1
  linarith only [h2]

private def f0 (x : ℝ) : ℝ :=
    ((0 : ℝ) + (2400 : ℝ) * x ^ 1 + (-77 : ℝ) * x ^ 3 + (2 : ℝ) * x ^ 5) * Real.cosh (2 * x) +
    ((0 : ℝ) + (-5580 : ℝ) * x ^ 0) * Real.sinh (2 * x) +
    ((0 : ℝ) + (3200 : ℝ) * x ^ 1 + (616 : ℝ) * x ^ 3 + (-64 : ℝ) * x ^ 5) * Real.cosh x +
    ((0 : ℝ)) * Real.sinh x + ((0 : ℝ) + (5600 : ℝ) * x ^ 1 + (539 : ℝ) * x ^ 3 + (-62 : ℝ) * x ^ 5)

private def f1 (x : ℝ) : ℝ :=
    ((0 : ℝ) + (-8760 : ℝ) * x ^ 0 + (-231 : ℝ) * x ^ 2 + (10 : ℝ) * x ^ 4) * Real.cosh (2 * x) +
    ((0 : ℝ) + (4800 : ℝ) * x ^ 1 + (-154 : ℝ) * x ^ 3 + (4 : ℝ) * x ^ 5) * Real.sinh (2 * x) +
    ((0 : ℝ) + (3200 : ℝ) * x ^ 0 + (1848 : ℝ) * x ^ 2 + (-320 : ℝ) * x ^ 4) * Real.cosh x +
    ((0 : ℝ) + (3200 : ℝ) * x ^ 1 + (616 : ℝ) * x ^ 3 + (-64 : ℝ) * x ^ 5) * Real.sinh x + ((0 : ℝ) + (5600 : ℝ) * x ^ 0 + (1617 : ℝ) * x ^ 2 + (-310 : ℝ) * x ^ 4)

private def f2 (x : ℝ) : ℝ :=
    ((0 : ℝ) + (9138 : ℝ) * x ^ 1 + (-268 : ℝ) * x ^ 3 + (8 : ℝ) * x ^ 5) * Real.cosh (2 * x) +
    ((0 : ℝ) + (-12720 : ℝ) * x ^ 0 + (-924 : ℝ) * x ^ 2 + (40 : ℝ) * x ^ 4) * Real.sinh (2 * x) +
    ((0 : ℝ) + (6896 : ℝ) * x ^ 1 + (-664 : ℝ) * x ^ 3 + (-64 : ℝ) * x ^ 5) * Real.cosh x +
    ((0 : ℝ) + (6400 : ℝ) * x ^ 0 + (3696 : ℝ) * x ^ 2 + (-640 : ℝ) * x ^ 4) * Real.sinh x + ((0 : ℝ) + (3234 : ℝ) * x ^ 1 + (-1240 : ℝ) * x ^ 3)

private def f3 (x : ℝ) : ℝ :=
    ((0 : ℝ) + (-16302 : ℝ) * x ^ 0 + (-2652 : ℝ) * x ^ 2 + (120 : ℝ) * x ^ 4) * Real.cosh (2 * x) +
    ((0 : ℝ) + (16428 : ℝ) * x ^ 1 + (-376 : ℝ) * x ^ 3 + (16 : ℝ) * x ^ 5) * Real.sinh (2 * x) +
    ((0 : ℝ) + (13296 : ℝ) * x ^ 0 + (1704 : ℝ) * x ^ 2 + (-960 : ℝ) * x ^ 4) * Real.cosh x +
    ((0 : ℝ) + (14288 : ℝ) * x ^ 1 + (-3224 : ℝ) * x ^ 3 + (-64 : ℝ) * x ^ 5) * Real.sinh x + ((0 : ℝ) + (3234 : ℝ) * x ^ 0 + (-3720 : ℝ) * x ^ 2)

private def f4 (x : ℝ) : ℝ :=
    ((0 : ℝ) + (27552 : ℝ) * x ^ 1 + (-272 : ℝ) * x ^ 3 + (32 : ℝ) * x ^ 5) * Real.cosh (2 * x) +
    ((0 : ℝ) + (-16176 : ℝ) * x ^ 0 + (-6432 : ℝ) * x ^ 2 + (320 : ℝ) * x ^ 4) * Real.sinh (2 * x) +
    ((0 : ℝ) + (17696 : ℝ) * x ^ 1 + (-7064 : ℝ) * x ^ 3 + (-64 : ℝ) * x ^ 5) * Real.cosh x +
    ((0 : ℝ) + (27584 : ℝ) * x ^ 0 + (-7968 : ℝ) * x ^ 2 + (-1280 : ℝ) * x ^ 4) * Real.sinh x + ((0 : ℝ) + (-7440 : ℝ) * x ^ 1)

private def f5 (x : ℝ) : ℝ :=
    ((0 : ℝ) + (-4800 : ℝ) * x ^ 0 + (-13680 : ℝ) * x ^ 2 + (800 : ℝ) * x ^ 4) * Real.cosh (2 * x) +
    ((0 : ℝ) + (42240 : ℝ) * x ^ 1 + (736 : ℝ) * x ^ 3 + (64 : ℝ) * x ^ 5) * Real.sinh (2 * x) +
    ((0 : ℝ) + (45280 : ℝ) * x ^ 0 + (-29160 : ℝ) * x ^ 2 + (-1600 : ℝ) * x ^ 4) * Real.cosh x +
    ((0 : ℝ) + (1760 : ℝ) * x ^ 1 + (-12184 : ℝ) * x ^ 3 + (-64 : ℝ) * x ^ 5) * Real.sinh x + ((0 : ℝ) + (-7440 : ℝ) * x ^ 0)

private def f6 (x : ℝ) : ℝ :=
    ((0 : ℝ) + (57120 : ℝ) * x ^ 1 + (4672 : ℝ) * x ^ 3 + (128 : ℝ) * x ^ 5) * Real.cosh (2 * x) +
    ((0 : ℝ) + (32640 : ℝ) * x ^ 0 + (-25152 : ℝ) * x ^ 2 + (1920 : ℝ) * x ^ 4) * Real.sinh (2 * x) +
    ((0 : ℝ) + (-56560 : ℝ) * x ^ 1 + (-18584 : ℝ) * x ^ 3 + (-64 : ℝ) * x ^ 5) * Real.cosh x +
    ((0 : ℝ) + (47040 : ℝ) * x ^ 0 + (-65712 : ℝ) * x ^ 2 + (-1920 : ℝ) * x ^ 4) * Real.sinh x + ((0 : ℝ))

private def f7 (x : ℝ) : ℝ :=
    ((0 : ℝ) + (122400 : ℝ) * x ^ 0 + (-36288 : ℝ) * x ^ 2 + (4480 : ℝ) * x ^ 4) * Real.cosh (2 * x) +
    ((0 : ℝ) + (63936 : ℝ) * x ^ 1 + (17024 : ℝ) * x ^ 3 + (256 : ℝ) * x ^ 5) * Real.sinh (2 * x) +
    ((0 : ℝ) + (-9520 : ℝ) * x ^ 0 + (-121464 : ℝ) * x ^ 2 + (-2240 : ℝ) * x ^ 4) * Real.cosh x +
    ((0 : ℝ) + (-187984 : ℝ) * x ^ 1 + (-26264 : ℝ) * x ^ 3 + (-64 : ℝ) * x ^ 5) * Real.sinh x + ((0 : ℝ))

private def f8 (x : ℝ) : ℝ :=
    ((0 : ℝ) + (55296 : ℝ) * x ^ 1 + (51968 : ℝ) * x ^ 3 + (512 : ℝ) * x ^ 5) * Real.cosh (2 * x) +
    ((0 : ℝ) + (308736 : ℝ) * x ^ 0 + (-21504 : ℝ) * x ^ 2 + (10240 : ℝ) * x ^ 4) * Real.sinh (2 * x) +
    ((0 : ℝ) + (-430912 : ℝ) * x ^ 1 + (-35224 : ℝ) * x ^ 3 + (-64 : ℝ) * x ^ 5) * Real.cosh x +
    ((0 : ℝ) + (-197504 : ℝ) * x ^ 0 + (-200256 : ℝ) * x ^ 2 + (-2560 : ℝ) * x ^ 4) * Real.sinh x + ((0 : ℝ))

private def f9 (x : ℝ) : ℝ :=
    ((0 : ℝ) + (672768 : ℝ) * x ^ 0 + (112896 : ℝ) * x ^ 2 + (23040 : ℝ) * x ^ 4) * Real.cosh (2 * x) +
    ((0 : ℝ) + (67584 : ℝ) * x ^ 1 + (144896 : ℝ) * x ^ 3 + (1024 : ℝ) * x ^ 5) * Real.sinh (2 * x) +
    ((0 : ℝ) + (-628416 : ℝ) * x ^ 0 + (-305928 : ℝ) * x ^ 2 + (-2880 : ℝ) * x ^ 4) * Real.cosh x +
    ((0 : ℝ) + (-831424 : ℝ) * x ^ 1 + (-45464 : ℝ) * x ^ 3 + (-64 : ℝ) * x ^ 5) * Real.sinh x + ((0 : ℝ))

private def f10 (x : ℝ) : ℝ :=
    ((0 : ℝ) + (360960 : ℝ) * x ^ 1 + (381952 : ℝ) * x ^ 3 + (2048 : ℝ) * x ^ 5) * Real.cosh (2 * x) +
    ((0 : ℝ) + (1413120 : ℝ) * x ^ 0 + (660480 : ℝ) * x ^ 2 + (51200 : ℝ) * x ^ 4) * Real.sinh (2 * x) +
    ((0 : ℝ) + (-1443280 : ℝ) * x ^ 1 + (-56984 : ℝ) * x ^ 3 + (-64 : ℝ) * x ^ 5) * Real.cosh x +
    ((0 : ℝ) + (-1459840 : ℝ) * x ^ 0 + (-442320 : ℝ) * x ^ 2 + (-3200 : ℝ) * x ^ 4) * Real.sinh x + ((0 : ℝ))

private def f11 (x : ℝ) : ℝ :=
    ((0 : ℝ) + (3187200 : ℝ) * x ^ 0 + (2466816 : ℝ) * x ^ 2 + (112640 : ℝ) * x ^ 4) * Real.cosh (2 * x) +
    ((0 : ℝ) + (2042880 : ℝ) * x ^ 1 + (968704 : ℝ) * x ^ 3 + (4096 : ℝ) * x ^ 5) * Real.sinh (2 * x) +
    ((0 : ℝ) + (-2903120 : ℝ) * x ^ 0 + (-613272 : ℝ) * x ^ 2 + (-3520 : ℝ) * x ^ 4) * Real.cosh x +
    ((0 : ℝ) + (-2327920 : ℝ) * x ^ 1 + (-69784 : ℝ) * x ^ 3 + (-64 : ℝ) * x ^ 5) * Real.sinh x + ((0 : ℝ))

private def f12 (x : ℝ) : ℝ :=
    ((0 : ℝ) + (9019392 : ℝ) * x ^ 1 + (2387968 : ℝ) * x ^ 3 + (8192 : ℝ) * x ^ 5) * Real.cosh (2 * x) +
    ((0 : ℝ) + (8417280 : ℝ) * x ^ 0 + (7839744 : ℝ) * x ^ 2 + (245760 : ℝ) * x ^ 4) * Real.sinh (2 * x) +
    ((0 : ℝ) + (-3554464 : ℝ) * x ^ 1 + (-83864 : ℝ) * x ^ 3 + (-64 : ℝ) * x ^ 5) * Real.cosh x +
    ((0 : ℝ) + (-5231040 : ℝ) * x ^ 0 + (-822624 : ℝ) * x ^ 2 + (-3840 : ℝ) * x ^ 4) * Real.sinh x + ((0 : ℝ))

private lemma df0 (x : ℝ) : HasDerivAt f0 (f1 x) x := by
  have hp0 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (2400 : ℝ) * y ^ 1 + (-77 : ℝ) * y ^ 3 + (2 : ℝ) * y ^ 5)) ((0 : ℝ) + (2400 : ℝ) * x ^ 0 + (-231 : ℝ) * x ^ 2 + (10 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (2400 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-77 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (2 : ℝ))).congr_deriv (by ring)
  have hp1 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-5580 : ℝ) * y ^ 0)) ((0 : ℝ)) x := by
    exact ((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (-5580 : ℝ))).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (3200 : ℝ) * y ^ 1 + (616 : ℝ) * y ^ 3 + (-64 : ℝ) * y ^ 5)) ((0 : ℝ) + (3200 : ℝ) * x ^ 0 + (1848 : ℝ) * x ^ 2 + (-320 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (3200 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (616 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-64 : ℝ))).congr_deriv (by ring)
  have hp3 : HasDerivAt (fun y : ℝ => ((0 : ℝ))) ((0 : ℝ)) x := by
    exact (hasDerivAt_const x (0 : ℝ)).congr_deriv (by ring)
  have hp4 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (5600 : ℝ) * y ^ 1 + (539 : ℝ) * y ^ 3 + (-62 : ℝ) * y ^ 5)) ((0 : ℝ) + (5600 : ℝ) * x ^ 0 + (1617 : ℝ) * x ^ 2 + (-310 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (5600 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (539 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-62 : ℝ))).congr_deriv (by ring)
  have hc := hasDerivAt_cosh' x
  have hs := hasDerivAt_sinh' x
  have hc2 := (hasDerivAt_cosh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have hs2 := (hasDerivAt_sinh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  unfold f0
  exact (((((hp0.mul hc2).add (hp1.mul hs2)).add (hp2.mul hc)).add (hp3.mul hs)).add hp4).congr_deriv (by unfold f1; simp only [Function.comp_apply]; ring)

private lemma df1 (x : ℝ) : HasDerivAt f1 (f2 x) x := by
  have hp0 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-8760 : ℝ) * y ^ 0 + (-231 : ℝ) * y ^ 2 + (10 : ℝ) * y ^ 4)) ((0 : ℝ) + (-462 : ℝ) * x ^ 1 + (40 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (-8760 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-231 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (10 : ℝ))).congr_deriv (by ring)
  have hp1 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (4800 : ℝ) * y ^ 1 + (-154 : ℝ) * y ^ 3 + (4 : ℝ) * y ^ 5)) ((0 : ℝ) + (4800 : ℝ) * x ^ 0 + (-462 : ℝ) * x ^ 2 + (20 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (4800 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-154 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (4 : ℝ))).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (3200 : ℝ) * y ^ 0 + (1848 : ℝ) * y ^ 2 + (-320 : ℝ) * y ^ 4)) ((0 : ℝ) + (3696 : ℝ) * x ^ 1 + (-1280 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (3200 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (1848 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-320 : ℝ))).congr_deriv (by ring)
  have hp3 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (3200 : ℝ) * y ^ 1 + (616 : ℝ) * y ^ 3 + (-64 : ℝ) * y ^ 5)) ((0 : ℝ) + (3200 : ℝ) * x ^ 0 + (1848 : ℝ) * x ^ 2 + (-320 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (3200 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (616 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-64 : ℝ))).congr_deriv (by ring)
  have hp4 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (5600 : ℝ) * y ^ 0 + (1617 : ℝ) * y ^ 2 + (-310 : ℝ) * y ^ 4)) ((0 : ℝ) + (3234 : ℝ) * x ^ 1 + (-1240 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (5600 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (1617 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-310 : ℝ))).congr_deriv (by ring)
  have hc := hasDerivAt_cosh' x
  have hs := hasDerivAt_sinh' x
  have hc2 := (hasDerivAt_cosh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have hs2 := (hasDerivAt_sinh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  unfold f1
  exact (((((hp0.mul hc2).add (hp1.mul hs2)).add (hp2.mul hc)).add (hp3.mul hs)).add hp4).congr_deriv (by unfold f2; simp only [Function.comp_apply]; ring)

private lemma df2 (x : ℝ) : HasDerivAt f2 (f3 x) x := by
  have hp0 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (9138 : ℝ) * y ^ 1 + (-268 : ℝ) * y ^ 3 + (8 : ℝ) * y ^ 5)) ((0 : ℝ) + (9138 : ℝ) * x ^ 0 + (-804 : ℝ) * x ^ 2 + (40 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (9138 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-268 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (8 : ℝ))).congr_deriv (by ring)
  have hp1 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-12720 : ℝ) * y ^ 0 + (-924 : ℝ) * y ^ 2 + (40 : ℝ) * y ^ 4)) ((0 : ℝ) + (-1848 : ℝ) * x ^ 1 + (160 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (-12720 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-924 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (40 : ℝ))).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (6896 : ℝ) * y ^ 1 + (-664 : ℝ) * y ^ 3 + (-64 : ℝ) * y ^ 5)) ((0 : ℝ) + (6896 : ℝ) * x ^ 0 + (-1992 : ℝ) * x ^ 2 + (-320 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (6896 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-664 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-64 : ℝ))).congr_deriv (by ring)
  have hp3 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (6400 : ℝ) * y ^ 0 + (3696 : ℝ) * y ^ 2 + (-640 : ℝ) * y ^ 4)) ((0 : ℝ) + (7392 : ℝ) * x ^ 1 + (-2560 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (6400 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (3696 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-640 : ℝ))).congr_deriv (by ring)
  have hp4 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (3234 : ℝ) * y ^ 1 + (-1240 : ℝ) * y ^ 3)) ((0 : ℝ) + (3234 : ℝ) * x ^ 0 + (-3720 : ℝ) * x ^ 2) x := by
    exact (((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (3234 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-1240 : ℝ))).congr_deriv (by ring)
  have hc := hasDerivAt_cosh' x
  have hs := hasDerivAt_sinh' x
  have hc2 := (hasDerivAt_cosh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have hs2 := (hasDerivAt_sinh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  unfold f2
  exact (((((hp0.mul hc2).add (hp1.mul hs2)).add (hp2.mul hc)).add (hp3.mul hs)).add hp4).congr_deriv (by unfold f3; simp only [Function.comp_apply]; ring)

private lemma df3 (x : ℝ) : HasDerivAt f3 (f4 x) x := by
  have hp0 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-16302 : ℝ) * y ^ 0 + (-2652 : ℝ) * y ^ 2 + (120 : ℝ) * y ^ 4)) ((0 : ℝ) + (-5304 : ℝ) * x ^ 1 + (480 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (-16302 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-2652 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (120 : ℝ))).congr_deriv (by ring)
  have hp1 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (16428 : ℝ) * y ^ 1 + (-376 : ℝ) * y ^ 3 + (16 : ℝ) * y ^ 5)) ((0 : ℝ) + (16428 : ℝ) * x ^ 0 + (-1128 : ℝ) * x ^ 2 + (80 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (16428 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-376 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (16 : ℝ))).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (13296 : ℝ) * y ^ 0 + (1704 : ℝ) * y ^ 2 + (-960 : ℝ) * y ^ 4)) ((0 : ℝ) + (3408 : ℝ) * x ^ 1 + (-3840 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (13296 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (1704 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-960 : ℝ))).congr_deriv (by ring)
  have hp3 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (14288 : ℝ) * y ^ 1 + (-3224 : ℝ) * y ^ 3 + (-64 : ℝ) * y ^ 5)) ((0 : ℝ) + (14288 : ℝ) * x ^ 0 + (-9672 : ℝ) * x ^ 2 + (-320 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (14288 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-3224 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-64 : ℝ))).congr_deriv (by ring)
  have hp4 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (3234 : ℝ) * y ^ 0 + (-3720 : ℝ) * y ^ 2)) ((0 : ℝ) + (-7440 : ℝ) * x ^ 1) x := by
    exact (((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (3234 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-3720 : ℝ))).congr_deriv (by ring)
  have hc := hasDerivAt_cosh' x
  have hs := hasDerivAt_sinh' x
  have hc2 := (hasDerivAt_cosh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have hs2 := (hasDerivAt_sinh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  unfold f3
  exact (((((hp0.mul hc2).add (hp1.mul hs2)).add (hp2.mul hc)).add (hp3.mul hs)).add hp4).congr_deriv (by unfold f4; simp only [Function.comp_apply]; ring)

private lemma df4 (x : ℝ) : HasDerivAt f4 (f5 x) x := by
  have hp0 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (27552 : ℝ) * y ^ 1 + (-272 : ℝ) * y ^ 3 + (32 : ℝ) * y ^ 5)) ((0 : ℝ) + (27552 : ℝ) * x ^ 0 + (-816 : ℝ) * x ^ 2 + (160 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (27552 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-272 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (32 : ℝ))).congr_deriv (by ring)
  have hp1 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-16176 : ℝ) * y ^ 0 + (-6432 : ℝ) * y ^ 2 + (320 : ℝ) * y ^ 4)) ((0 : ℝ) + (-12864 : ℝ) * x ^ 1 + (1280 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (-16176 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-6432 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (320 : ℝ))).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (17696 : ℝ) * y ^ 1 + (-7064 : ℝ) * y ^ 3 + (-64 : ℝ) * y ^ 5)) ((0 : ℝ) + (17696 : ℝ) * x ^ 0 + (-21192 : ℝ) * x ^ 2 + (-320 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (17696 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-7064 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-64 : ℝ))).congr_deriv (by ring)
  have hp3 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (27584 : ℝ) * y ^ 0 + (-7968 : ℝ) * y ^ 2 + (-1280 : ℝ) * y ^ 4)) ((0 : ℝ) + (-15936 : ℝ) * x ^ 1 + (-5120 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (27584 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-7968 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-1280 : ℝ))).congr_deriv (by ring)
  have hp4 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-7440 : ℝ) * y ^ 1)) ((0 : ℝ) + (-7440 : ℝ) * x ^ 0) x := by
    exact ((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (-7440 : ℝ))).congr_deriv (by ring)
  have hc := hasDerivAt_cosh' x
  have hs := hasDerivAt_sinh' x
  have hc2 := (hasDerivAt_cosh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have hs2 := (hasDerivAt_sinh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  unfold f4
  exact (((((hp0.mul hc2).add (hp1.mul hs2)).add (hp2.mul hc)).add (hp3.mul hs)).add hp4).congr_deriv (by unfold f5; simp only [Function.comp_apply]; ring)

private lemma df5 (x : ℝ) : HasDerivAt f5 (f6 x) x := by
  have hp0 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-4800 : ℝ) * y ^ 0 + (-13680 : ℝ) * y ^ 2 + (800 : ℝ) * y ^ 4)) ((0 : ℝ) + (-27360 : ℝ) * x ^ 1 + (3200 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (-4800 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-13680 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (800 : ℝ))).congr_deriv (by ring)
  have hp1 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (42240 : ℝ) * y ^ 1 + (736 : ℝ) * y ^ 3 + (64 : ℝ) * y ^ 5)) ((0 : ℝ) + (42240 : ℝ) * x ^ 0 + (2208 : ℝ) * x ^ 2 + (320 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (42240 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (736 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (64 : ℝ))).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (45280 : ℝ) * y ^ 0 + (-29160 : ℝ) * y ^ 2 + (-1600 : ℝ) * y ^ 4)) ((0 : ℝ) + (-58320 : ℝ) * x ^ 1 + (-6400 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (45280 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-29160 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-1600 : ℝ))).congr_deriv (by ring)
  have hp3 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (1760 : ℝ) * y ^ 1 + (-12184 : ℝ) * y ^ 3 + (-64 : ℝ) * y ^ 5)) ((0 : ℝ) + (1760 : ℝ) * x ^ 0 + (-36552 : ℝ) * x ^ 2 + (-320 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (1760 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-12184 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-64 : ℝ))).congr_deriv (by ring)
  have hp4 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-7440 : ℝ) * y ^ 0)) ((0 : ℝ)) x := by
    exact ((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (-7440 : ℝ))).congr_deriv (by ring)
  have hc := hasDerivAt_cosh' x
  have hs := hasDerivAt_sinh' x
  have hc2 := (hasDerivAt_cosh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have hs2 := (hasDerivAt_sinh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  unfold f5
  exact (((((hp0.mul hc2).add (hp1.mul hs2)).add (hp2.mul hc)).add (hp3.mul hs)).add hp4).congr_deriv (by unfold f6; simp only [Function.comp_apply]; ring)

private lemma df6 (x : ℝ) : HasDerivAt f6 (f7 x) x := by
  have hp0 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (57120 : ℝ) * y ^ 1 + (4672 : ℝ) * y ^ 3 + (128 : ℝ) * y ^ 5)) ((0 : ℝ) + (57120 : ℝ) * x ^ 0 + (14016 : ℝ) * x ^ 2 + (640 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (57120 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (4672 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (128 : ℝ))).congr_deriv (by ring)
  have hp1 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (32640 : ℝ) * y ^ 0 + (-25152 : ℝ) * y ^ 2 + (1920 : ℝ) * y ^ 4)) ((0 : ℝ) + (-50304 : ℝ) * x ^ 1 + (7680 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (32640 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-25152 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (1920 : ℝ))).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-56560 : ℝ) * y ^ 1 + (-18584 : ℝ) * y ^ 3 + (-64 : ℝ) * y ^ 5)) ((0 : ℝ) + (-56560 : ℝ) * x ^ 0 + (-55752 : ℝ) * x ^ 2 + (-320 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (-56560 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-18584 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-64 : ℝ))).congr_deriv (by ring)
  have hp3 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (47040 : ℝ) * y ^ 0 + (-65712 : ℝ) * y ^ 2 + (-1920 : ℝ) * y ^ 4)) ((0 : ℝ) + (-131424 : ℝ) * x ^ 1 + (-7680 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (47040 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-65712 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-1920 : ℝ))).congr_deriv (by ring)
  have hp4 : HasDerivAt (fun y : ℝ => ((0 : ℝ))) ((0 : ℝ)) x := by
    exact (hasDerivAt_const x (0 : ℝ)).congr_deriv (by ring)
  have hc := hasDerivAt_cosh' x
  have hs := hasDerivAt_sinh' x
  have hc2 := (hasDerivAt_cosh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have hs2 := (hasDerivAt_sinh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  unfold f6
  exact (((((hp0.mul hc2).add (hp1.mul hs2)).add (hp2.mul hc)).add (hp3.mul hs)).add hp4).congr_deriv (by unfold f7; simp only [Function.comp_apply]; ring)

private lemma df7 (x : ℝ) : HasDerivAt f7 (f8 x) x := by
  have hp0 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (122400 : ℝ) * y ^ 0 + (-36288 : ℝ) * y ^ 2 + (4480 : ℝ) * y ^ 4)) ((0 : ℝ) + (-72576 : ℝ) * x ^ 1 + (17920 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (122400 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-36288 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (4480 : ℝ))).congr_deriv (by ring)
  have hp1 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (63936 : ℝ) * y ^ 1 + (17024 : ℝ) * y ^ 3 + (256 : ℝ) * y ^ 5)) ((0 : ℝ) + (63936 : ℝ) * x ^ 0 + (51072 : ℝ) * x ^ 2 + (1280 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (63936 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (17024 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (256 : ℝ))).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-9520 : ℝ) * y ^ 0 + (-121464 : ℝ) * y ^ 2 + (-2240 : ℝ) * y ^ 4)) ((0 : ℝ) + (-242928 : ℝ) * x ^ 1 + (-8960 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (-9520 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-121464 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-2240 : ℝ))).congr_deriv (by ring)
  have hp3 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-187984 : ℝ) * y ^ 1 + (-26264 : ℝ) * y ^ 3 + (-64 : ℝ) * y ^ 5)) ((0 : ℝ) + (-187984 : ℝ) * x ^ 0 + (-78792 : ℝ) * x ^ 2 + (-320 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (-187984 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-26264 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-64 : ℝ))).congr_deriv (by ring)
  have hp4 : HasDerivAt (fun y : ℝ => ((0 : ℝ))) ((0 : ℝ)) x := by
    exact (hasDerivAt_const x (0 : ℝ)).congr_deriv (by ring)
  have hc := hasDerivAt_cosh' x
  have hs := hasDerivAt_sinh' x
  have hc2 := (hasDerivAt_cosh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have hs2 := (hasDerivAt_sinh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  unfold f7
  exact (((((hp0.mul hc2).add (hp1.mul hs2)).add (hp2.mul hc)).add (hp3.mul hs)).add hp4).congr_deriv (by unfold f8; simp only [Function.comp_apply]; ring)

private lemma df8 (x : ℝ) : HasDerivAt f8 (f9 x) x := by
  have hp0 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (55296 : ℝ) * y ^ 1 + (51968 : ℝ) * y ^ 3 + (512 : ℝ) * y ^ 5)) ((0 : ℝ) + (55296 : ℝ) * x ^ 0 + (155904 : ℝ) * x ^ 2 + (2560 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (55296 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (51968 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (512 : ℝ))).congr_deriv (by ring)
  have hp1 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (308736 : ℝ) * y ^ 0 + (-21504 : ℝ) * y ^ 2 + (10240 : ℝ) * y ^ 4)) ((0 : ℝ) + (-43008 : ℝ) * x ^ 1 + (40960 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (308736 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-21504 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (10240 : ℝ))).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-430912 : ℝ) * y ^ 1 + (-35224 : ℝ) * y ^ 3 + (-64 : ℝ) * y ^ 5)) ((0 : ℝ) + (-430912 : ℝ) * x ^ 0 + (-105672 : ℝ) * x ^ 2 + (-320 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (-430912 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-35224 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-64 : ℝ))).congr_deriv (by ring)
  have hp3 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-197504 : ℝ) * y ^ 0 + (-200256 : ℝ) * y ^ 2 + (-2560 : ℝ) * y ^ 4)) ((0 : ℝ) + (-400512 : ℝ) * x ^ 1 + (-10240 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (-197504 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-200256 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-2560 : ℝ))).congr_deriv (by ring)
  have hp4 : HasDerivAt (fun y : ℝ => ((0 : ℝ))) ((0 : ℝ)) x := by
    exact (hasDerivAt_const x (0 : ℝ)).congr_deriv (by ring)
  have hc := hasDerivAt_cosh' x
  have hs := hasDerivAt_sinh' x
  have hc2 := (hasDerivAt_cosh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have hs2 := (hasDerivAt_sinh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  unfold f8
  exact (((((hp0.mul hc2).add (hp1.mul hs2)).add (hp2.mul hc)).add (hp3.mul hs)).add hp4).congr_deriv (by unfold f9; simp only [Function.comp_apply]; ring)

private lemma df9 (x : ℝ) : HasDerivAt f9 (f10 x) x := by
  have hp0 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (672768 : ℝ) * y ^ 0 + (112896 : ℝ) * y ^ 2 + (23040 : ℝ) * y ^ 4)) ((0 : ℝ) + (225792 : ℝ) * x ^ 1 + (92160 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (672768 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (112896 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (23040 : ℝ))).congr_deriv (by ring)
  have hp1 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (67584 : ℝ) * y ^ 1 + (144896 : ℝ) * y ^ 3 + (1024 : ℝ) * y ^ 5)) ((0 : ℝ) + (67584 : ℝ) * x ^ 0 + (434688 : ℝ) * x ^ 2 + (5120 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (67584 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (144896 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (1024 : ℝ))).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-628416 : ℝ) * y ^ 0 + (-305928 : ℝ) * y ^ 2 + (-2880 : ℝ) * y ^ 4)) ((0 : ℝ) + (-611856 : ℝ) * x ^ 1 + (-11520 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (-628416 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-305928 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-2880 : ℝ))).congr_deriv (by ring)
  have hp3 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-831424 : ℝ) * y ^ 1 + (-45464 : ℝ) * y ^ 3 + (-64 : ℝ) * y ^ 5)) ((0 : ℝ) + (-831424 : ℝ) * x ^ 0 + (-136392 : ℝ) * x ^ 2 + (-320 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (-831424 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-45464 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-64 : ℝ))).congr_deriv (by ring)
  have hp4 : HasDerivAt (fun y : ℝ => ((0 : ℝ))) ((0 : ℝ)) x := by
    exact (hasDerivAt_const x (0 : ℝ)).congr_deriv (by ring)
  have hc := hasDerivAt_cosh' x
  have hs := hasDerivAt_sinh' x
  have hc2 := (hasDerivAt_cosh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have hs2 := (hasDerivAt_sinh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  unfold f9
  exact (((((hp0.mul hc2).add (hp1.mul hs2)).add (hp2.mul hc)).add (hp3.mul hs)).add hp4).congr_deriv (by unfold f10; simp only [Function.comp_apply]; ring)

private lemma df10 (x : ℝ) : HasDerivAt f10 (f11 x) x := by
  have hp0 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (360960 : ℝ) * y ^ 1 + (381952 : ℝ) * y ^ 3 + (2048 : ℝ) * y ^ 5)) ((0 : ℝ) + (360960 : ℝ) * x ^ 0 + (1145856 : ℝ) * x ^ 2 + (10240 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (360960 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (381952 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (2048 : ℝ))).congr_deriv (by ring)
  have hp1 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (1413120 : ℝ) * y ^ 0 + (660480 : ℝ) * y ^ 2 + (51200 : ℝ) * y ^ 4)) ((0 : ℝ) + (1320960 : ℝ) * x ^ 1 + (204800 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (1413120 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (660480 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (51200 : ℝ))).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-1443280 : ℝ) * y ^ 1 + (-56984 : ℝ) * y ^ 3 + (-64 : ℝ) * y ^ 5)) ((0 : ℝ) + (-1443280 : ℝ) * x ^ 0 + (-170952 : ℝ) * x ^ 2 + (-320 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (-1443280 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-56984 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-64 : ℝ))).congr_deriv (by ring)
  have hp3 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-1459840 : ℝ) * y ^ 0 + (-442320 : ℝ) * y ^ 2 + (-3200 : ℝ) * y ^ 4)) ((0 : ℝ) + (-884640 : ℝ) * x ^ 1 + (-12800 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (-1459840 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-442320 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-3200 : ℝ))).congr_deriv (by ring)
  have hp4 : HasDerivAt (fun y : ℝ => ((0 : ℝ))) ((0 : ℝ)) x := by
    exact (hasDerivAt_const x (0 : ℝ)).congr_deriv (by ring)
  have hc := hasDerivAt_cosh' x
  have hs := hasDerivAt_sinh' x
  have hc2 := (hasDerivAt_cosh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have hs2 := (hasDerivAt_sinh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  unfold f10
  exact (((((hp0.mul hc2).add (hp1.mul hs2)).add (hp2.mul hc)).add (hp3.mul hs)).add hp4).congr_deriv (by unfold f11; simp only [Function.comp_apply]; ring)

private lemma df11 (x : ℝ) : HasDerivAt f11 (f12 x) x := by
  have hp0 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (3187200 : ℝ) * y ^ 0 + (2466816 : ℝ) * y ^ 2 + (112640 : ℝ) * y ^ 4)) ((0 : ℝ) + (4933632 : ℝ) * x ^ 1 + (450560 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (3187200 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (2466816 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (112640 : ℝ))).congr_deriv (by ring)
  have hp1 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (2042880 : ℝ) * y ^ 1 + (968704 : ℝ) * y ^ 3 + (4096 : ℝ) * y ^ 5)) ((0 : ℝ) + (2042880 : ℝ) * x ^ 0 + (2906112 : ℝ) * x ^ 2 + (20480 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (2042880 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (968704 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (4096 : ℝ))).congr_deriv (by ring)
  have hp2 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-2903120 : ℝ) * y ^ 0 + (-613272 : ℝ) * y ^ 2 + (-3520 : ℝ) * y ^ 4)) ((0 : ℝ) + (-1226544 : ℝ) * x ^ 1 + (-14080 : ℝ) * x ^ 3) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 0 x).const_mul (-2903120 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-613272 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-3520 : ℝ))).congr_deriv (by ring)
  have hp3 : HasDerivAt (fun y : ℝ => ((0 : ℝ) + (-2327920 : ℝ) * y ^ 1 + (-69784 : ℝ) * y ^ 3 + (-64 : ℝ) * y ^ 5)) ((0 : ℝ) + (-2327920 : ℝ) * x ^ 0 + (-209352 : ℝ) * x ^ 2 + (-320 : ℝ) * x ^ 4) x := by
    exact ((((hasDerivAt_const x (0 : ℝ)).add ((hasDerivAt_pow 1 x).const_mul (-2327920 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-69784 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-64 : ℝ))).congr_deriv (by ring)
  have hp4 : HasDerivAt (fun y : ℝ => ((0 : ℝ))) ((0 : ℝ)) x := by
    exact (hasDerivAt_const x (0 : ℝ)).congr_deriv (by ring)
  have hc := hasDerivAt_cosh' x
  have hs := hasDerivAt_sinh' x
  have hc2 := (hasDerivAt_cosh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  have hs2 := (hasDerivAt_sinh' (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
  unfold f11
  exact (((((hp0.mul hc2).add (hp1.mul hs2)).add (hp2.mul hc)).add (hp3.mul hs)).add hp4).congr_deriv (by unfold f12; simp only [Function.comp_apply]; ring)

private lemma f12_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f12 x := by
  have hcmono : MonotoneOn Real.cosh (Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hasDerivAt_cosh' y).continuousAt.continuousWithinAt)
      (fun y _ => (hasDerivAt_cosh' y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hasDerivAt_cosh' y).deriv]; exact sinh_nonneg_of_nonneg (interior_subset hy))
  have hsmono : MonotoneOn Real.sinh (Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hasDerivAt_sinh' y).continuousAt.continuousWithinAt)
      (fun y _ => (hasDerivAt_sinh' y).differentiableAt.differentiableWithinAt)
      (fun y _ => by rw [(hasDerivAt_sinh' y).deriv]; exact (Real.cosh_pos y).le)
  have hc : Real.cosh x ≤ Real.cosh (2*x) := hcmono hx (by linarith : 0 ≤ 2*x) (by linarith)
  have hs : Real.sinh x ≤ Real.sinh (2*x) := hsmono hx (by linarith : 0 ≤ 2*x) (by linarith)
  have ha : 0 ≤ ((0 : ℝ) + (9019392 : ℝ) * x ^ 1 + (2387968 : ℝ) * x ^ 3 + (8192 : ℝ) * x ^ 5) := by positivity
  have hb : 0 ≤ ((0 : ℝ) + (8417280 : ℝ) * x ^ 0 + (7839744 : ℝ) * x ^ 2 + (245760 : ℝ) * x ^ 4) := by positivity
  have hac : 0 ≤ ((0 : ℝ) + (5464928 : ℝ) * x ^ 1 + (2304104 : ℝ) * x ^ 3 + (8128 : ℝ) * x ^ 5) := by positivity
  have hbd : 0 ≤ ((0 : ℝ) + (3186240 : ℝ) * x ^ 0 + (7017120 : ℝ) * x ^ 2 + (241920 : ℝ) * x ^ 4) := by positivity
  have he : f12 x =
      ((0 : ℝ) + (9019392 : ℝ) * x ^ 1 + (2387968 : ℝ) * x ^ 3 + (8192 : ℝ) * x ^ 5) * (Real.cosh (2*x) - Real.cosh x) +
      ((0 : ℝ) + (5464928 : ℝ) * x ^ 1 + (2304104 : ℝ) * x ^ 3 + (8128 : ℝ) * x ^ 5) * Real.cosh x +
      ((0 : ℝ) + (8417280 : ℝ) * x ^ 0 + (7839744 : ℝ) * x ^ 2 + (245760 : ℝ) * x ^ 4) * (Real.sinh (2*x) - Real.sinh x) +
      ((0 : ℝ) + (3186240 : ℝ) * x ^ 0 + (7017120 : ℝ) * x ^ 2 + (241920 : ℝ) * x ^ 4) * Real.sinh x := by unfold f12; ring
  rw [he]
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg ha (sub_nonneg.mpr hc)) (mul_nonneg hac (Real.cosh_pos x).le))
    (mul_nonneg hb (sub_nonneg.mpr hs))) (mul_nonneg hbd (sinh_nonneg_of_nonneg hx))

private lemma step_nonneg (f g : ℝ → ℝ) (h0 : 0 ≤ f 0)
    (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, 0 ≤ x → 0 ≤ g x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv]; exact hg y (interior_subset hy))
  exact h0.trans (hm (Set.mem_Ici.mpr (le_refl 0)) hx hx)

private lemma f11_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f11 x :=
  step_nonneg f11 f12 (by norm_num [f11]) df11 f12_nonneg x hx

private lemma f10_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f10 x :=
  step_nonneg f10 f11 (by norm_num [f10]) df10 f11_nonneg x hx

private lemma f9_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f9 x :=
  step_nonneg f9 f10 (by norm_num [f9]) df9 f10_nonneg x hx

private lemma f8_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f8 x :=
  step_nonneg f8 f9 (by norm_num [f8]) df8 f9_nonneg x hx

private lemma f7_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f7 x :=
  step_nonneg f7 f8 (by norm_num [f7]) df7 f8_nonneg x hx

private lemma f6_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f6 x :=
  step_nonneg f6 f7 (by norm_num [f6]) df6 f7_nonneg x hx

private lemma f5_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f5 x :=
  step_nonneg f5 f6 (by norm_num [f5]) df5 f6_nonneg x hx

private lemma f4_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f4 x :=
  step_nonneg f4 f5 (by norm_num [f4]) df4 f5_nonneg x hx

private lemma f3_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f3 x :=
  step_nonneg f3 f4 (by norm_num [f3]) df3 f4_nonneg x hx

private lemma f2_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f2 x :=
  step_nonneg f2 f3 (by norm_num [f2]) df2 f3_nonneg x hx

private lemma f1_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f1 x :=
  step_nonneg f1 f2 (by norm_num [f1]) df1 f2_nonneg x hx

private lemma f0_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f0 x :=
  step_nonneg f0 f1 (by norm_num [f0]) df0 f1_nonneg x hx

/-- A global dyadic potential; no pivot, mesh, or truncated variance sum. -/
def P (t : ℝ) : ℝ := (4/5)*t+(77/2000)*t^3-(1/1000)*t^5

def potential (t : ℝ) : ℝ := (279/100)*p t+P t*v t

theorem potential_drop (t : ℝ) (ht : 0 ≤ t) :
    potential t - potential (2*t) ≤ 2*t*v t := by
  let E := Real.exp t
  have hE : 0 < E := Real.exp_pos t
  have hE2 : Real.exp (2*t) = E^2 := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hEn : Real.exp (-t) = E⁻¹ := Real.exp_neg t
  have hEn2 : Real.exp (-(2*t)) = (E^2)⁻¹ := by rw [Real.exp_neg, hE2]
  have hf := f0_nonneg t ht
  have he : f0 t = 2000*((2*t-P t)*(Real.cosh (2*t)+1)+
      P (2*t)*(Real.cosh t+1)-(279/100)*Real.sinh (2*t)) := by
    unfold f0 P; ring
  rw [he] at hf
  have h : 0 ≤ (2*t-P t)*(Real.cosh (2*t)+1)+
      P (2*t)*(Real.cosh t+1)-(279/100)*Real.sinh (2*t) := by linarith only [hf]
  rw [Real.sinh_eq, Real.cosh_eq, Real.cosh_eq, hE2, hEn2, hEn] at h
  have h1 : 0 < 1+E := by positivity
  have h2 : 0 < 1+E^2 := by positivity
  have hden : 0 < (1+E)^2*(1+E^2)^2 := by positivity
  have heq : (2*t*v t-(potential t-potential (2*t)))*((1+E)^2*(1+E^2)^2) =
      2*E^3*((2*t-P t)*((E^2+(E^2)⁻¹)/2+1)+
        P (2*t)*((E+E⁻¹)/2+1)-(279/100)*((E^2-(E^2)⁻¹)/2)) := by
    simp only [potential, v_formula, p, hE2]
    field_simp [hE.ne', h1.ne', h2.ne']
    ring
  have hp : 0 ≤ (2*t*v t-(potential t-potential (2*t)))*((1+E)^2*(1+E^2)^2) := by
    rw [heq]
    exact mul_nonneg (by positivity) h
  have := nonneg_of_mul_nonneg_left hp hden
  linarith only [this]

private lemma potential_small_lower (t : ℝ) (ht : 0 ≤ t) (ht8 : t ≤ 1/8) :
    (837/640 : ℝ) ≤ potential t := by
  have hExp8 : Real.exp (1/8 : ℝ) ≤ 17/15 := by
    have h := (Real.exp_lt_two_add_div_two_sub (x := (1/8 : ℝ))
      (by norm_num) (by norm_num)).le
    linarith only [h]
  have hExp := (Real.exp_le_exp.mpr ht8).trans hExp8
  have hp : (15/32 : ℝ) ≤ p t := by
    unfold p
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
    linarith only [hExp]
  have ht1 : t ≤ 1 := by linarith
  have hsq : t^2 ≤ 1 := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht1),ht1]
  have hmul := mul_le_mul_of_nonneg_right hsq (pow_nonneg ht 3)
  have hPow : t^5 ≤ t^3 := by nlinarith only [hmul]
  have hP : 0 ≤ P t := by
    unfold P
    nlinarith only [ht, pow_nonneg ht 3, hPow]
  unfold potential
  nlinarith only [hp, mul_nonneg hP (v_nonneg t ht)]

private lemma potential_large_upper (t : ℝ) (ht : 128 ≤ t) :
    potential t ≤ 1/4096 := by
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hp : p t ≤ Real.exp (-t) := by
    unfold p
    rw [Real.exp_neg, ← one_div]
    exact (div_le_div_iff₀ (by positivity) (Real.exp_pos t)).2 (by linarith)
  have hv := v_le_decay t
  have hP : P t ≤ t+t^3 := by
    unfold P
    nlinarith only [ht0, pow_nonneg ht0 3, pow_nonneg ht0 5]
  have hPpay := mul_le_mul_of_nonneg_right hP (v_nonneg t ht0)
  have hvpay := mul_le_mul_of_nonneg_left hv (show 0 ≤ t+t^3 by positivity)
  have hpot : potential t ≤ ((279/100:ℝ)+t+t^3)*Real.exp (-t) := by
    unfold potential
    nlinarith only [hp,hPpay,hvpay]
  have h3 : (1:ℝ) ≤ t^3 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ht1 3
    simpa only [one_pow] using hh
  have ht3 : t ≤ t^3 := by
    have hh := pow_le_pow_right₀ ht1 (show (1:ℕ) ≤ 3 by norm_num)
    simpa only [pow_one] using hh
  have hcoef : (279/100:ℝ)+t+t^3 ≤ 5*t^3 := by linarith only [h3,ht3]
  have hpot' := hpot.trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)
  have hExp := Real.add_one_le_exp (t/10)
  have hExp' : t/10 ≤ Real.exp (t/10) := by linarith only [hExp]
  have h10 := pow_le_pow_left₀ (show 0 ≤ t/10 by positivity) hExp' 10
  have hExp10 : Real.exp t = (Real.exp (t/10))^10 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [← hExp10] at h10
  have h7 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 128) ht 7
  have hnum : (4096*5*10^10:ℝ) ≤ 128^7 := by norm_num
  have hmul := mul_le_mul_of_nonneg_right (hnum.trans h7) (pow_nonneg ht0 3)
  have hbound : 4096*5*t^3 ≤ (t/10)^10 := by
    have hid : (t/10)^10 = t^7*t^3/(10:ℝ)^10 := by ring
    rw [hid, le_div_iff₀ (by positivity)]
    nlinarith only [hmul]
  have htail : 5*t^3*Real.exp (-t) ≤ 1/4096 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]
    linarith only [hbound.trans h10]
  exact hpot'.trans htail

private lemma capacity_lower_outer (m i : ℕ) :
    (m : ℝ) - D i ≤ ((m / stride i : ℕ) : ℝ) * D i := by
  have hw : 0 < stride i := by unfold stride; positivity
  have he : (m / stride i) * stride i + m % stride i = m := by
    simpa [Nat.mul_comm] using Nat.div_add_mod m (stride i)
  have hmod := Nat.mod_lt m hw
  have he' : ((m / stride i : ℕ) : ℝ) * D i + ((m % stride i : ℕ) : ℝ) = (m : ℝ) := by
    unfold D; exact_mod_cast he
  have hmod' : ((m % stride i : ℕ) : ℝ) < D i := by
    unfold D; exact_mod_cast hmod
  linarith only [he', hmod']

theorem floor_potential_reference (m d : ℕ) (l : ℝ) (hl : 0 ≤ l) :
    (m : ℝ) * l * (potential l - potential (l * D d)) -
      2 * ∑ i ∈ range d, scaled 2 l i ≤ l ^ 2 * Vsum m l d := by
  have hterm : ∀ i ∈ range d,
      (m : ℝ) * l * (potential (l * D i) - potential (l * D (i + 1))) -
        2 * scaled 2 l i ≤ l ^ 2 * term m l i := by
    intro i _
    let t := l * D i
    have ht : 0 ≤ t := mul_nonneg hl (D_pos i).le
    have hD : l * D (i + 1) = 2 * t := by
      dsimp [t]; rw [D_eq_two_pow, D_eq_two_pow, pow_succ]; ring
    rw [hD]
    have hdrop := mul_le_mul_of_nonneg_left (potential_drop t ht)
      (show 0 ≤ (m : ℝ) * l by positivity)
    have hcap := mul_le_mul_of_nonneg_right (capacity_lower_outer m i)
      (show 0 ≤ 2 * l * t * v t by exact mul_nonneg (by positivity) (v_nonneg t ht))
    have he := mul_le_mul_of_nonneg_left (v_le_decay t)
      (show 0 ≤ 2 * t ^ 2 by positivity)
    have hscale : scaled 2 l i = t ^ 2 * Real.exp (-t) := by
      unfold scaled; dsimp [t]; rw [D_eq_two_pow]
    have hterm_eq : l ^ 2 * term m l i =
        (((m / stride i : ℕ) : ℝ) * D i) * (2 * l * t * v t) := by
      unfold term; dsimp [t]; ring
    have h1 : ((m : ℝ) - D i) * (2 * l * t * v t) =
        (m : ℝ) * l * (2 * t * v t) - 2 * t ^ 2 * v t := by
      dsimp [t]; ring
    rw [hterm_eq, hscale]
    linarith only [hdrop, hcap, he, h1]
  have hsum := Finset.sum_le_sum hterm
  have htele : ∀ n, ∑ i ∈ range n, (potential (l * D i) - potential (l * D (i + 1))) =
      potential l - potential (l * D n) := by
    intro n
    induction n with
    | zero => simp [D_eq_two_pow]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htele d,
    ← Finset.mul_sum] at hsum
  exact hsum

/-- Uniform literal reference variance lower bound, with no numerical boxes. -/
theorem variance_lower (m : ℕ) (l : ℝ) (hl : 0 < l) (hl8 : l ≤ 1/8)
    (hn : 128 ≤ (m:ℝ)*l) : (23/18:ℝ)*(m:ℝ)/l ≤ V m l := by
  let d := Nat.log 2 m+1
  have hmlt : m < 2^d := Nat.lt_pow_succ_log_self (by norm_num) m
  have hmd : (m:ℝ) ≤ D d := by rw [D_eq_two_pow]; exact_mod_cast hmlt.le
  have hld : 128 ≤ l*D d := by
    have hh := mul_le_mul_of_nonneg_left hmd hl.le
    linarith only [hn,hh]
  have hs := floor_potential_reference m d l hl.le
  have hsum := sum_scaled_two l hl.le d
  have hgap : (837/640-1/4096:ℝ) ≤ potential l-potential (l*D d) := by
    linarith only [potential_small_lower l hl.le hl8, potential_large_upper _ hld]
  have hpay := mul_le_mul_of_nonneg_left hgap (show 0 ≤ (m:ℝ)*l by positivity)
  have hb : (m:ℝ)*l*(837/640-1/4096:ℝ)-100/27 ≤ l^2*V m l := by
    change _ ≤ l^2*Vsum m l d
    linarith only [hs,hsum,hpay]
  have hn' := mul_le_mul_of_nonneg_left hn
    (show 0 ≤ (837/640-1/4096-23/18:ℝ) by norm_num)
  have hnum : (100/27:ℝ) ≤ 128*(837/640-1/4096-23/18:ℝ) := by norm_num
  have hf : (23/18:ℝ)*((m:ℝ)*l) ≤ l^2*V m l := by
    nlinarith only [hb,hn',hnum]
  rw [div_le_iff₀ hl]
  apply le_of_mul_le_mul_left _ hl
  nlinarith only [hf]

private lemma v_ratio_mono {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u)
    (h : 4 * v (2 * t) ≤ 2 * v t) : 4 * v (2 * u) ≤ 2 * v u := by
  have ratio_eq : ∀ x : ℝ, v x / v (2 * x) =
      (2 * Real.cosh (x / 2) - (Real.cosh (x / 2))⁻¹) ^ 2 := by
    intro x
    have hE : 0 < Real.exp (x / 2) := Real.exp_pos _
    have hEx : Real.exp x = (Real.exp (x / 2)) ^ 2 := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    have hE2x : Real.exp (2 * x) = (Real.exp (x / 2)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hc : Real.cosh (x / 2) = (Real.exp (x / 2) + (Real.exp (x / 2))⁻¹) / 2 := by
      rw [Real.cosh_eq, Real.exp_neg]
    have hv1 : v x = Real.exp x / (1 + Real.exp x) ^ 2 := by
      unfold v p; have : 1 + Real.exp x ≠ 0 := by positivity
      field_simp [this]; ring
    have hv2 : v (2 * x) = Real.exp (2 * x) / (1 + Real.exp (2 * x)) ^ 2 := by
      unfold v p; have : 1 + Real.exp (2 * x) ≠ 0 := by positivity
      field_simp [this]; ring
    rw [hv1, hv2, hEx, hE2x, hc]
    have h1 : 1 + (Real.exp (x / 2)) ^ 2 ≠ 0 := by positivity
    have h2 : 1 + (Real.exp (x / 2)) ^ 4 ≠ 0 := by positivity
    have h3 : Real.exp (x / 2) + (Real.exp (x / 2))⁻¹ ≠ 0 := by positivity
    field_simp [hE.ne', h1, h2, h3]
    ring
  have hv_pos : ∀ x : ℝ, 0 < v x := fun x => by
    unfold v p
    have h1 : 0 < 1 + Real.exp x := by positivity
    have h2 : 0 < Real.exp x := Real.exp_pos x
    have h3 : 1 - 1 / (1 + Real.exp x) = Real.exp x / (1 + Real.exp x) := by
      field_simp [h1.ne']; ring
    rw [h3]; positivity
  have hrt : 2 ≤ v t / v (2 * t) := by
    rw [le_div_iff₀ (hv_pos (2 * t))]
    linarith only [h]
  have hc_le : Real.cosh (t / 2) ≤ Real.cosh (u / 2) := by
    have hm : MonotoneOn Real.cosh (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hasDerivAt_cosh' x).continuousAt.continuousWithinAt)
        (fun x _ => (hasDerivAt_cosh' x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hasDerivAt_cosh' x).deriv]
          exact sinh_nonneg_of_nonneg (interior_subset hx))
    have ht2 : (0 : ℝ) ≤ t / 2 := by linarith only [ht]
    have hu2 : (0 : ℝ) ≤ u / 2 := by linarith only [ht, htu]
    exact hm ht2 hu2 (by linarith only [htu])
  have hc_pos_t : 0 < Real.cosh (t / 2) := Real.cosh_pos _
  have h1_le_ct : 1 ≤ Real.cosh (t / 2) := one_le_cosh' _
  have hA : 0 ≤ 2 * Real.cosh (t / 2) - (Real.cosh (t / 2))⁻¹ := by
    have : (Real.cosh (t / 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le_ct
    linarith only [h1_le_ct, this]
  have hB : 2 * Real.cosh (t / 2) - (Real.cosh (t / 2))⁻¹ ≤
      2 * Real.cosh (u / 2) - (Real.cosh (u / 2))⁻¹ := by
    have hinv : (Real.cosh (u / 2))⁻¹ ≤ (Real.cosh (t / 2))⁻¹ :=
      inv_anti₀ hc_pos_t hc_le
    linarith only [hc_le, hinv]
  have hsq : v t / v (2 * t) ≤ v u / v (2 * u) := by
    rw [ratio_eq t, ratio_eq u]
    exact pow_le_pow_left₀ hA hB 2
  have hru : 2 ≤ v u / v (2 * u) := hrt.trans hsq
  rw [le_div_iff₀ (hv_pos (2 * u))] at hru
  linarith only [hru]

/-- Total drop of a nonnegative "once-decreasing, always-decreasing" sequence
is bounded by its uniform upper bound B. -/
private lemma unimodal_drop_sum (g : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hnn : ∀ i, 0 ≤ g i) (hle : ∀ i, g i ≤ B)
    (honce : ∀ i j, i ≤ j → g (i + 1) ≤ g i → g (j + 1) ≤ g j) (d : ℕ) :
    ∑ i ∈ range d, max 0 (g i - g (i + 1)) ≤ B := by
  classical
  by_cases hex : ∃ i < d, g (i + 1) < g i
  · let i0 := Nat.find hex
    have hi0_spec : i0 < d ∧ g (i0 + 1) < g i0 := Nat.find_spec hex
    have hi0_min : ∀ j < i0, g j ≤ g (j + 1) := by
      intro j hj
      by_contra hlt
      push Not at hlt
      exact Nat.find_min hex hj ⟨lt_trans hj hi0_spec.1, hlt⟩
    have hsplit : ∑ i ∈ range d, max 0 (g i - g (i + 1)) =
        ∑ i ∈ Ico i0 d, (g i - g (i + 1)) := by
      rw [← Finset.sum_range_add_sum_Ico _ hi0_spec.1.le]
      have hleft : ∑ i ∈ range i0, max 0 (g i - g (i + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact max_eq_left (sub_nonpos.mpr (hi0_min i (mem_range.mp hi)))
      have hright : ∑ i ∈ Ico i0 d, max 0 (g i - g (i + 1)) =
          ∑ i ∈ Ico i0 d, (g i - g (i + 1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hdec := honce i0 i (mem_Ico.mp hi).1 hi0_spec.2.le
        exact max_eq_right (sub_nonneg.mpr hdec)
      rw [hleft, zero_add, hright]
    have htele : ∑ i ∈ Ico i0 d, (g i - g (i + 1)) = g i0 - g d := by
      have hsub : ∀ n, i0 ≤ n → ∑ i ∈ Ico i0 n, (g i - g (i + 1)) = g i0 - g n := by
        intro n hn
        induction n with
        | zero =>
          have h0 : i0 = 0 := Nat.eq_zero_of_le_zero hn
          rw [h0]; simp
        | succ n ih =>
          by_cases hle' : i0 ≤ n
          · rw [Finset.sum_Ico_succ_top hle', ih hle']; ring
          · have h1 : i0 = n + 1 := by omega
            rw [h1]; simp
      exact hsub d hi0_spec.1.le
    rw [hsplit, htele]
    linarith only [hle i0, hnn d]
  · push Not at hex
    have h0 : ∑ i ∈ range d, max 0 (g i - g (i + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact max_eq_left (sub_nonpos.mpr (hex i (mem_range.mp hi)))
    linarith only [h0, hB]

/-- The absolute loss bound already proved inside #410, made explicit. -/
theorem reserve_loss_le (m : ℕ) (lam : ℝ) (hl : 0 < lam) :
    refVariance (Nat.log 2 m+1) m (Real.exp (-lam)) -
      varianceReserve (Nat.log 2 m+1) m (Real.exp (-lam)) ≤ (23/50:ℝ)*((m:ℝ)/lam) := by
  let d := Nat.log 2 m + 1
  let z := Real.exp (-lam)
  let g : ℕ → ℝ := fun i => 2 * (lam * D i) * v (lam * D i)
  have hdiff : refVariance d m z - varianceReserve d m z ≤
      ((m : ℝ) / lam) * ∑ i ∈ range d, max 0 (g i - g (i + 1)) := by
    rw [Finset.mul_sum]
    unfold refVariance varianceReserve
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hsq : (levelTilt i z) ^ 2 = Real.exp (-(lam * D (i + 1))) := by
      dsimp [z]
      rw [levelTilt_exp_neg, pow_two, ← Real.exp_add]
      congr 1; rw [D_eq_two_pow, D_eq_two_pow, pow_succ]; ring
    rw [levelRow_div, hsq, levelTilt_exp_neg, variance_probability_exp_neg,
      variance_probability_exp_neg]
    have hcap : ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 ≤ ((m : ℝ) / lam) * (lam * D i) := by
      have hdiv : ((m / 2 ^ i : ℕ) : ℝ) * (2 : ℝ) ^ i ≤ (m : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self m (2 ^ i)
      rw [D_eq_two_pow]
      have h1 : ((m : ℝ) / lam) * (lam * (2 : ℝ) ^ i) = (m : ℝ) * (2 : ℝ) ^ i := by
        field_simp [hl.ne']
      rw [h1]
      nlinarith only [hdiv, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) i]
    have hmax_eq : 2 * v (lam * D i) -
        min (2 * v (lam * D i)) (4 * v (lam * D (i + 1))) =
        max 0 (2 * v (lam * D i) - 4 * v (lam * D (i + 1))) := by
      by_cases h : 2 * v (lam * D i) ≤ 4 * v (lam * D (i + 1))
      · rw [min_eq_left h, sub_self, max_eq_left (sub_nonpos.mpr h)]
      · push Not at h
        rw [min_eq_right h.le, max_eq_right (sub_nonneg.mpr h.le)]
    have hsub_eq : 2 * ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 * v (lam * D i) -
        ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
          min (2 * v (lam * D i)) (4 * v (lam * D (i + 1))) =
        ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
          max 0 (2 * v (lam * D i) - 4 * v (lam * D (i + 1))) := by
      rw [← hmax_eq]; ring
    rw [hsub_eq]
    have hg_eq : (lam * D i) * max 0 (2 * v (lam * D i) - 4 * v (lam * D (i + 1))) =
        max 0 (g i - g (i + 1)) := by
      have hpos : 0 ≤ lam * D i := mul_nonneg hl.le (D_pos i).le
      rw [mul_max_of_nonneg _ _ hpos, mul_zero]
      congr 1
      dsimp [g]; rw [D_eq_two_pow, D_eq_two_pow, pow_succ]; ring
    calc
      ((m / 2 ^ i : ℕ) : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
          max 0 (2 * v (lam * D i) - 4 * v (lam * D (i + 1)))
        ≤ ((m : ℝ) / lam) * (lam * D i) *
          max 0 (2 * v (lam * D i) - 4 * v (lam * D (i + 1))) :=
        mul_le_mul_of_nonneg_right hcap (le_max_left _ _)
      _ = ((m : ℝ) / lam) * max 0 (g i - g (i + 1)) := by
        rw [mul_assoc, hg_eq]
  have hsum : ∑ i ∈ range d, max 0 (g i - g (i + 1)) ≤ 23 / 50 := by
    apply unimodal_drop_sum g (23 / 50) (by norm_num)
    · intro i
      dsimp [g]
      exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hl.le (D_pos i).le))
        (v_nonneg _ (mul_nonneg hl.le (D_pos i).le))
    · intro i
      exact two_mul_t_v_le (lam * D i) (mul_nonneg hl.le (D_pos i).le)
    · intro i j hij hdec
      have hti : 0 < lam * D i := mul_pos hl (D_pos i)
      have htj : 0 < lam * D j := mul_pos hl (D_pos j)
      have hD_le : lam * D i ≤ lam * D j := by
        apply mul_le_mul_of_nonneg_left _ hl.le
        rw [D_eq_two_pow, D_eq_two_pow]
        exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij
      have hDi : lam * D (i + 1) = 2 * (lam * D i) := by
        rw [D_eq_two_pow, D_eq_two_pow, pow_succ]; ring
      have hDj : lam * D (j + 1) = 2 * (lam * D j) := by
        rw [D_eq_two_pow, D_eq_two_pow, pow_succ]; ring
      have hv_i : 4 * v (2 * (lam * D i)) ≤ 2 * v (lam * D i) := by
        dsimp [g] at hdec
        rw [hDi] at hdec
        have : (lam * D i) * (4 * v (2 * (lam * D i))) ≤ (lam * D i) * (2 * v (lam * D i)) := by
          linarith only [hdec]
        exact le_of_mul_le_mul_left this hti
      have hv_j := v_ratio_mono hti.le hD_le hv_i
      dsimp [g]
      rw [hDj]
      have := mul_le_mul_of_nonneg_left hv_j htj.le
      linarith only [this]
  have hml_nn : 0 ≤ (m:ℝ)/lam := div_nonneg (Nat.cast_nonneg m) hl.le
  have hh := mul_le_mul_of_nonneg_left hsum hml_nn
  linarith only [hdiff,hh]

/-- Discharges the exact hreserve assumption of the signed Gaussian endpoint. -/
theorem actual_reserve (m : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1/8) (hn : 128 ≤ (m:ℝ)*lam) :
    (16/25:ℝ)*refVariance (Nat.log 2 m+1) m (Real.exp (-lam)) ≤
      varianceReserve (Nat.log 2 m+1) m (Real.exp (-lam)) := by
  have hV := variance_lower m lam hl hl8 hn
  rw [← refVariance_eq_V m lam] at hV
  have hloss := reserve_loss_le m lam hl
  have he : (23/18:ℝ)*(m:ℝ)/lam = (23/18:ℝ)*((m:ℝ)/lam) := by ring
  rw [he] at hV
  have hp : (23/50:ℝ)*((m:ℝ)/lam) ≤
      (9/25:ℝ)*refVariance (Nat.log 2 m+1) m (Real.exp (-lam)) := by
    linarith only [hV]
  linarith only [hloss,hp]

theorem actual_gaussian_integral_small (m k : ℕ) (lam : ℝ)
    (hl : 0 < lam) (hl8 : lam ≤ 1/8) (hn : 128 ≤ (m:ℝ)*lam) :
    let d := Nat.log 2 m+1
    let z := Real.exp (-lam)
    let V := refVariance d m z
    Real.sqrt (Real.pi/2)*gaussianScore d m z V k ≤
      ∫ s : ℝ in Ioi 0, normalizedCurve d m z V k s := by
  dsimp only
  have hV := variance_lower m lam hl hl8 hn
  rw [← refVariance_eq_V m lam] at hV
  have hm : 0 < (m:ℝ) := by
    by_contra h
    push Not at h
    have hprod := mul_nonpos_of_nonpos_of_nonneg h hl.le
    linarith only [hn,hprod]
  have hpos : 0 < (23/18:ℝ)*(m:ℝ)/lam := by positivity
  exact actual_gaussian_integral_lower _ _ _ _ _ (Real.exp_pos _).le
    (hpos.trans_le hV) rfl (actual_reserve m lam hl hl8 hn)

end
end Swarm.BBFM7.GlobalVariancePotential
