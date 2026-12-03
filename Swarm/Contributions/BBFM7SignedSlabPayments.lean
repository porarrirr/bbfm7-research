import Swarm.Contributions.BBFM7SlabQuadrature

/-! The normalized literal low and middle arc payments. No integrated
source error or signed curvature premise is used. The scalar inputs
are the actual max-group moment comparisons, angular table
comparisons and first/second displacement moments. All quadratures
are explicit real expressions in SlabQuadrature. -/

open Finset Set MeasureTheory Polynomial BinaryResearch
open scoped BigOperators Interval

namespace Swarm.BBFM7.SignedSlabPayments

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.SignedError
open ReferenceVariance OuterReferenceMoments OuterDependentMoments
open ActualGaussianIntegral ActualSignedArc128 OuterUnconditionalCurvature
open SlabSourceBounds SlabQuadrature LiteralHighTail128

noncomputable section
set_option maxHeartbeats 4000000

abbrev depth (m : ℕ) := Nat.log 2 m+1
abbrev ztilt (lam : ℝ) := Real.exp (-lam)
abbrev E (m : ℕ) (lam : ℝ) (f : (ℕ → ℕ) → ℝ) : ℝ :=
  jointExpect (depth m) m m 0 (ztilt lam) f
abbrev R (m : ℕ) (lam : ℝ) : ℝ := Real.sqrt (V m lam)

def multiplier (m : ℕ) (lam s : ℝ) : ℝ :=
  2*V m lam*(1-Real.cos (s/R m lam))

theorem multiplier_bounds (m : ℕ) (lam s : ℝ) (hv : 0 < V m lam) :
    0 ≤ multiplier m lam s ∧ multiplier m lam s ≤ s^2 := by
  unfold multiplier
  constructor
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
  · have hc := Real.one_sub_sq_div_two_le_cos (x := s/R m lam)
    have hh := mul_le_mul_of_nonneg_left
      (show 2*(1-Real.cos (s/R m lam)) ≤ (s/R m lam)^2 by linarith only [hc]) hv.le
    have he : V m lam*(s/R m lam)^2 = s^2 := by
      rw [div_pow,Real.sq_sqrt hv.le]
      field_simp [hv.ne']
    nlinarith only [hh,he]

def adverse (m : ℕ) (lam scale : ℝ) (l : ℕ → ℕ) : ℝ :=
  max 0 (lam*meanLoss (depth m) (ztilt lam) l-4)/scale

def factorsAt (m : ℕ) (lam s : ℝ) (l : ℕ → ℕ) : List Factor :=
  signedFactors (actualBits (depth m) m (ztilt lam) l) (s/R m lam)

def errorFourth (m : ℕ) (lam s : ℝ) : ℝ :=
  multiplier m lam s*E m lam (fun l =>
    retained 1 (factorsAt m lam s l)*sumE (factorsAt m lam s l))
def errorPair (m : ℕ) (lam s : ℝ) : ℝ :=
  multiplier m lam s*E m lam (fun l =>
    retained 2 (factorsAt m lam s l)*pairI (factorsAt m lam s l))
def errorCross (m : ℕ) (lam s : ℝ) : ℝ :=
  multiplier m lam s*E m lam (fun l =>
    ((s/R m lam)/lam)*max 0 (lam*meanLoss (depth m) (ztilt lam) l-4)*
      (retained 1 (factorsAt m lam s l)*sumI (factorsAt m lam s l)))

structure AngularCell where
  j : ℕ
  beta : ℝ
  damp : ℝ
  extra : ℝ
  frac : ℝ
  o : ℕ → ℝ
  g : ℕ → ℝ

structure AngularOK (m : ℕ) (lam : ℝ) (q : ℕ) (w : AngularCell) : Prop where
  index : w.j < depth m
  row : 0 < levelRow w.j m
  dampPos : 0 < w.damp
  extraNonneg : 0 ≤ w.extra
  fracNonneg : 0 ≤ w.frac
  fracLe : w.frac ≤ 1
  fracBound : min 1 ((3/2)/(SmallTilt.prob (levelTilt w.j (ztilt lam))*
    (levelRow w.j m:ℝ))) ≤ w.frac
  originalBound : ∀ i < depth m, w.o i ≤ original lam w.beta i
  mergedBound : ∀ i < depth m, w.g i ≤ merged lam w.beta i
  baseBound : w.damp*V m lam+(q:ℝ)*(9/32)/lam^2 ≤ groupBase (depth m) m w.o w.g
  extraBound : w.extra*V m lam ≤ (levelRow w.j m:ℝ)*((2:ℝ)^w.j)^2/2*
    max 0 (w.o w.j-w.g w.j)

def W (m : ℕ) (w : AngularCell) (s : ℝ) (l : ℕ → ℕ) : ℝ :=
  reward m w.j w.extra s l
def H (w : AngularCell) (n : ℕ) (s : ℝ) : ℝ :=
  s^(2*n)*Real.exp (-w.damp*s^2)
def chord (w : AngularCell) (n : ℕ) (s : ℝ) : ℝ :=
  w.frac*H w n s+(1-w.frac)*(s^(2*n)*Real.exp (-(w.damp+w.extra)*s^2))

def rewardPayment (w : AngularCell) (a : ℝ) (b : Option ℝ) (n : ℕ) : ℝ :=
  w.frac*evenMoment w.damp a b n+
    (1-w.frac)*evenMoment (w.damp+w.extra) a b n

def squarePayment (w : AngularCell) (a : ℝ) (b : Option ℝ) (n : ℕ) : ℝ :=
  w.frac*evenMoment w.damp a b n+
    (1-w.frac)*evenMoment (w.damp+2*w.extra) a b n

private lemma tilt_le (lam : ℝ) (hl : 0 < lam) : ztilt lam ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

theorem angular_at (m : ℕ) (lam s : ℝ) (q : ℕ) (w : AngularCell)
    (hl : 0 < lam) (hv : 0 < V m lam) (hw : AngularOK m lam q w)
    (hs : 0 ≤ s) (hcut : s/R m lam ≤ w.beta*lam)
    (l : ℕ → ℕ) (hcap : CapOK (depth m) m l) :
    retained q (factorsAt m lam s l) ≤
      Real.exp (-w.damp*s^2)*W m w s l := by
  have hr := Real.sqrt_pos.2 hv
  have h := single_layer_retained (Nat.log 2 m) m w.j q lam w.beta
    (s/R m lam) (V m lam) w.damp w.extra w.o w.g l hl hv
    (div_nonneg hs hr.le) hcut hw.index hcap hw.originalBound hw.mergedBound
    hw.baseBound hw.extraBound
  have he : s/R m lam*Real.sqrt (V m lam) = s := by
    change s/R m lam*R m lam=s
    field_simp [hr.ne']
  rw [he] at h
  exact h

private theorem W_bounds (m : ℕ) (lam : ℝ) (q : ℕ) (w : AngularCell)
    (hw : AngularOK m lam q w) (s : ℝ) (l : ℕ → ℕ)
    (hcap : CapOK (depth m) m l) : 0 ≤ W m w s l ∧ W m w s l ≤ 1 := by
  unfold W reward
  exact ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (mul_nonneg hw.extraNonneg (sq_nonneg s))
      (sub_nonneg.mpr (fraction_le_one (depth m) m w.j hw.index l hcap))))⟩

theorem weighted_reward_chord (m : ℕ) (lam : ℝ) (q : ℕ) (w : AngularCell)
    (hl : 0 < lam) (hw : AngularOK m lam q w) (n : ℕ) (s : ℝ) :
    H w n s*E m lam (W m w s) ≤ chord w n s := by
  have hmean := (lag_fraction_mean (depth m) m w.j hw.index hw.row
    (ztilt lam) (Real.exp_pos _) (tilt_le lam hl)).trans hw.fracBound
  have h := reward_chord (depth m) m w.j hw.index (ztilt lam)
    w.extra s w.frac (Real.exp_pos _).le hw.extraNonneg hmean
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ H w n s by
    unfold H; rw [pow_mul]; positivity)
  unfold chord at *
  unfold H E W at *
  rw [show -(w.damp+w.extra)*s^2 = -w.damp*s^2 + -(w.extra*s^2) by ring,
    Real.exp_add]
  nlinarith only [h1]

/-- Same-law Young, stated on the actual finite path law. The square
reward equals the reward with twice the selected extra exponent. -/
theorem weighted_cross_young (m : ℕ) (lam : ℝ) (q : ℕ) (w : AngularCell)
    (hl : 0 < lam) (hw : AngularOK m lam q w)
    (scale Ap T : ℝ) (hT : 0 < T)
    (hAp : E m lam (fun l => (adverse m lam scale l)^2) ≤ Ap^2) (s : ℝ) :
    H w 3 s*E m lam (fun l => adverse m lam scale l*W m w s l) ≤
      (Ap^2/(2*T))*H w 3 s+(T/2)*
        (w.frac*H w 3 s+(1-w.frac)*(s^6*Real.exp (-(w.damp+2*w.extra)*s^2))) := by
  let X := adverse m lam scale
  let Z := W m w s
  have hz : 0 ≤ ztilt lam := (Real.exp_pos _).le
  have h := joint_mono (depth m) m m 0 le_rfl (ztilt lam) hz
    (fun l => X l*Z l) (fun l => (1/(2*T))*(X l)^2+(T/2)*(Z l)^2+0)
    (fun l => by
      -- direct divided square, avoiding any product-measure assumption
      have he : (1/(2*T))*(X l)^2+(T/2)*(Z l)^2+0-X l*Z l =
        (X l-T*Z l)^2/(2*T) := by field_simp [hT.ne']; ring
      linarith only [he,div_nonneg (sq_nonneg (X l-T*Z l)) (by linarith : (0:ℝ) ≤ 2*T)])
  rw [joint_linear (depth m) m m 0 le_rfl (ztilt lam) hz,add_zero] at h
  have he : (fun l => (Z l)^2) = reward m w.j (2*w.extra) s := by
    funext l
    dsimp [Z,W,reward]
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hmean := (lag_fraction_mean (depth m) m w.j hw.index hw.row
    (ztilt lam) (Real.exp_pos _) (tilt_le lam hl)).trans hw.fracBound
  have hsq := reward_chord (depth m) m w.j hw.index (ztilt lam)
    (2*w.extra) s w.frac hz (mul_nonneg (by norm_num) hw.extraNonneg) hmean
  rw [he] at h
  have h1 := mul_le_mul_of_nonneg_left hAp (div_nonneg zero_le_one (by linarith : (0:ℝ) ≤ 2*T))
  have h2 := mul_le_mul_of_nonneg_left hsq (div_nonneg hT.le (by norm_num : (0:ℝ) ≤ 2))
  have h3 : E m lam (fun l => X l*Z l) ≤
      Ap^2/(2*T)+(T/2)*(w.frac+(1-w.frac)*Real.exp (-(2*w.extra*s^2))) := by
    dsimp only [E, X, Z] at *
    have e1 : 1/(2*T)*Ap^2 = Ap^2/(2*T) := by ring
    linarith only [h,h1,h2,e1]
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ H w 3 s by unfold H; rw [pow_mul]; positivity)
  unfold H at *
  rw [show -(w.damp+2*w.extra)*s^2 = -w.damp*s^2 + -(2*w.extra*s^2) by ring,
    Real.exp_add]
  nlinarith only [h4]

theorem weighted_cross_first (m : ℕ) (lam : ℝ) (q : ℕ) (w : AngularCell)
    (hw : AngularOK m lam q w) (scale An : ℝ) (hscale : 0 < scale)
    (hAn : E m lam (adverse m lam scale) ≤ An) (s : ℝ) :
    H w 3 s*E m lam (fun l => adverse m lam scale l*W m w s l) ≤ An*H w 3 s := by
  have h := joint_mono_cap (depth m) m m 0 le_rfl (ztilt lam) (Real.exp_pos _).le
    (fun l => adverse m lam scale l*W m w s l) (adverse m lam scale)
    (fun l hcap => by
      have hx : 0 ≤ adverse m lam scale l :=
        div_nonneg (le_max_left _ _) hscale.le
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (W_bounds m lam q w hw s l hcap).2 hx)
  have h1 := mul_le_mul_of_nonneg_left (h.trans hAn)
    (show 0 ≤ H w 3 s by unfold H; rw [pow_mul]; positivity)
  linarith only [h1]

theorem joint_continuous :
    ∀ (d m a b : ℕ) (z : ℝ) (f : ℝ → (ℕ → ℕ) → ℝ),
      (∀ l, Continuous (fun t => f t l)) →
      Continuous (fun t => jointExpect d m a b z (f t)) := by
  intro d
  induction d with
  | zero => intro m a b z f hf; simp only [jointExpect]; exact hf _
  | succ d ih =>
    intro m a b z f hf
    simp only [jointExpect,conditional,weighted]
    exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
      (ih _ _ _ _ (fun t tail => f t (consLag (m-a+j) tail)) (fun tail => hf _)))).div_const _

private lemma continuous_signed_damp (a : ℝ × ℝ) :
    Continuous (fun t => (signedBernoulli a.1 (a.2*t)).damp) := by
  unfold signedBernoulli
  dsimp
  fun_prop

private lemma continuous_signed_imagCost (a : ℝ × ℝ) :
    Continuous (fun t => (signedBernoulli a.1 (a.2*t)).imagCost) := by
  unfold signedBernoulli
  dsimp
  fun_prop

private lemma continuous_signed_realCost (a : ℝ × ℝ) :
    Continuous (fun t => (signedBernoulli a.1 (a.2*t)).realCost) := by
  unfold signedBernoulli
  dsimp
  fun_prop

private lemma continuous_retained (bs : List (ℝ × ℝ)) (k : ℕ) :
    Continuous (fun t => retained k (signedFactors bs t)) := by
  induction bs generalizing k with
  | nil =>
    simp only [signedFactors,List.map_nil,retained]
    exact continuous_const
  | cons a bs ih =>
    cases k with
    | zero =>
      change Continuous (fun t =>
        (signedBernoulli a.1 (a.2*t)).damp*retained 0 (signedFactors bs t))
      exact (continuous_signed_damp a).mul (ih 0)
    | succ k =>
      change Continuous (fun t => max (retained k (signedFactors bs t))
        ((signedBernoulli a.1 (a.2*t)).damp*retained (k+1) (signedFactors bs t)))
      exact (ih k).max ((continuous_signed_damp a).mul (ih (k+1)))

private lemma continuous_sumI (bs : List (ℝ × ℝ)) :
    Continuous (fun t => sumI (signedFactors bs t)) := by
  induction bs with
  | nil =>
    simp only [signedFactors,List.map_nil,sumI,List.sum_nil]
    exact continuous_const
  | cons a bs ih =>
    change Continuous (fun t =>
      (signedBernoulli a.1 (a.2*t)).imagCost+sumI (signedFactors bs t))
    exact (continuous_signed_imagCost a).add ih

private lemma continuous_sumE (bs : List (ℝ × ℝ)) :
    Continuous (fun t => sumE (signedFactors bs t)) := by
  induction bs with
  | nil =>
    simp only [signedFactors,List.map_nil,sumE,List.sum_nil]
    exact continuous_const
  | cons a bs ih =>
    change Continuous (fun t =>
      (signedBernoulli a.1 (a.2*t)).realCost+sumE (signedFactors bs t))
    exact (continuous_signed_realCost a).add ih

private lemma continuous_pairI (bs : List (ℝ × ℝ)) :
    Continuous (fun t => pairI (signedFactors bs t)) := by
  induction bs with
  | nil =>
    simp only [signedFactors,List.map_nil,pairI]
    exact continuous_const
  | cons a bs ih =>
    change Continuous (fun t => (signedBernoulli a.1 (a.2*t)).imagCost*
      sumI (signedFactors bs t)+pairI (signedFactors bs t))
    exact ((continuous_signed_imagCost a).mul (continuous_sumI bs)).add ih

theorem signed_error_continuous (d m : ℕ) (lam S : ℝ) (l : ℕ → ℕ) :
    Continuous (fun theta => signedPathErrorS d m lam S theta l) := by
  let bs := actualBits d m (Real.exp (-lam)) l
  have hβ : Continuous (fun t : ℝ => t/lam) := by fun_prop
  exact (((continuous_retained bs 1).mul (continuous_sumE bs)).add
    ((continuous_retained bs 2).mul (continuous_pairI bs))).add
    ((hβ.mul continuous_const).mul
      ((continuous_retained bs 1).mul (continuous_sumI bs)))

theorem actual_signed_error_integrable (d m : ℕ) (lam S a b : ℝ) :
    IntervalIntegrable (fun theta => 2*(1-Real.cos theta)*
      jointExpect d m m 0 (Real.exp (-lam)) (signedPathErrorS d m lam S theta))
      volume a b := by
  have hc := joint_continuous d m m 0 (Real.exp (-lam))
    (fun t l => signedPathErrorS d m lam S t l)
    (fun l => signed_error_continuous d m lam S l)
  have hw : Continuous (fun t : ℝ => 2*(1-Real.cos t)) := by fun_prop
  exact (hw.mul hc).intervalIntegrable a b


/-- Integrate an explicit nonnegative Gaussian chord over any actual
subinterval, with both finite and infinite enclosing slabs. -/
theorem rewardPayment_sound (w : AngularCell) (a l u : ℝ) (b : Option ℝ) (n : ℕ)
    (hd : 0 < w.damp) (hc : 0 ≤ w.extra) (hf : 0 ≤ w.frac) (hf1 : w.frac ≤ 1)
    (ha : 0 ≤ a) (hal : a ≤ l) (hlu : l ≤ u) (hb : ∀ v, b=some v → u ≤ v) :
    (∫ s in l..u,chord w n s) ≤ rewardPayment w a b n := by
  have h1 := evenMoment_sound w.damp a l u b n hd ha hal hlu hb
  have h2 := evenMoment_sound (w.damp+w.extra) a l u b n
    (by linarith) ha hal hlu hb
  unfold chord H rewardPayment
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hf)
    (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hf1))

theorem squarePayment_sound (w : AngularCell) (a l u : ℝ) (b : Option ℝ)
    (hd : 0 < w.damp) (hc : 0 ≤ w.extra) (hf : 0 ≤ w.frac) (hf1 : w.frac ≤ 1)
    (ha : 0 ≤ a) (hal : a ≤ l) (hlu : l ≤ u) (hb : ∀ v, b=some v → u ≤ v) :
    (∫ s in l..u,w.frac*H w 3 s+
      (1-w.frac)*(s^6*Real.exp (-(w.damp+2*w.extra)*s^2))) ≤ squarePayment w a b 3 := by
  let w' := { w with extra := 2*w.extra }
  exact rewardPayment_sound w' a l u b 3 hd (by dsimp [w']; positivity) hf hf1 ha hal hlu hb

/-- The actual finite-interval cross integral, with scalar Young
parameter T. No mixed integral or mixed moment is an assumption. -/
theorem cross_integral_payment (m : ℕ) (lam : ℝ) (q : ℕ) (w : AngularCell)
    (hl : 0 < lam) (hw : AngularOK m lam q w) (scale An Ap T : ℝ)
    (hscale : 0 < scale) (hT : 0 < T) (hAn0 : 0 ≤ An)
    (hAn : E m lam (adverse m lam scale) ≤ An)
    (hAp : E m lam (fun l => (adverse m lam scale l)^2) ≤ Ap^2)
    (a l u : ℝ) (b : Option ℝ) (ha : 0 ≤ a) (hal : a ≤ l) (hlu : l ≤ u)
    (hb : ∀ v, b=some v → u ≤ v) :
    (∫ s in l..u,H w 3 s*E m lam (fun p => adverse m lam scale p*W m w s p)) ≤
      min (An*evenMoment w.damp a b 3)
        ((Ap^2/(2*T))*evenMoment w.damp a b 3+(T/2)*squarePayment w a b 3) := by
  have hcont : Continuous (fun s => E m lam (fun p => adverse m lam scale p*W m w s p)) := by
    apply joint_continuous
    intro p
    unfold W reward
    fun_prop
  have hF : IntervalIntegrable (fun s => H w 3 s*
      E m lam (fun p => adverse m lam scale p*W m w s p)) volume l u :=
    ((show Continuous (H w 3) by unfold H; fun_prop).mul hcont).intervalIntegrable _ _
  have hJ := evenMoment_sound w.damp a l u b 3 hw.dampPos ha hal hlu hb
  have hK := squarePayment_sound w a l u b hw.dampPos hw.extraNonneg
    hw.fracNonneg hw.fracLe ha hal hlu hb
  apply le_min
  · have h := intervalIntegral.integral_mono_on hlu hF
      (Continuous.intervalIntegrable (by unfold H; fun_prop) _ _)
      (fun s _ => weighted_cross_first m lam q w hw scale An hscale hAn s)
    rw [intervalIntegral.integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hJ hAn0)
  · have h := intervalIntegral.integral_mono_on hlu hF
      (Continuous.intervalIntegrable (by unfold H; fun_prop) _ _)
      (fun s _ => weighted_cross_young m lam q w hl hw scale Ap T hT hAp s)
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by unfold H; fun_prop) _ _)
      (Continuous.intervalIntegrable (by unfold H; fun_prop) _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hJ (by positivity))
      (mul_le_mul_of_nonneg_left hK (by positivity)))


/-- Deterministic scalar Young witness for the outward square-root
used by the checker. This does not require product-measure
Cauchy-Schwarz or an evaluation of the mixed integral. -/
theorem scalar_cross_witness (Ap J K L : ℝ) (hA : 0 < Ap) (hJ : 0 < J)
    (hL : 0 < L) (h : J*K ≤ L^2) :
    ∃ T : ℝ, 0 < T ∧ (Ap^2/(2*T))*J+(T/2)*K ≤ Ap*L := by
  let T := Ap*J/L
  have hT : 0 < T := by dsimp [T]; positivity
  have h1 : Ap^2/(2*T)*J = Ap*L/2 := by
    dsimp [T]
    field_simp [hA.ne',hJ.ne',hL.ne']
  have h2 : T*K ≤ Ap*L := by
    dsimp [T]
    rw [div_mul_eq_mul_div,div_le_iff₀ hL]
    have hh := mul_le_mul_of_nonneg_left h hA.le
    nlinarith only [hh]
  exact ⟨T,hT,by rw [h1]; linarith only [h2]⟩


/-- Bound the actual fourth Taylor sum before taking any expectation. -/
private theorem fourth_sum_bound (m : ℕ) (lam s b4 : ℝ)
    (hv : 0 < V m lam)
    (h4 : maxMoment (depth m) m (ztilt lam) fourthWeight ≤
      24*b4*(R m lam)^4) (p : ℕ → ℕ) (hcap : CapOK (depth m) m p) :
    sumE (factorsAt m lam s p) ≤ b4*s^4 := by
  have hr := Real.sqrt_pos.2 hv
  unfold factorsAt
  rw [sumE_exact_weight]
  have h := (actual_maxMoment (depth m) m (ztilt lam) p hcap fourthWeight).trans h4
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (s/R m lam)^4/24 by positivity)
  have he : (s/R m lam)^4/24*(24*b4*(R m lam)^4)=b4*s^4 := by
    field_simp [hr.ne']
  rwa [he] at hh

private theorem cubic_sum_bound (m : ℕ) (lam s b3 : ℝ)
    (hv : 0 < V m lam) (hs : 0 ≤ s)
    (h3 : maxMoment (depth m) m (ztilt lam) cubicWeight ≤
      6*b3*(R m lam)^3) (p : ℕ → ℕ) (hcap : CapOK (depth m) m p) :
    sumI (factorsAt m lam s p) ≤ b3*s^3 := by
  have hr := Real.sqrt_pos.2 hv
  unfold factorsAt
  rw [sumI_exact_weight _ _ (div_nonneg hs hr.le)]
  have h := (actual_maxMoment (depth m) m (ztilt lam) p hcap cubicWeight).trans h3
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (s/R m lam)^3/6 by positivity)
  have he : (s/R m lam)^3/6*(6*b3*(R m lam)^3)=b3*s^3 := by
    field_simp [hr.ne']
  rwa [he] at hh

private theorem cross_sum_bound (m : ℕ) (lam s scale bx : ℝ)
    (hl : 0 < lam) (hv : 0 < V m lam) (hs : 0 ≤ s) (hscale : 0 < scale)
    (hx : scale*maxMoment (depth m) m (ztilt lam) cubicWeight ≤
      6*bx*lam*(R m lam)^4) (p : ℕ → ℕ) (hcap : CapOK (depth m) m p) :
    ((s/R m lam)/lam)*scale*sumI (factorsAt m lam s p) ≤ bx*s^4 := by
  have hr := Real.sqrt_pos.2 hv
  unfold factorsAt
  rw [sumI_exact_weight _ _ (div_nonneg hs hr.le)]
  have h := mul_le_mul_of_nonneg_left
    (actual_maxMoment (depth m) m (ztilt lam) p hcap cubicWeight) hscale.le
  have hh := mul_le_mul_of_nonneg_left (h.trans hx)
    (show 0 ≤ ((s/R m lam)/lam)*((s/R m lam)^3/6) by positivity)
  have he : ((s/R m lam)/lam)*((s/R m lam)^3/6)*
      (6*bx*lam*(R m lam)^4)=bx*s^4 := by
    field_simp [hr.ne',hl.ne']
  rw [he] at hh
  nlinarith only [hh]

private theorem factor_valid (m : ℕ) (lam s : ℝ) (hl : 0 < lam)
    (_hv : 0 < V m lam) (hs : 0 ≤ s) (hcut : s/R m lam ≤ 9*lam/32)
    (p : ℕ → ℕ) :
    ∀ f ∈ factorsAt m lam s p, Valid f := by
  intro f hf
  exact (actual_valid_signed (Nat.log 2 m) m lam (s/R m lam) p hl
    (div_nonneg hs (Real.sqrt_nonneg _)) hcut f hf).1

/-- One slab's fourth term. It can choose its own minimizing layer,
independently of the pair and mixed-error terms. -/
theorem fourth_pointwise (m : ℕ) (lam s b4 : ℝ) (w : AngularCell)
    (hl : 0 < lam) (hv : 0 < V m lam) (hw : AngularOK m lam 2 w)
    (hs : 0 ≤ s) (hc : s/R m lam ≤ w.beta*lam)
    (hsmall : s/R m lam ≤ 9*lam/32) (hb4 : 0 ≤ b4)
    (h4 : maxMoment (depth m) m (ztilt lam) fourthWeight ≤
      24*b4*(R m lam)^4) :
    errorFourth m lam s ≤ b4*chord w 3 s := by
  let F := fun p => factorsAt m lam s p
  have hz : 0 ≤ ztilt lam := (Real.exp_pos _).le
  have hpath (p : ℕ → ℕ) (hp : CapOK (depth m) m p) :
      multiplier m lam s*(retained 1 (F p)*sumE (F p)) ≤
        (b4*H w 3 s)*W m w s p := by
    have hvalid := factor_valid m lam s hl hv hs hsmall p
    have hd2 := angular_at m lam s 2 w hl hv hw hs hc p hp
    have hd1 := (retained_mono (F p) hvalid 1).trans hd2
    have hsum := fourth_sum_bound m lam s b4 hv h4 p hp
    have hprod := mul_le_mul hd1 hsum (raw_nonneg (F p) hvalid).2.1
      (by unfold W reward; positivity)
    have hm := multiplier_bounds m lam s hv
    have hnn := mul_nonneg (retained_nonneg (F p) hvalid 1) (raw_nonneg (F p) hvalid).2.1
    have hh := mul_le_mul hm.2 hprod hnn (sq_nonneg s)
    unfold H
    dsimp only [F] at *
    exact hh.trans (le_of_eq (by ring))
  unfold errorFourth
  change multiplier m lam s*E m lam (fun p => retained 1 (F p)*sumE (F p)) ≤ _
  rw [← joint_scale (depth m) m m 0 le_rfl (ztilt lam) hz]
  have he := joint_mono_cap (depth m) m m 0 le_rfl (ztilt lam) hz _ _ hpath
  rw [joint_scale (depth m) m m 0 le_rfl (ztilt lam) hz (b4*H w 3 s) (W m w s)] at he
  have hh := mul_le_mul_of_nonneg_left (weighted_reward_chord m lam 2 w hl hw 3 s) hb4
  exact he.trans (le_trans (le_of_eq (by ring)) hh)

/-- One slab's pair-of-cubics term, with a separately selected layer. -/
theorem pair_pointwise (m : ℕ) (lam s b3 : ℝ) (w : AngularCell)
    (hl : 0 < lam) (hv : 0 < V m lam) (hw : AngularOK m lam 2 w)
    (hs : 0 ≤ s) (hc : s/R m lam ≤ w.beta*lam)
    (hsmall : s/R m lam ≤ 9*lam/32)
    (h3 : maxMoment (depth m) m (ztilt lam) cubicWeight ≤
      6*b3*(R m lam)^3) :
    errorPair m lam s ≤ (b3^2/2)*chord w 4 s := by
  let F := fun p => factorsAt m lam s p
  have hz : 0 ≤ ztilt lam := (Real.exp_pos _).le
  have hpath (p : ℕ → ℕ) (hp : CapOK (depth m) m p) :
      multiplier m lam s*(retained 2 (F p)*pairI (F p)) ≤
        ((b3^2/2)*H w 4 s)*W m w s p := by
    have hvalid := factor_valid m lam s hl hv hs hsmall p
    have hd2 := angular_at m lam s 2 w hl hv hw hs hc p hp
    have hsum := cubic_sum_bound m lam s b3 hv hs h3 p hp
    have hpair := pairI_le_half_sumI_sq (F p) hvalid
    have hsq := pow_le_pow_left₀ (raw_nonneg (F p) hvalid).1 hsum 2
    have hb : pairI (F p) ≤ (b3^2/2)*s^6 := by nlinarith only [hpair,hsq]
    have hprod := mul_le_mul hd2 hb (raw_nonneg (F p) hvalid).2.2
      (by unfold W reward; positivity)
    have hm := multiplier_bounds m lam s hv
    have hnn := mul_nonneg (retained_nonneg (F p) hvalid 2) (raw_nonneg (F p) hvalid).2.2
    have hh := mul_le_mul hm.2 hprod hnn (sq_nonneg s)
    unfold H
    dsimp only [F] at *
    exact hh.trans (le_of_eq (by ring))
  unfold errorPair
  change multiplier m lam s*E m lam (fun p => retained 2 (F p)*pairI (F p)) ≤ _
  rw [← joint_scale (depth m) m m 0 le_rfl (ztilt lam) hz]
  have he := joint_mono_cap (depth m) m m 0 le_rfl (ztilt lam) hz _ _ hpath
  rw [joint_scale (depth m) m m 0 le_rfl (ztilt lam) hz (b3^2/2*H w 4 s) (W m w s)] at he
  have hh := mul_le_mul_of_nonneg_left (weighted_reward_chord m lam 2 w hl hw 4 s)
    (show 0 ≤ b3^2/2 by positivity)
  exact he.trans (le_trans (le_of_eq (by ring)) hh)

/-- The actual adverse mixed term retains its correlation with the
single-layer reward. Scale=1 in bounded N bands and sqrt(N) in the
unbounded band, without changing the signed saddle. -/
theorem cross_pointwise (m : ℕ) (lam s scale bx : ℝ) (w : AngularCell)
    (hl : 0 < lam) (hv : 0 < V m lam) (hw : AngularOK m lam 2 w)
    (hs : 0 ≤ s) (hc : s/R m lam ≤ w.beta*lam)
    (hsmall : s/R m lam ≤ 9*lam/32) (hscale : 0 < scale)
    (hx : scale*maxMoment (depth m) m (ztilt lam) cubicWeight ≤
      6*bx*lam*(R m lam)^4) :
    errorCross m lam s ≤ bx*(H w 3 s*
      E m lam (fun p => adverse m lam scale p*W m w s p)) := by
  let F := fun p => factorsAt m lam s p
  let X := adverse m lam scale
  let B := (s/R m lam)/lam
  have hz : 0 ≤ ztilt lam := (Real.exp_pos _).le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have he (p : ℕ → ℕ) : max 0 (lam*meanLoss (depth m) (ztilt lam) p-4) = scale*X p := by
    dsimp [X,adverse]
    field_simp [hscale.ne']
  have hpath (p : ℕ → ℕ) (hp : CapOK (depth m) m p) :
      multiplier m lam s*(B*(scale*X p)*(retained 1 (F p)*sumI (F p))) ≤
        (bx*H w 3 s)*(X p*W m w s p) := by
    have hvalid := factor_valid m lam s hl hv hs hsmall p
    have hd2 := angular_at m lam s 2 w hl hv hw hs hc p hp
    have hd1 := (retained_mono (F p) hvalid 1).trans hd2
    have hsum := cross_sum_bound m lam s scale bx hl hv hs hscale hx p hp
    have hX : 0 ≤ X p := by dsimp [X,adverse]; positivity
    have hsum0 : 0 ≤ B*scale*sumI (F p) :=
      mul_nonneg (mul_nonneg hB hscale.le) (raw_nonneg (F p) hvalid).1
    have hprod := mul_le_mul hd1 hsum hsum0 (by unfold W reward; positivity)
    have hprod' := mul_le_mul_of_nonneg_right hprod hX
    have hm := multiplier_bounds m lam s hv
    have hnn := mul_nonneg
      (mul_nonneg hB (mul_nonneg hscale.le hX))
      (mul_nonneg (retained_nonneg (F p) hvalid 1) (raw_nonneg (F p) hvalid).1)
    have hprod'' : B*(scale*X p)*(retained 1 (F p)*sumI (F p)) ≤
      (Real.exp (-w.damp*s^2)*W m w s p*(bx*s^4))*X p := by
      nlinarith only [hprod']
    have hh := mul_le_mul hm.2 hprod'' hnn (sq_nonneg s)
    unfold H
    dsimp only [F] at *
    exact hh.trans (le_of_eq (by ring))
  unfold errorCross
  have hf : (fun p => ((s/R m lam)/lam)*max 0
      (lam*meanLoss (depth m) (ztilt lam) p-4)*
      (retained 1 (F p)*sumI (F p))) =
      (fun p => B*(scale*X p)*(retained 1 (F p)*sumI (F p))) := by
    funext p
    rw [he p]
  rw [hf,← joint_scale (depth m) m m 0 le_rfl (ztilt lam) hz]
  have hh := joint_mono_cap (depth m) m m 0 le_rfl (ztilt lam) hz _ _ hpath
  rw [joint_scale (depth m) m m 0 le_rfl (ztilt lam) hz (bx*H w 3 s) (fun p => X p*W m w s p)] at hh
  exact hh.trans (le_of_eq (by ring))

private lemma rotated_abs_retained (bs : List (ℝ × ℝ)) (theta k : ℝ)
    (hp : ∀ a ∈ bs, 0 ≤ a.1 ∧ a.1 ≤ 1) :
    |rotated bs theta k| ≤ retained 0 (signedFactors bs theta) := by
  let fs := factors bs theta
  have hv : ∀ f ∈ fs, Valid f := by
    intro f hf
    dsimp [fs,factors] at hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
    exact valid_bernoulli a.1 (a.2*theta) (hp a ha).1 (hp a ha).2
  have hvf := valid_fold fs hv
  let phi := (bitsMean bs-k)*theta
  have hrot : |rotated bs theta k| ≤ retained 0 fs := by
    change |Real.cos phi*((fs.map toComplex).prod).re-
      Real.sin phi*((fs.map toComplex).prod).im| ≤ retained 0 fs
    rw [← complex_fold,← damp_fold]
    change |Real.cos phi*(RetainedFourier.fold fs).re-
      Real.sin phi*(RetainedFourier.fold fs).im| ≤ (RetainedFourier.fold fs).damp
    have hcs : (Real.cos phi*(RetainedFourier.fold fs).re-
        Real.sin phi*(RetainedFourier.fold fs).im)^2 ≤
        (Real.cos phi^2+Real.sin phi^2)*
          ((RetainedFourier.fold fs).re^2+(RetainedFourier.fold fs).im^2) := by
      nlinarith only [sq_nonneg (Real.cos phi*(RetainedFourier.fold fs).im+
        Real.sin phi*(RetainedFourier.fold fs).re)]
    rw [Real.cos_sq_add_sin_sq,one_mul] at hcs
    exact abs_le_of_sq_le_sq (hcs.trans hvf.2.1) hvf.1
  rw [signedFactors,signed_retained_eq]
  exact hrot

/-- Literal middle-arc curvature loss, with no omitted factors.
The same chord is used, not a different complex source law. -/
theorem middle_pointwise (m k : ℕ) (lam s : ℝ) (w : AngularCell)
    (hl : 0 < lam) (hv : 0 < V m lam) (hw : AngularOK m lam 0 w)
    (hs : 0 ≤ s) (hc : s/R m lam ≤ w.beta*lam) :
    normalizedTailIntegrand m k lam s ≤ chord w 1 s := by
  let d := Nat.log 2 m
  let z := ztilt lam
  let theta := s/R m lam
  have hz : 0 < z := Real.exp_pos _
  have hz1 := tilt_le lam hl
  have hm_lt : m < 2^(d+1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hphase : |ExactFourier.phase (numB (2*m)) z k theta| ≤
      Real.exp (-w.damp*s^2)*E m lam (W m w s) := by
    rw [← jointPhase_eq (d+1) m hm_lt z hz.le k theta,
      jointPhase_rotated (d+1) m z theta k hz.le]
    rw [← joint_scale (depth m) m m 0 le_rfl z hz.le]
    apply joint_abs_cap
    · exact hz.le
    intro p hp
    have hlag : ∀ i ≤ d, p i ≤ m/2^i := fun i hi =>
      hp i (Nat.lt_succ_of_le hi)
    have hbs : ∀ a ∈ actualBits (d+1) m z p, 0 ≤ a.1 ∧ a.1 ≤ 1 := by
      rw [actualBits_dyadic]
      exact path_probs _ (dyadic_layers_ok m d 0 z p hz.le hz1 hlag (Nat.zero_le _))
    exact (rotated_abs_retained _ _ _ hbs).trans
      (angular_at m lam s 0 w hl hv hw hs hc p hp)
  have hm := multiplier_bounds m lam s hv
  have hh := mul_le_mul hm.2 hphase (abs_nonneg _) (sq_nonneg s)
  have h := weighted_reward_chord m lam 0 w hl hw 1 s
  unfold normalizedTailIntegrand multiplier H at *
  dsimp [theta,z] at *
  nlinarith only [hh,h]

lemma fourth_cont (m : ℕ) (lam : ℝ) : Continuous (errorFourth m lam) := by
  have hc := joint_continuous (depth m) m m 0 (ztilt lam)
    (fun s p => retained 1 (factorsAt m lam s p)*sumE (factorsAt m lam s p))
    (fun p => by
      dsimp [factorsAt]
      exact (((continuous_retained _ 1).mul (continuous_sumE _)).comp
        (continuous_id.div_const _)))
  exact (show Continuous (multiplier m lam) by unfold multiplier; fun_prop).mul hc

lemma pair_cont (m : ℕ) (lam : ℝ) : Continuous (errorPair m lam) := by
  have hc := joint_continuous (depth m) m m 0 (ztilt lam)
    (fun s p => retained 2 (factorsAt m lam s p)*pairI (factorsAt m lam s p))
    (fun p => by
      dsimp [factorsAt]
      exact (((continuous_retained _ 2).mul (continuous_pairI _)).comp
        (continuous_id.div_const _)))
  exact (show Continuous (multiplier m lam) by unfold multiplier; fun_prop).mul hc

lemma cross_cont (m : ℕ) (lam : ℝ) : Continuous (errorCross m lam) := by
  have hc := joint_continuous (depth m) m m 0 (ztilt lam)
    (fun s p => ((s/R m lam)/lam)*max 0 (lam*meanLoss (depth m) (ztilt lam) p-4)*
      (retained 1 (factorsAt m lam s p)*sumI (factorsAt m lam s p)))
    (fun p => by
      have h : Continuous (fun s : ℝ => (s/R m lam)/lam) := by fun_prop
      have h' := (((continuous_retained (actualBits (depth m) m (ztilt lam) p) 1).mul
        (continuous_sumI (actualBits (depth m) m (ztilt lam) p))).comp
        (continuous_id.div_const (R m lam)))
      exact (h.mul continuous_const).mul h')
  exact (show Continuous (multiplier m lam) by unfold multiplier; fun_prop).mul hc

theorem mid_cont (m k : ℕ) (lam : ℝ) : Continuous (normalizedTailIntegrand m k lam) := by
  have h : Continuous (fun s : ℝ => s/R m lam) := continuous_id.div_const _
  have h1 := (ExactFourier.phase_continuous (numB (2*m)) (ztilt lam) k).comp h
  unfold normalizedTailIntegrand
  exact (continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp h))).mul h1.abs

private theorem pay_chord (F : ℝ → ℝ) (hF : Continuous F)
    (w : AngularCell) (n : ℕ) (p a l u : ℝ) (b : Option ℝ)
    (hp : 0 ≤ p) (hd : 0 < w.damp) (hc : 0 ≤ w.extra)
    (hf : 0 ≤ w.frac) (hf1 : w.frac ≤ 1)
    (ha : 0 ≤ a) (hal : a ≤ l) (hlu : l ≤ u) (hb : ∀ v, b=some v → u ≤ v)
    (h : ∀ s ∈ Icc l u, F s ≤ p*chord w n s) :
    (∫ s in l..u,F s) ≤ p*rewardPayment w a b n := by
  have hh := intervalIntegral.integral_mono_on hlu
    (hF.intervalIntegrable (μ := MeasureTheory.volume) _ _) (Continuous.intervalIntegrable (by unfold chord H; fun_prop) _ _)
    (fun s hs => h s hs)
  rw [intervalIntegral.integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (rewardPayment_sound w a l u b n hd hc hf hf1 ha hal hlu hb) hp)

theorem fourth_integral_payment (m : ℕ) (lam b4 : ℝ) (w : AngularCell)
    (hl : 0 < lam) (hv : 0 < V m lam) (hw : AngularOK m lam 2 w)
    (hb4 : 0 ≤ b4)
    (h4 : maxMoment (depth m) m (ztilt lam) fourthWeight ≤ 24*b4*(R m lam)^4)
    (a l u : ℝ) (b : Option ℝ) (ha : 0 ≤ a) (hal : a ≤ l) (hlu : l ≤ u)
    (hb : ∀ v, b=some v → u ≤ v) (hc : u/R m lam ≤ w.beta*lam)
    (hsmall : u/R m lam ≤ 9*lam/32) :
    (∫ s in l..u,errorFourth m lam s) ≤ b4*rewardPayment w a b 3 := by
  apply pay_chord _ (fourth_cont m lam) w 3 b4 a l u b hb4 hw.dampPos
    hw.extraNonneg hw.fracNonneg hw.fracLe ha hal hlu hb
  intro s hs
  have hle := div_le_div_of_nonneg_right (c := R m lam) hs.2 (by unfold R; exact Real.sqrt_nonneg _)
  exact fourth_pointwise m lam s b4 w hl hv hw (ha.trans (hal.trans hs.1))
    (hle.trans hc) (hle.trans hsmall) hb4 h4

theorem pair_integral_payment (m : ℕ) (lam b3 : ℝ) (w : AngularCell)
    (hl : 0 < lam) (hv : 0 < V m lam) (hw : AngularOK m lam 2 w)
    (h3 : maxMoment (depth m) m (ztilt lam) cubicWeight ≤ 6*b3*(R m lam)^3)
    (a l u : ℝ) (b : Option ℝ) (ha : 0 ≤ a) (hal : a ≤ l) (hlu : l ≤ u)
    (hb : ∀ v, b=some v → u ≤ v) (hc : u/R m lam ≤ w.beta*lam)
    (hsmall : u/R m lam ≤ 9*lam/32) :
    (∫ s in l..u,errorPair m lam s) ≤ (b3^2/2)*rewardPayment w a b 4 := by
  apply pay_chord _ (pair_cont m lam) w 4 (b3^2/2) a l u b (by positivity)
    hw.dampPos hw.extraNonneg hw.fracNonneg hw.fracLe ha hal hlu hb
  intro s hs
  have hle := div_le_div_of_nonneg_right (c := R m lam) hs.2 (by unfold R; exact Real.sqrt_nonneg _)
  exact pair_pointwise m lam s b3 w hl hv hw (ha.trans (hal.trans hs.1))
    (hle.trans hc) (hle.trans hsmall) h3

theorem actual_cross_integral_payment (m : ℕ) (lam scale bx An Ap T : ℝ) (w : AngularCell)
    (hl : 0 < lam) (hv : 0 < V m lam) (hw : AngularOK m lam 2 w)
    (hscale : 0 < scale) (hbx : 0 ≤ bx) (hAn0 : 0 ≤ An) (hT : 0 < T)
    (hAn : E m lam (adverse m lam scale) ≤ An)
    (hAp : E m lam (fun p => (adverse m lam scale p)^2) ≤ Ap^2)
    (hx : scale*maxMoment (depth m) m (ztilt lam) cubicWeight ≤ 6*bx*lam*(R m lam)^4)
    (a l u : ℝ) (b : Option ℝ) (ha : 0 ≤ a) (hal : a ≤ l) (hlu : l ≤ u)
    (hb : ∀ v, b=some v → u ≤ v) (hc : u/R m lam ≤ w.beta*lam)
    (hsmall : u/R m lam ≤ 9*lam/32) :
    (∫ s in l..u,errorCross m lam s) ≤ bx*
      min (An*evenMoment w.damp a b 3)
        ((Ap^2/(2*T))*evenMoment w.damp a b 3+(T/2)*squarePayment w a b 3) := by
  have hcont : Continuous (fun s => E m lam (fun p => adverse m lam scale p*W m w s p)) := by
    apply joint_continuous
    intro p
    unfold W reward
    fun_prop
  have hG : Continuous (fun s => bx*(H w 3 s*
      E m lam (fun p => adverse m lam scale p*W m w s p))) :=
    continuous_const.mul ((show Continuous (H w 3) by unfold H; fun_prop).mul hcont)
  have hi := intervalIntegral.integral_mono_on hlu
    ((cross_cont m lam).intervalIntegrable (μ := MeasureTheory.volume) _ _) (hG.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (fun s hs => by
      have hle := div_le_div_of_nonneg_right (c := R m lam) hs.2 (by unfold R; exact Real.sqrt_nonneg _)
      exact cross_pointwise m lam s scale bx w hl hv hw (ha.trans (hal.trans hs.1))
        (hle.trans hc) (hle.trans hsmall) hscale hx)
  rw [intervalIntegral.integral_const_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left
    (cross_integral_payment m lam 2 w hl hw scale An Ap T hscale hT hAn0 hAn hAp
      a l u b ha hal hlu hb) hbx)

theorem middle_integral_payment (m k : ℕ) (lam : ℝ) (w : AngularCell)
    (hl : 0 < lam) (hv : 0 < V m lam) (hw : AngularOK m lam 0 w)
    (a l u : ℝ) (b : Option ℝ) (ha : 0 ≤ a) (hal : a ≤ l) (hlu : l ≤ u)
    (hb : ∀ v, b=some v → u ≤ v) (hc : u/R m lam ≤ w.beta*lam) :
    (∫ s in l..u,normalizedTailIntegrand m k lam s) ≤ rewardPayment w a b 1 := by
  have h := pay_chord _ (mid_cont m k lam) w 1 1 a l u b (by norm_num)
    hw.dampPos hw.extraNonneg hw.fracNonneg hw.fracLe ha hal hlu hb
    (fun s hs => by
      rw [one_mul]
      exact middle_pointwise m k lam s w hl hv hw (ha.trans (hal.trans hs.1))
        ((div_le_div_of_nonneg_right hs.2 (Real.sqrt_nonneg _)).trans hc))
  simpa only [one_mul] using h

/-- Generic fixed-normalized-slab sum. It allows zero-width clamped
slabs, which are essential in the middle arc when the actual lower
endpoint moves within a pivot cell. -/
theorem slab_sum_le (F : ℝ → ℝ) (hF : Continuous F)
    (x B : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, (∫ s in x i..x (i+1),F s) ≤ B i) :
    (∫ s in x 0..x n,F s) ≤ ∑ i ∈ range n,B i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hj := h n (Nat.lt_succ_self n)
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (μ := MeasureTheory.volume) (x 0) (x n))
      (hF.intervalIntegrable (μ := MeasureTheory.volume) (x n) (x (n+1)))
    rw [Finset.sum_range_succ]
    linarith only [hi,hj,he]


end

#print axioms weighted_reward_chord
#print axioms cross_integral_payment
#print axioms scalar_cross_witness
#print axioms fourth_integral_payment
#print axioms pair_integral_payment
#print axioms actual_cross_integral_payment
#print axioms middle_integral_payment
#print axioms slab_sum_le

end Swarm.BBFM7.SignedSlabPayments
