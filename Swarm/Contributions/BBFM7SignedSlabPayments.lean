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
  unfold H chord at *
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
        (X l-T*Z l)^2/(2*T) := by field_simp [hT.ne'] <;> ring
      linarith only [he,div_nonneg (sq_nonneg (X l-T*Z l)) (show 0 ≤ 2*T by positivity)])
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
    (2*w.extra) s w.frac hz (by positivity) hmean
  rw [he] at h
  have h1 := mul_le_mul_of_nonneg_left hAp (show 0 ≤ 1/(2*T) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hsq (show 0 ≤ T/2 by positivity)
  have h3 : E m lam (fun l => X l*Z l) ≤
      Ap^2/(2*T)+(T/2)*(w.frac+(1-w.frac)*Real.exp (-(2*w.extra*s^2))) := by
    change E m lam (fun l => X l*Z l) ≤ _
    dsimp [E] at *
    nlinarith only [h,h1,h2]
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ H w 3 s by unfold H; positivity)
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
    (show 0 ≤ H w 3 s by unfold H; positivity)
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
    field_simp [hA.ne',hJ.ne',hL.ne'] <;> ring
  have h2 : T*K ≤ Ap*L := by
    dsimp [T]
    rw [div_mul_eq_mul_div,div_le_iff₀ hL]
    have hh := mul_le_mul_of_nonneg_left h hA.le
    nlinarith only [hh]
  exact ⟨T,hT,by rw [h1]; linarith only [h2]⟩

end

#print axioms weighted_reward_chord
#print axioms cross_integral_payment
#print axioms scalar_cross_witness

end Swarm.BBFM7.SignedSlabPayments
