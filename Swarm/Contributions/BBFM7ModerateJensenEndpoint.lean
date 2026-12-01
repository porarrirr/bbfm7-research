import Swarm.Contributions.BBFM7ModerateJensen
import Swarm.Contributions.BBFM7UncutRootDamping

/-! Certificate-free complete curvature endpoint on the asymptotic
moderate-tilt half-line. No external finite cells or moment hypotheses. -/
open Polynomial Finset BinaryResearch MeasureTheory Set
open scoped BigOperators Interval

namespace Swarm.BBFM7.ModerateJensen
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.AllPathReserve
open OuterFourierDamping

noncomputable section
set_option maxHeartbeats 2000000

private lemma exp_one_upper : Real.exp 1 ≤ 11/4 := by
  have h := Real.exp_bound' (x := (1:ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private lemma exp_baseline : (1/16:ℝ) ≤ Real.exp (-(19/8:ℝ)) := by
  have hhalf : Real.exp (1/2:ℝ) ≤ 2 := by
    have hhalf0 := exp_upper_recip (1/2:ℝ) (by norm_num)
    norm_num at hhalf0
    exact hhalf0
  have hsq := pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_upper 2
  rw [← Real.exp_nat_mul] at hsq
  norm_num at hsq
  have h25 : Real.exp (5/2:ℝ) ≤ 16 := by
    rw [show (5/2:ℝ)=2+1/2 by ring,Real.exp_add]
    have h := mul_le_mul hsq hhalf (Real.exp_pos _).le (by norm_num)
    linarith only [h]
  have he : Real.exp (19/8:ℝ) ≤ 16 :=
    (Real.exp_le_exp.mpr (by norm_num : (19/8:ℝ) ≤ 5/2)).trans h25
  rw [Real.exp_neg,one_div]
  exact inv_anti₀ (Real.exp_pos _) he

private lemma moments_seventh :
    (∫ s in Ioi (0:ℝ), s^4*Real.exp (-s^2/7)) ≤ 120 ∧
    (∫ s in Ioi (0:ℝ), s^6*Real.exp (-s^2/7)) ≤ 2100 ∧
    (∫ s in Ioi (0:ℝ), s^8*Real.exp (-s^2/7)) ≤ 52000 := by
  have hd : (0:ℝ) < 1/7 := by norm_num
  have h0 := gauss_moment_0 (d:=(1/7:ℝ))
  have h2 := gauss_moment_step hd 0
  have h4 := gauss_moment_step hd 2
  have h6 := gauss_moment_step hd 4
  have h8 := gauss_moment_step hd 6
  have hpi : Real.pi/(1/7:ℝ) ≤ (6:ℝ)^2 := by linarith [Real.pi_lt_four]
  have hsq := Real.sqrt_le_sqrt hpi
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 6)] at hsq
  have hh : (∫ s in Ioi (0:ℝ), s^0*Real.exp (-(1/7:ℝ)*s^2)) ≤ 3 := by linarith only [h0,hsq]
  norm_num at h2 h4 h6 h8 hh
  have h4o : (∫ s in Ioi (0:ℝ), s^4*Real.exp (-(1/7*s^2))) ≤ 120 := by
    linarith only [h2,h4,hh]
  have h6o : (∫ s in Ioi (0:ℝ), s^6*Real.exp (-(1/7*s^2))) ≤ 2100 := by
    linarith only [h4o,h6]
  have h8o : (∫ s in Ioi (0:ℝ), s^8*Real.exp (-(1/7*s^2))) ≤ 52000 := by
    linarith only [h6o,h8]
  have hconv (n : ℕ) :
      (∫ s in Ioi (0:ℝ), s^n*Real.exp (-(1/7*s^2))) =
        ∫ s in Ioi (0:ℝ), s^n*Real.exp (-s^2/7) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    change s^n*Real.exp (-(1/7*s^2)) = s^n*Real.exp (-s^2/7)
    have harg : -(1/7*s^2) = -s^2/7 := by ring
    rw [harg]
  rw [hconv 4] at h4o
  rw [hconv 6] at h6o
  rw [hconv 8] at h8o
  exact ⟨h4o,h6o,h8o⟩

def positiveBase (s : ℝ) : ℝ := (9/10:ℝ)*s^2*Real.exp (-(19/2:ℝ)*s^2)
def negativeBudget (s : ℝ) : ℝ := s^2*Real.exp (-s^2/7)*errorPoly s

private lemma positiveBase_cont : Continuous positiveBase := by unfold positiveBase; fun_prop
private lemma negativeBudget_cont : Continuous negativeBudget := by unfold negativeBudget errorPoly; fun_prop

private lemma positiveBase_integral (a : ℝ) (ha : 1/2 ≤ a) :
    (3/1280:ℝ) ≤ ∫ s in (0:ℝ)..a, positiveBase s := by
  have hpoint (s : ℝ) (hs : s ∈ Icc (0:ℝ) (1/2:ℝ)) :
      (9/160:ℝ)*s^2 ≤ positiveBase s := by
    have hsq := pow_le_pow_left₀ hs.1 hs.2 2
    have h := exp_baseline.trans (Real.exp_le_exp.mpr (by nlinarith only [hsq] :
      -(19/8:ℝ) ≤ -(19/2:ℝ)*s^2))
    unfold positiveBase
    nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (9/10:ℝ)*s^2 by positivity)]
  have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1/2)
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _) (positiveBase_cont.intervalIntegrable _ _) hpoint
  have hpow : (∫ s in (0:ℝ)..(1/2:ℝ), (9/160:ℝ)*s^2) = 3/1280 := by
    let F : ℝ → ℝ := fun s => (3/160:ℝ)*s^3
    have hd : ∀ s ∈ uIcc (0:ℝ) (1/2:ℝ), HasDerivAt F ((9/160:ℝ)*s^2) s := by
      intro s _
      exact ((hasDerivAt_pow 3 s).const_mul (3/160:ℝ)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num [F]
  rw [hpow] at h
  have hrest : 0 ≤ ∫ s in (1/2:ℝ)..a, positiveBase s :=
    intervalIntegral.integral_nonneg ha (fun s _ => by unfold positiveBase; positivity)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (positiveBase_cont.intervalIntegrable (μ := volume) 0 (1/2)) (positiveBase_cont.intervalIntegrable (μ := volume) (1/2) a)
  linarith only [h,hrest,hsplit]

private lemma negativeBudget_integral (a : ℝ) (ha : 0 ≤ a) :
    (∫ s in (0:ℝ)..a, negativeBudget s) ≤ 1/1000 := by
  let A : ℝ := 1536^2/10^12
  let B : ℝ := 154100/10^12
  let C : ℝ := 3100/10^12
  let f : ℕ → ℝ → ℝ := fun n s => s^n*Real.exp (-s^2/7)
  have hf (n : ℕ) : IntegrableOn (f n) (Ioi 0) := by
    dsimp [f]
    have h := gauss_moment_integrable (by norm_num : (0:ℝ) < 1/7) n
    refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
    change s^n*Real.exp (-(1/7:ℝ)*s^2) = s^n*Real.exp (-s^2/7)
    have hexp : Real.exp (-(1/7:ℝ)*s^2) = Real.exp (-s^2/7) := by
      congr 1
      ring
    rw [hexp]
  have he : negativeBudget = fun s => A*f 4 s+B*f 6 s+C*f 8 s := by
    funext s
    dsimp [negativeBudget,errorPoly,A,B,C,f]
    ring
  have h1 := (hf 4).const_mul A
  have h2 := (hf 6).const_mul B
  have h3 := (hf 8).const_mul C
  have hi : IntegrableOn negativeBudget (Ioi 0) := by rw [he]; exact (h1.add h2).add h3
  have hext : (∫ s in (0:ℝ)..a, negativeBudget s) ≤ ∫ s in Ioi (0:ℝ), negativeBudget s := by
    rw [intervalIntegral.integral_of_le ha]
    exact setIntegral_mono_set hi
      (ae_of_all _ (fun s => by unfold negativeBudget errorPoly; positivity))
      (Filter.Eventually.of_forall (fun s hs => hs.1))
  have hadd3 : ∫ s in Ioi (0:ℝ), (A*f 4 s+B*f 6 s)+C*f 8 s =
      (∫ s in Ioi (0:ℝ), A*f 4 s+B*f 6 s)+∫ s in Ioi (0:ℝ), C*f 8 s := by
    simpa only [Pi.add_apply] using integral_add (h1.add h2) h3
  have hadd2 : ∫ s in Ioi (0:ℝ), A*f 4 s+B*f 6 s =
      (∫ s in Ioi (0:ℝ), A*f 4 s)+∫ s in Ioi (0:ℝ), B*f 6 s := by
    simpa only [Pi.add_apply] using integral_add h1 h2
  have heval : (∫ s in Ioi (0:ℝ), negativeBudget s) =
      A*(∫ s in Ioi (0:ℝ), f 4 s)+B*(∫ s in Ioi (0:ℝ), f 6 s)+C*(∫ s in Ioi (0:ℝ), f 8 s) := by
    rw [he]
    change ∫ s in Ioi (0:ℝ), (A*f 4 s+B*f 6 s)+C*f 8 s = _
    rw [hadd3,hadd2,integral_const_mul,integral_const_mul,integral_const_mul]
  obtain ⟨h4,h6,h8⟩ := moments_seventh
  have h4' := mul_le_mul_of_nonneg_left h4 (show 0 ≤ A by norm_num [A])
  have h6' := mul_le_mul_of_nonneg_left h6 (show 0 ≤ B by norm_num [B])
  have h8' := mul_le_mul_of_nonneg_left h8 (show 0 ≤ C by norm_num [C])
  change A*(∫ s in Ioi (0:ℝ), f 4 s) ≤ _ at h4'
  change B*(∫ s in Ioi (0:ℝ), f 6 s) ≤ _ at h6'
  change C*(∫ s in Ioi (0:ℝ), f 8 s) ≤ _ at h8'
  rw [heval] at hext
  have hnum : A*120+B*2100+C*52000 ≤ 1/1000 := by norm_num [A,B,C]
  have hsum := add_le_add (add_le_add h4' h6') h8'
  exact hext.trans (hsum.trans hnum)

def scaledCurve (m k : ℕ) (z s : ℝ) : ℝ :=
  (m:ℝ)*ExactFourier.curve (numB (2*m)) z k (s/Real.sqrt (m:ℝ))

private lemma scaledCurve_cont (m k : ℕ) (z : ℝ) :
    Continuous (scaledCurve m k z) := by
  unfold scaledCurve
  exact continuous_const.mul ((ExactFourier.curve_continuous _ _ _).comp (continuous_id.div_const _))

theorem moderate_low_integral (m k : ℕ) (l : ℝ)
    (hm : (10^12:ℝ) ≤ m)
    (hz : 1/3 ≤ Real.exp (-l)) (hz' : Real.exp (-l) ≤ 8/9)
    (hk : (k:ℝ) = refMean (Nat.log 2 m+1) m (Real.exp (-l)) - 4/(1-Real.exp (-l))) :
    (3/1280-1/1000:ℝ) ≤ ∫ s in (0:ℝ)..(Real.sqrt (m:ℝ)/2), scaledCurve m k (Real.exp (-l)) s := by
  let r := Real.sqrt (m:ℝ)
  let a := r/2
  let z := Real.exp (-l)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r^2=(m:ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
  have ha : (1/2:ℝ) ≤ a := by
    have h := Real.sqrt_le_sqrt (show (1:ℝ) ≤ m by linarith)
    rw [Real.sqrt_one] at h
    dsimp [a,r]; linarith
  have ha0 : 0 ≤ a := by linarith
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) a) :
      positiveBase s-negativeBudget s ≤ scaledCurve m k z s := by
    let t := s/r
    have ht0 : 0 ≤ t := div_nonneg hs.1 hr.le
    have ht1 : t ≤ 1/2 := (div_le_iff₀ hr).2 (by dsimp [a] at hs; linarith only [hs.2])
    have ht : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; linarith
    have hsq : (m:ℝ)*t^2=s^2 := by dsimp [t]; rw [← hr2,div_pow]; field_simp
    let W := (m:ℝ)*(2*(1-Real.cos t))
    have hW0 : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
    have hW1 : W ≤ s^2 := by
      have h := mul_le_mul_of_nonneg_left
        (show 2*(1-Real.cos t) ≤ t^2 by linarith only [Real.one_sub_sq_div_two_le_cos (x:=t)]) (Nat.cast_nonneg m)
      dsimp [W]; linarith only [h,hsq]
    have hW2 : (9/10:ℝ)*s^2 ≤ W := by
      have h := mul_le_mul_of_nonneg_left (cosine_low t ht) (Nat.cast_nonneg m)
      dsimp [W]; nlinarith only [h,hsq]
    have hphase := moderate_phase_lower_scaled m k l s hm hz hz' hk hs.1 hs.2
    change Real.exp (-(19/2:ℝ)*s^2)-Real.exp (-s^2/7)*errorPoly s ≤
      ExactFourier.phase (numB (2*m)) z k t at hphase
    have h1 := mul_le_mul_of_nonneg_left hphase hW0
    have h2 := mul_le_mul_of_nonneg_right hW2 (Real.exp_pos (-(19/2:ℝ)*s^2)).le
    have h3 := mul_le_mul_of_nonneg_right hW1 (show 0 ≤ Real.exp (-s^2/7)*errorPoly s by unfold errorPoly; positivity)
    change _ ≤ (m:ℝ)*(2*(1-Real.cos t)*ExactFourier.phase (numB (2*m)) z k t)
    unfold positiveBase negativeBudget
    rw [(show (m:ℝ)*(2*(1-Real.cos t)*ExactFourier.phase (numB (2*m)) z k t) =
      W*ExactFourier.phase (numB (2*m)) z k t by dsimp [W]; ring)]
    nlinarith only [h1,h2,h3]
  have hh := intervalIntegral.integral_mono_on ha0
    ((positiveBase_cont.sub negativeBudget_cont).intervalIntegrable (μ := volume) 0 a)
    ((scaledCurve_cont m k z).intervalIntegrable (μ := volume) 0 a) hp
  simp only [Pi.sub_apply] at hh
  rw [intervalIntegral.integral_sub (positiveBase_cont.intervalIntegrable (μ := volume) 0 a)
    (negativeBudget_cont.intervalIntegrable (μ := volume) 0 a)] at hh
  have hpos := positiveBase_integral a ha
  have hneg := negativeBudget_integral a ha0
  change _ ≤ ∫ s in (0:ℝ)..a, scaledCurve m k z s
  linarith only [hh,hpos,hneg]

/-- The uncut literal root estimate handles the entire upper half arc,
including the parity-sensitive point pi. -/
theorem moderate_high_phase (m k : ℕ) (z theta : ℝ)
    (hm : (10^12:ℝ) ≤ m) (hz : 1/3 ≤ z) (hz1 : z ≤ 1)
    (ht : 1/2 ≤ theta) (htp : theta ≤ Real.pi) :
    |ExactFourier.phase (numB (2*m)) z k theta| ≤ Real.exp (-(m:ℝ)/32) := by
  let d := Nat.log 2 m
  let t : ℂ := centeredPoint z theta
  have hd : m < 2^(d+1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hz0 : 0 < z := by linarith
  have hn : ‖t‖ = z := by
    unfold t centeredPoint
    rw [norm_mul,Complex.norm_of_nonneg hz0.le,Complex.norm_exp_ofReal_mul_I,mul_one]
  have hre : t.re = z*Real.cos theta := by
    unfold t centeredPoint
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hc := UncutRootDamping.upper_arc_cos theta ht htp
  have hM : (2/9:ℝ)*z ≤ 2*(z-t.re) := by
    rw [hre]; nlinarith only [mul_le_mul_of_nonneg_left hc hz0.le]
  have hv : (3/16:ℝ) ≤ UncutRootDamping.unitVariance z := by
    have h := moderate_v0 z hz hz1
    rw [logistic_variance z hz0.le] at h
    exact h
  have hmv := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg m)
  have h36 : 36 ≤ (m:ℝ)*UncutRootDamping.unitVariance z := by linarith only [hm,hmv]
  have hnorm := UncutRootDamping.family_uncut_exp d m 0 0 (Nat.zero_le _) (by norm_num)
    (by norm_num) t z (2/9) hn (by norm_num) (by norm_num) hM h36
  rw [SourceFourierTail.family_source,LiteralDyadicPaths.paths_eq_numB (d+1) m hd] at hnorm
  have hmass_eq : ExactFourier.mass (numB (2*m)) z = LiteralDyadicPaths.evalR z (numB (2*m)) := by
    unfold ExactFourier.mass LiteralDyadicPaths.evalR
    rfl
  have hmass_pos : 0 < ExactFourier.mass (numB (2*m)) z := by
    have hP : prefixNumerator m m = numB (2*m) := by rw [prefixNumerator,tailFactor_self,one_mul]
    rw [source_mass_eq,← hP]
    exact mass_prefix_positive m m le_rfl z hz0.le
  have hR : 0 < LiteralDyadicPaths.evalR z (numB (2*m)) := by rw [← hmass_eq]; exact hmass_pos
  have hexp : Real.exp (-(15/16:ℝ)*(m:ℝ)*UncutRootDamping.unitVariance z*(2/9)) ≤
      Real.exp (-(m:ℝ)/32) := by
    apply Real.exp_le_exp.mpr
    linarith only [hmv,show 0 ≤ (m:ℝ) by positivity]
  have hnorm' : ‖SourceFourierTail.evalC t (numB (2*m))‖ ≤
      Real.exp (-(m:ℝ)/32)*LiteralDyadicPaths.evalR z (numB (2*m)) :=
    hnorm.trans (mul_le_mul_of_nonneg_right hexp hR.le)
  rw [ExactFourier.phase_eval]
  have hceval_eq : (numB (2*m)).eval₂ (Int.castRingHom ℂ)
      ((z:ℂ)*Complex.exp ((theta:ℂ)*Complex.I)) = SourceFourierTail.evalC t (numB (2*m)) := rfl
  rw [hceval_eq,hmass_eq]
  have hnc : ‖Complex.exp (-(k:ℂ)*(theta:ℂ)*Complex.I)‖ = 1 := by
    rw [show -(k:ℂ)*(theta:ℂ)*Complex.I = ((-(k:ℝ)*theta:ℝ):ℂ)*Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  calc
    _ ≤ ‖((LiteralDyadicPaths.evalR z (numB (2*m)):ℂ)⁻¹*
        Complex.exp (-(k:ℂ)*(theta:ℂ)*Complex.I))*SourceFourierTail.evalC t (numB (2*m))‖ :=
      Complex.abs_re_le_norm _
    _ = ‖SourceFourierTail.evalC t (numB (2*m))‖ / LiteralDyadicPaths.evalR z (numB (2*m)) := by
      rw [norm_mul,norm_mul,norm_inv,hnc,mul_one,Complex.norm_of_nonneg hR.le,inv_mul_eq_div]
    _ ≤ _ := (div_le_iff₀ hR).2 hnorm'

private lemma high_volume (m : ℝ) (hm : 10^12 ≤ m) :
    16*m^2*Real.exp (-m/32) ≤ 1/1000 := by
  have hsum := Real.sum_le_exp_of_nonneg (x:=m/32) (by positivity) 5
  have hterm : (m/32)^4/(Nat.factorial 4:ℝ) ≤
      ∑ i ∈ range 5, (m/32)^i/(Nat.factorial i:ℝ) :=
    Finset.single_le_sum (f:=fun i => (m/32)^i/(Nat.factorial i:ℝ)) (fun i _ => by positivity) (by simp)
  have hfact : (Nat.factorial 4:ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfact] at hterm
  have hsq : (10^12:ℝ)^2 ≤ m^2 := pow_le_pow_left₀ (by norm_num) hm 2
  have hcoef : 16000*m^2 ≤ (m/32)^4/24 := by
    have h0 : (16000:ℝ)*24*32^4 ≤ m^2 := by linarith only [hsq]
    have h := mul_le_mul_of_nonneg_right h0 (sq_nonneg m)
    nlinarith only [h]
  have he : 16000*m^2 ≤ Real.exp (m/32) := hcoef.trans (hterm.trans hsum)
  have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos (-m/32)).le
  rw [show -m/32=-(m/32) by ring,← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
  have hrw : Real.exp (-(m/32)) = Real.exp (-m/32) := by
    congr 1
    ring
  rw [hrw] at hh
  have hmul := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 1/1000)
  have hleft : (1/1000:ℝ)*(16000*m^2*Real.exp (-m/32)) =
      16*m^2*Real.exp (-m/32) := by ring
  have hright : (1/1000:ℝ)*1 = 1/1000 := by ring
  rw [hleft,hright] at hmul
  exact hmul

theorem moderate_high_integral (m k : ℕ) (z : ℝ)
    (hm : (10^12:ℝ) ≤ m) (hz : 1/3 ≤ z) (hz1 : z ≤ 1) :
    -(1/1000:ℝ) ≤
      ∫ s in (Real.sqrt (m:ℝ)/2)..(Real.sqrt (m:ℝ)*Real.pi), scaledCurve m k z s := by
  let r := Real.sqrt (m:ℝ)
  let a := r/2
  let b := r*Real.pi
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hab : a ≤ b := by
    dsimp [a,b]
    have h := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ Real.pi by linarith [Real.two_le_pi]) hr.le
    linarith only [h]
  have hp (s : ℝ) (hs : s ∈ Icc a b) :
      -(4*(m:ℝ)*Real.exp (-(m:ℝ)/32)) ≤ scaledCurve m k z s := by
    let t := s/r
    have ht : 1/2 ≤ t := (le_div_iff₀ hr).2 (by dsimp [a] at hs; linarith only [hs.1])
    have htp : t ≤ Real.pi := (div_le_iff₀ hr).2 (by simpa [b,mul_comm] using hs.2)
    have hh := moderate_high_phase m k z t hm hz hz1 ht htp
    let W := (m:ℝ)*(2*(1-Real.cos t))
    have hW0 : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
    have hW1 : W ≤ 4*(m:ℝ) := by
      have h := mul_le_mul_of_nonneg_left (show 2*(1-Real.cos t) ≤ 4 by linarith [Real.neg_one_le_cos t]) (Nat.cast_nonneg m)
      dsimp [W]
      rw [mul_comm (4:ℝ) (m:ℝ)]
      exact h
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hh).1 hW0
    have h2 := mul_le_mul_of_nonneg_right hW1 (Real.exp_pos (-(m:ℝ)/32)).le
    change _ ≤ (m:ℝ)*(2*(1-Real.cos t)*ExactFourier.phase (numB (2*m)) z k t)
    rw [(show (m:ℝ)*(2*(1-Real.cos t)*ExactFourier.phase (numB (2*m)) z k t) =
      W*ExactFourier.phase (numB (2*m)) z k t by dsimp [W]; ring)]
    linarith only [h1,h2]
  have hi := intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable (μ := volume) a b)
    ((scaledCurve_cont m k z).intervalIntegrable (μ := volume) a b) hp
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  have hlen : b-a ≤ 4*r := by
    dsimp [a,b]
    have h := mul_le_mul_of_nonneg_left Real.pi_lt_four.le hr.le
    rw [mul_comm r 4] at h
    have hrhalf : 0 ≤ r/2 := by positivity
    linarith only [h,hrhalf]
  have hrm : r ≤ (m:ℝ) := by
    have h := Real.sqrt_le_sqrt (show (m:ℝ) ≤ (m:ℝ)^2 by
      nlinarith only [mul_nonneg (Nat.cast_nonneg m) (show 0 ≤ (m:ℝ)-1 by linarith)])
    rw [Real.sqrt_sq (Nat.cast_nonneg m)] at h
    exact h
  have hlen' : b-a ≤ 4*(m:ℝ) := by linarith only [hlen,hrm]
  have hpay := mul_le_mul_of_nonneg_right hlen' (show 0 ≤ 4*(m:ℝ)*Real.exp (-(m:ℝ)/32) by positivity)
  have hv := high_volume (m:ℝ) hm
  change _ ≤ ∫ s in a..b, scaledCurve m k z s
  linarith only [hi,hpay,hv]

/-- Signed full scaled curvature strictly positive throughout the explicit
unbounded moderate-tilt domain, with no interval acceptance premise. -/
theorem moderate_full_integral (m k : ℕ) (l : ℝ)
    (hm : (10^12:ℝ) ≤ m)
    (hz : 1/3 ≤ Real.exp (-l)) (hz' : Real.exp (-l) ≤ 8/9)
    (hk : (k:ℝ) = refMean (Nat.log 2 m+1) m (Real.exp (-l)) - 4/(1-Real.exp (-l))) :
    (1/10000:ℝ) ≤ ∫ s in (0:ℝ)..(Real.sqrt (m:ℝ)*Real.pi), scaledCurve m k (Real.exp (-l)) s := by
  let r := Real.sqrt (m:ℝ)
  let z := Real.exp (-l)
  have h1 := moderate_low_integral m k l hm hz hz' hk
  have h2 := moderate_high_integral m k z hm hz (by linarith only [hz'])
  have hi := scaledCurve_cont m k z
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (μ := volume) 0 (r/2)) (hi.intervalIntegrable (μ := volume) (r/2) (r*Real.pi))
  change _ ≤ ∫ s in (0:ℝ)..(r*Real.pi), scaledCurve m k z s
  linarith only [h1,h2,he]

/-- Direct coefficient endpoint at the actual shifted saddle, not a
conditional curvature lemma. -/
theorem moderate_lc_analytic (m k : ℕ) (l : ℝ)
    (hm : (10^12:ℝ) ≤ m)
    (hz : 1/3 ≤ Real.exp (-l)) (hz' : Real.exp (-l) ≤ 8/9)
    (hk1 : 1 ≤ k)
    (hk : (k:ℝ) = refMean (Nat.log 2 m+1) m (Real.exp (-l)) - 4/(1-Real.exp (-l))) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) ≤ (numB (2*m)).coeff k^2 := by
  let r := Real.sqrt (m:ℝ)
  let z := Real.exp (-l)
  let f := ExactFourier.curve (numB (2*m)) z k
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hh := moderate_full_integral m k l hm hz hz' hk
  change (1/10000:ℝ) ≤ ∫ s in (0:ℝ)..(r*Real.pi), (m:ℝ)*f (s/r) at hh
  rw [intervalIntegral.integral_const_mul] at hh
  have hsign : 0 ≤ ∫ s in (0:ℝ)..(r*Real.pi), f (s/r) :=
    nonneg_of_mul_nonneg_right (show 0 ≤ (m:ℝ)*(∫ s in (0:ℝ)..(r*Real.pi), f (s/r)) by linarith)
      (by linarith : 0 < (m:ℝ))
  have hcomp := intervalIntegral.mul_integral_comp_mul_left (f:=f) (a:=0) (b:=r*Real.pi) (1/r)
  rw [mul_zero,show (1/r)*(r*Real.pi)=Real.pi by field_simp] at hcomp
  have he : (∫ s in (0:ℝ)..(r*Real.pi), f ((1/r)*s)) =
      ∫ s in (0:ℝ)..(r*Real.pi), f (s/r) := by
    apply intervalIntegral.integral_congr
    intro s _
    exact congrArg f (by ring)
  rw [he] at hcomp
  have hpos : 0 ≤ ∫ t in (0:ℝ)..Real.pi, f t := by
    rw [← hcomp]
    exact mul_nonneg (by positivity) hsign
  apply source_lc_of_joint_integral (Nat.log 2 m+1) m (Nat.lt_pow_succ_log_self (by norm_num) m)
    z (Real.exp_pos _) k hk1
  simp_rw [jointPhase_eq (Nat.log 2 m+1) m (Nat.lt_pow_succ_log_self (by norm_num) m) z (Real.exp_pos _).le k]
  exact hpos

end
end Swarm.BBFM7.ModerateJensen
#print axioms Swarm.BBFM7.ModerateJensen.moderate_full_integral
#print axioms Swarm.BBFM7.ModerateJensen.moderate_lc_analytic
