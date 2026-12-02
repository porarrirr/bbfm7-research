import Swarm.Contributions.BBFM7ModerateMeshFreeHigh

/-! Certificate-free signed Fourier integral for the unbounded moderate
domain. No directed cell data, carry DP, or previously assumed curvature
margin is used. The positive contribution comes from an exponential
tangent averaged on the actual joint law. -/
open Polynomial Finset BinaryResearch MeasureTheory Set
open scoped BigOperators Interval
namespace Swarm.BBFM7.ModerateMeshFree
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath OuterFourierDamping
noncomputable section
set_option maxHeartbeats 2000000

def positiveCurve (M theta : ℝ) : ℝ :=
  (9/10)*theta^2*Real.exp (-10*M*theta^2)

def errorCurve (M theta : ℝ) : ℝ :=
  Real.exp (-M*theta^2/8) *
    (M*theta^4/500000+327*M*theta^6+
      2178*M^2*theta^8+(66/500)*M*Real.sqrt M*theta^6)

lemma sqrt_row (M : ℝ) (hM : 10^12 ≤ M) : 10^6 ≤ Real.sqrt M := by
  have h0 : 0 ≤ M := by linarith
  have hs := Real.sq_sqrt h0
  by_contra! h
  have hh := mul_pos (sub_pos.mpr h)
    (show 0 < 10^6+Real.sqrt M by positivity)
  nlinarith only [hh,hs,hM]

lemma scale_integral (M a : ℝ) (hM : 0 < M) (F g : ℝ → ℝ)
    (he : ∀ theta, M*F theta = g (Real.sqrt M*theta)) :
    M*Real.sqrt M*(∫ theta in (0:ℝ)..a,F theta) =
      ∫ s in (0:ℝ)..(Real.sqrt M*a),g s := by
  have hR := Real.sqrt_pos.mpr hM
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := a)
    (c := Real.sqrt M) g
  simp only [mul_zero] at hcomp
  have hinv : (∫ s in (0:ℝ)..(Real.sqrt M*a),g s) =
      Real.sqrt M*(∫ theta in (0:ℝ)..a,g (Real.sqrt M*theta)) := by
    rw [hcomp hR.ne',smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
  rw [hinv,mul_comm M (Real.sqrt M),mul_assoc,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro theta _
  exact he theta

lemma positive_integral (M : ℝ) (hM : 10^12 ≤ M) :
    (9/5120:ℝ) ≤ M*Real.sqrt M*
      (∫ theta in (0:ℝ)..(1/8:ℝ),positiveCurve M theta) := by
  have hm : 0 < M := by linarith
  let g : ℝ → ℝ := fun s => (9/10)*s^2*Real.exp (-10*s^2)
  have hscale := scale_integral M (1/8) hm (positiveCurve M) g (by
    intro theta
    have hs : (Real.sqrt M*theta)^2=M*theta^2 := by
      rw [mul_pow,Real.sq_sqrt hm.le]
    dsimp [positiveCurve,g]
    rw [hs]
    ring)
  rw [hscale]
  have hs := sqrt_row M hM
  have ha : (1/4:ℝ) ≤ Real.sqrt M*(1/8) := by linarith
  have hgc : Continuous g := by dsimp [g]; fun_prop
  have hp : ∀ s ∈ Icc (0:ℝ) (1/4:ℝ), (27/80:ℝ)*s^2 ≤ g s := by
    intro s h
    have hs2 : s^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀ h.1 h.2 2
    have hexp : (3/8:ℝ) ≤ Real.exp (-10*s^2) := by
      linarith only [Real.add_one_le_exp (-10*s^2),hs2]
    have h := mul_le_mul_of_nonneg_left hexp (show 0 ≤ (9/10:ℝ)*s^2 by positivity)
    dsimp [g]
    linarith only [h]
  have hlow := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 1/4 by norm_num)
    (Continuous.intervalIntegrable (μ:=volume) (show Continuous (fun s : ℝ => (27/80:ℝ)*s^2) by fun_prop) _ _)
    (hgc.intervalIntegrable (μ:=volume) _ _) hp
  rw [intervalIntegral.integral_const_mul,integral_pow] at hlow
  norm_num at hlow
  have htail : 0 ≤ ∫ s in (1/4:ℝ)..(Real.sqrt M*(1/8)),g s :=
    intervalIntegral.integral_nonneg ha (fun s _ => by dsimp [g]; positivity)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hgc.intervalIntegrable (μ:=volume) (0:ℝ) (1/4)) (hgc.intervalIntegrable (μ:=volume) (1/4) (Real.sqrt M*(1/8)))
  linarith only [hlow,htail,hsplit]

lemma eighth_moments :
    (∫ s in Ioi (0:ℝ),s^4*Real.exp (-(1/8:ℝ)*s^2)) ≤ 144 ∧
    (∫ s in Ioi (0:ℝ),s^6*Real.exp (-(1/8:ℝ)*s^2)) ≤ 2880 ∧
    (∫ s in Ioi (0:ℝ),s^8*Real.exp (-(1/8:ℝ)*s^2)) ≤ 80640 := by
  have hd : (0:ℝ) < 1/8 := by norm_num
  have h0 := gauss_moment_0 (d := (1/8:ℝ))
  have h2 := gauss_moment_step hd 0
  have h4 := gauss_moment_step hd 2
  have h6 := gauss_moment_step hd 4
  have h8 := gauss_moment_step hd 6
  have hpi : Real.pi/(1/8:ℝ) ≤ 6^2 := by linarith [Real.pi_lt_four]
  have hs := Real.sqrt_le_sqrt hpi
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 6)] at hs
  norm_num at h2 h4 h6 h8
  simp only [← neg_mul] at h0 h2 h4 h6 h8 ⊢
  norm_num at h0
  have hsqrt : Real.sqrt Real.pi*Real.sqrt 8 = Real.sqrt (Real.pi/(1/8:ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have hI : (∫ s in Ioi (0:ℝ),Real.exp (-((1/8:ℝ)*s^2))) ≤ 3 := by
    rw [h0,hsqrt]
    linarith only [hs]
  constructor
  · rw [h4,h2]
    norm_num
    linarith only [hI]
  constructor
  · rw [h6,h4,h2]
    norm_num
    linarith only [hI]
  · rw [h8,h6,h4,h2]
    norm_num
    linarith only [hI]

/-- Integral comparison with a single analytic Gaussian majorant.
The constants are rational and uniform over the full row half-line. -/
lemma error_integral (M : ℝ) (hM : 10^12 ≤ M) :
    M*Real.sqrt M*(∫ theta in (0:ℝ)..(1/8:ℝ),errorCurve M theta) ≤
      85/100000 := by
  have hm : 0 < M := by linarith
  let R := Real.sqrt M
  have hR : 0 < R := Real.sqrt_pos.mpr hm
  have hRsq : R^2=M := Real.sq_sqrt hm.le
  let C4 : ℝ := 1/500000
  let C6 : ℝ := 327/M+66/(500*R)
  let C8 : ℝ := 2178/M
  let g : ℝ → ℝ := fun s =>
    C4*(s^4*Real.exp (-(1/8:ℝ)*s^2))+
    C6*(s^6*Real.exp (-(1/8:ℝ)*s^2))+
    C8*(s^8*Real.exp (-(1/8:ℝ)*s^2))
  have hscale := scale_integral M (1/8) hm (errorCurve M) g (by
    intro theta
    have h2 : (R*theta)^2=M*theta^2 := by rw [mul_pow,hRsq]
    have h4 : (R*theta)^4=M^2*theta^4 := by
      rw [show (4:ℕ)=2*2 by norm_num,pow_mul,h2,mul_pow,← pow_mul]
    have h6 : (R*theta)^6=M^3*theta^6 := by
      rw [show (6:ℕ)=2*3 by norm_num,pow_mul,h2,mul_pow,← pow_mul]
    have h8 : (R*theta)^8=M^4*theta^8 := by
      rw [show (8:ℕ)=2*4 by norm_num,pow_mul,h2,mul_pow,← pow_mul]
    change M*errorCurve M theta=g (R*theta)
    dsimp [errorCurve,g,C4,C6,C8]
    rw [h2,h4,h6,h8]
    have hExp : Real.exp (-(1/8:ℝ)*(M*theta^2))=Real.exp (-M*theta^2/8) := by congr 1; ring
    rw [hExp]
    field_simp [hm.ne',hR.ne']
    ring_nf
    rw [← hRsq,Real.sqrt_sq hR.le]
    ring_nf)
  rw [hscale]
  have h4 : IntegrableOn (fun s : ℝ => C4*(s^4*Real.exp (-(1/8:ℝ)*s^2))) (Ioi 0) :=
    (gauss_moment_integrable (by norm_num : (0:ℝ)<1/8) 4).const_mul C4
  have h6 : IntegrableOn (fun s : ℝ => C6*(s^6*Real.exp (-(1/8:ℝ)*s^2))) (Ioi 0) :=
    (gauss_moment_integrable (by norm_num : (0:ℝ)<1/8) 6).const_mul C6
  have h8 : IntegrableOn (fun s : ℝ => C8*(s^8*Real.exp (-(1/8:ℝ)*s^2))) (Ioi 0) :=
    (gauss_moment_integrable (by norm_num : (0:ℝ)<1/8) 8).const_mul C8
  have hg : IntegrableOn g (Ioi 0) := (h4.add h6).add h8
  have hc4 : 0 ≤ C4 := by dsimp [C4]; norm_num
  have hc6 : 0 ≤ C6 := by dsimp [C6]; positivity
  have hc8 : 0 ≤ C8 := by dsimp [C8]; positivity
  have ha : 0 ≤ Real.sqrt M*(1/8) := by positivity
  have hext : (∫ s in (0:ℝ)..(Real.sqrt M*(1/8)),g s) ≤ ∫ s in Ioi (0:ℝ),g s := by
    rw [intervalIntegral.integral_of_le ha]
    exact setIntegral_mono_set hg
      (ae_of_all _ (fun s => by dsimp [g]; positivity))
      (Filter.Eventually.of_forall (fun s hs => hs.1))
  have hrew : (∫ s in Ioi (0:ℝ),g s) =
      C4*(∫ s in Ioi (0:ℝ),s^4*Real.exp (-(1/8:ℝ)*s^2))+
      C6*(∫ s in Ioi (0:ℝ),s^6*Real.exp (-(1/8:ℝ)*s^2))+
      C8*(∫ s in Ioi (0:ℝ),s^8*Real.exp (-(1/8:ℝ)*s^2)) := by
    dsimp [g]
    have h67 : IntegrableOn (fun s : ℝ =>
        C6*(s^6*Real.exp (-(1/8:ℝ)*s^2)) +
        C8*(s^8*Real.exp (-(1/8:ℝ)*s^2))) (Ioi 0) := h6.add h8
    have hassoc : (∫ s in Ioi (0:ℝ),
        C4*(s^4*Real.exp (-(1/8:ℝ)*s^2)) +
          C6*(s^6*Real.exp (-(1/8:ℝ)*s^2)) +
          C8*(s^8*Real.exp (-(1/8:ℝ)*s^2))) =
      ∫ s in Ioi (0:ℝ),
        C4*(s^4*Real.exp (-(1/8:ℝ)*s^2)) +
          (C6*(s^6*Real.exp (-(1/8:ℝ)*s^2)) +
            C8*(s^8*Real.exp (-(1/8:ℝ)*s^2))) := by
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall (fun s => add_assoc _ _ _)
    rw [hassoc,integral_add h4 h67,integral_add h6 h8,
      integral_const_mul,integral_const_mul,integral_const_mul]
    ring
  rw [hrew] at hext
  obtain ⟨hm4,hm6,hm8⟩ := eighth_moments
  have hbound := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm4 hc4)
    (mul_le_mul_of_nonneg_left hm6 hc6)) (mul_le_mul_of_nonneg_left hm8 hc8)
  have hM1 : 1/M ≤ 1/(10^12:ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hM
  have hR1 : 1/R ≤ 1/(10^6:ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (sqrt_row M hM)
  have hc6' : C6 ≤ 327/(10^12:ℝ)+66/(500*10^6) := by
    dsimp [C6]
    have h1 := mul_le_mul_of_nonneg_left hM1 (by norm_num : (0:ℝ) ≤ 327)
    have h2 := mul_le_mul_of_nonneg_left hR1 (by norm_num : (0:ℝ) ≤ 66/500)
    linarith only [h1,h2,show 327/M=327*(1/M) by ring,
      show 66/(500*R)=(66/500)*(1/R) by ring]
  have hc8' : C8 ≤ 2178/(10^12:ℝ) := by
    dsimp [C8]
    have h := mul_le_mul_of_nonneg_left hM1 (by norm_num : (0:ℝ) ≤ 2178)
    linarith only [h,show 2178/M=2178*(1/M) by ring]
  have hnum : C4*144+C6*2880+C8*80640 ≤ (85/100000:ℝ) := by
    dsimp [C4]
    linarith only [hc6',hc8']
  exact hext.trans (hbound.trans hnum)

/-- The exterior volume payment is uniform, without sampling row counts. -/
lemma high_volume_small (M : ℝ) (hM : 10^12 ≤ M) :
    64*M*Real.sqrt M*Real.exp (-M/1024) ≤ 1/10000000 := by
  have hm : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hs := Real.sq_sqrt hm.le
  have hR : Real.sqrt M ≤ M := by
    by_contra! h
    have hmul := mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt M+M by positivity)
    have hM2 := mul_nonneg (sub_nonneg.mpr hM1) hm.le
    nlinarith only [hmul,hs,hM2]
  let x := M/1024
  have hx : 0 < x := by dsimp [x]; positivity
  have he := Real.sum_le_exp_of_nonneg (x := x) hx.le 5
  have hsingle : x^4/(24:ℝ) ≤ ∑ i ∈ range 5,x^i/(Nat.factorial i:ℝ) := by
    have h := Finset.single_le_sum
      (f := fun i => x^i/(Nat.factorial i:ℝ)) (fun i (_ : i ∈ range 5) => by positivity)
      (show 4 ∈ range 5 by decide)
    norm_num [Nat.factorial] at h
    exact h
  have hInv := inv_anti₀ (show 0 < x^4/(24:ℝ) by positivity) (hsingle.trans he)
  rw [inv_div,← Real.exp_neg] at hInv
  have hExp : Real.exp (-M/1024) ≤ (24:ℝ)/(M/1024)^4 := by
    simpa [x,neg_div] using hInv
  have hMR := mul_le_mul_of_nonneg_left hR (show 0 ≤ 64*M by positivity)
  calc
    _ ≤ (64*M*M)*Real.exp (-M/1024) :=
      mul_le_mul_of_nonneg_right hMR (Real.exp_nonneg _)
    _ ≤ (64*M*M)*(24/(M/1024)^4) := mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = (64*24*1024^4:ℝ)/M^2 := by field_simp [hm.ne']
    _ ≤ _ := by
      apply (div_le_iff₀ (sq_pos_of_pos hm)).2
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^12) hM 2
      norm_num at hsq ⊢
      linarith only [hsq]

/-- Full signed source Fourier curvature, without finite-cell premises.
The row cutoff and the saddle/domain are the only restrictions. -/
theorem actual_moderate_curvature (m k : ℕ) (lam S : ℝ)
    (hm : 10^12 ≤ m) (hl : 1/9 ≤ lam) (hu : lam ≤ 2)
    (hz : 1/3 ≤ Real.exp (-lam)) (hS0 : 0 ≤ S) (hS : S ≤ 36)
    (hk : (k:ℝ) = refMean (Nat.log 2 m+1) m (Real.exp (-lam))-S) :
    0 < ∫ theta in (0:ℝ)..Real.pi,2*(1-Real.cos theta)*
      jointPhase (Nat.log 2 m+1) m (Real.exp (-lam)) k theta := by
  let d := Nat.log 2 m
  let z := Real.exp (-lam)
  let M : ℝ := m
  let F : ℝ → ℝ := fun theta => 2*(1-Real.cos theta)*jointPhase (d+1) m z k theta
  have hm' : (10^12:ℝ) ≤ M := by
    dsimp [M]
    exact_mod_cast hm
  have hm0 : 0 < M := by linarith
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hd : m < 2^(d+1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hcont : Continuous F := by
    have he : F = ExactFourier.curve (numB (2*m)) z k := by
      funext theta
      dsimp [F,ExactFourier.curve]
      rw [jointPhase_eq _ _ hd z hz0.le k]
    rw [he]
    exact ExactFourier.curve_continuous _ _ _
  have hpw : ∀ theta ∈ Icc (0:ℝ) (1/8:ℝ),
      positiveCurve M theta-errorCurve M theta ≤ F theta := by
    intro theta h
    have hlo := actual_low_phase m k lam theta S hm hl hu hz h.1 h.2 hS0 hS hk
    have hq0 : 0 ≤ 2*(1-Real.cos theta) := by linarith [Real.cos_le_one theta]
    have hqu : 2*(1-Real.cos theta) ≤ theta^2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := theta)]
    have hql : (9/10:ℝ)*theta^2 ≤ 2*(1-Real.cos theta) := by
      have hh := cosine_low theta (by rw [abs_of_nonneg h.1]; linarith [h.2])
      linarith only [hh]
    have he : 0 ≤ Real.exp (-M*theta^2/8)*
        (M*theta^2/500000+327*M*theta^4+2178*M^2*theta^6+
          (66/500)*M*Real.sqrt M*theta^4) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlo hq0
    have hpos := mul_le_mul_of_nonneg_right hql (Real.exp_nonneg (-10*M*theta^2))
    have herr := mul_le_mul_of_nonneg_right hqu he
    dsimp [positiveCurve,errorCurve,F,M,z,d] at *
    nlinarith only [hmul,hpos,herr]
  have hpcont : Continuous (positiveCurve M) := by unfold positiveCurve; fun_prop
  have hecont : Continuous (errorCurve M) := by unfold errorCurve; fun_prop
  have hint := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 1/8 by norm_num)
    ((hpcont.sub hecont).intervalIntegrable (μ:=volume) _ _) (hcont.intervalIntegrable (μ:=volume) _ _) hpw
  simp only [Pi.sub_apply] at hint
  rw [intervalIntegral.integral_sub (hpcont.intervalIntegrable (μ:=volume) _ _) (hecont.intervalIntegrable (μ:=volume) _ _)] at hint
  have hscale : 0 < M*Real.sqrt M := by positivity
  have hlow := mul_le_mul_of_nonneg_left hint hscale.le
  rw [mul_sub] at hlow
  have hP := positive_integral M hm'
  have hE := error_integral M hm'
  have hapi : (1/8:ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hh : ∀ theta ∈ Icc (1/8:ℝ) Real.pi,
      -(16*Real.exp (-M/1024)) ≤ F theta := by
    intro theta h
    have hph := (abs_le.mp (actual_high_phase d m k z theta hz hz1 h.1 h.2)).1
    have hq0 : 0 ≤ 2*(1-Real.cos theta) := by linarith [Real.cos_le_one theta]
    have hq4 : 2*(1-Real.cos theta) ≤ 4 := by linarith [Real.neg_one_le_cos theta]
    have h := mul_le_mul_of_nonneg_left hph hq0
    have hp := mul_le_mul_of_nonneg_right hq4 (show 0 ≤ 4*Real.exp (-M/1024) by positivity)
    dsimp [F,M] at *
    nlinarith only [h,hp]
  have hhi := intervalIntegral.integral_mono_on hapi
    ((continuous_const : Continuous (fun _ : ℝ => -(16*Real.exp (-M/1024)))).intervalIntegrable (μ:=volume) _ _)
    (hcont.intervalIntegrable (μ:=volume) _ _) hh
  rw [intervalIntegral.integral_const,smul_eq_mul] at hhi
  have hhi' : -(64*Real.exp (-M/1024)) ≤ ∫ theta in (1/8:ℝ)..Real.pi,F theta := by
    have hpi := mul_le_mul_of_nonneg_right (show Real.pi-1/8 ≤ 4 by linarith [Real.pi_lt_four])
      (show 0 ≤ 16*Real.exp (-M/1024) by positivity)
    linarith only [hhi,hpi]
  have hhscale := mul_le_mul_of_nonneg_left hhi' hscale.le
  have hvol := high_volume_small M hm'
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ:=volume) (0:ℝ) (1/8)) (hcont.intervalIntegrable (μ:=volume) (1/8) Real.pi)
  have hscaled : 0 < M*Real.sqrt M*(∫ theta in (0:ℝ)..Real.pi,F theta) := by
    rw [← hsplit,mul_add]
    nlinarith only [hlow,hP,hE,hhscale,hvol]
  exact pos_of_mul_pos_right hscaled hscale.le

theorem actual_moderate_lc (m k : ℕ) (lam S : ℝ)
    (hm : 10^12 ≤ m) (hk1 : 1 ≤ k) (hl : 1/9 ≤ lam) (hu : lam ≤ 2)
    (hz : 1/3 ≤ Real.exp (-lam)) (hS0 : 0 ≤ S) (hS : S ≤ 36)
    (hk : (k:ℝ) = refMean (Nat.log 2 m+1) m (Real.exp (-lam))-S) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) ≤
      (numB (2*m)).coeff k^2 := by
  exact source_lc_of_joint_integral (Nat.log 2 m+1) m
    (Nat.lt_pow_succ_log_self (by norm_num) m) (Real.exp (-lam)) (Real.exp_pos _) k hk1
    (actual_moderate_curvature m k lam S hm hl hu hz hS0 hS hk).le

/-- Literal moderate saddle used in the three-domain coverage route. -/
theorem actual_moderate_lc_shift4 (m k : ℕ) (z : ℝ)
    (hm : 10^12 ≤ m) (hk1 : 1 ≤ k) (hz : 1/3 ≤ z) (hz1 : z ≤ 8/9)
    (hk : (k:ℝ) = refMean (Nat.log 2 m+1) m z-4/(1-z)) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) ≤
      (numB (2*m)).coeff k^2 := by
  have hz0 : 0 < z := by linarith
  let lam := -Real.log z
  let S := 4/(1-z)
  have he : Real.exp (-lam)=z := by dsimp [lam]; rw [neg_neg,Real.exp_log hz0]
  have hl : 1/9 ≤ lam := by dsimp [lam]; linarith [Real.log_le_sub_one_of_pos hz0]
  have h2 : Real.exp (-2:ℝ) ≤ z := by
    have hex : (3:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hex).trans (by norm_num at hz ⊢; exact hz)
  have hu : lam ≤ 2 := by
    have hh := Real.log_le_log (Real.exp_pos (-2)) h2
    rw [Real.log_exp] at hh
    dsimp [lam]; linarith
  have hS0 : 0 ≤ S := by
    dsimp [S]
    exact div_nonneg (by norm_num) (by linarith : 0 ≤ 1-z)
  have hS : S ≤ 36 := by
    dsimp [S]
    apply (div_le_iff₀ (by linarith : 0 < 1-z)).2
    linarith
  apply actual_moderate_lc m k lam S hm hk1 hl hu
  · rw [he]; exact hz
  · exact hS0
  · exact hS
  · rw [he]; exact hk

#print axioms actual_moderate_curvature
#print axioms actual_moderate_lc
#print axioms actual_moderate_lc_shift4
end
end Swarm.BBFM7.ModerateMeshFree
