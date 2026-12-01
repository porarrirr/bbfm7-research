import Swarm.Contributions.BBFM7OuterFourierDamping
import Swarm.Contributions.BBFM7UncutRootDamping

/-! Direct normalized absolute high-arc payment on the literal numerator.
No exceptional-path mass or finite parameter-box certificate is required. -/
open Polynomial Finset BinaryResearch MeasureTheory Set
open scoped BigOperators Interval
open Swarm.BBFM7.LiteralDyadicPaths Swarm.BBFM7.SourceFourierTail
open Swarm.BBFM7.UncutRootDamping Swarm.BBFM7.ReferenceVariance

namespace Swarm.BBFM7.OuterScaledTail
noncomputable section

private lemma cos_one_upper : Real.cos 1 ≤ 11/20 := by
  have hs := Real.sin_ge_sub_cube (show 0 ≤ (1:ℝ)/2 by norm_num)
  have hs' : (23/48:ℝ) ≤ Real.sin (1/2) := by norm_num at hs ⊢; linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ (23/48:ℝ) by norm_num) hs' 2
  have hc := Real.cos_two_mul_eq_one_sub (1/2:ℝ)
  norm_num at hc
  nlinarith only [hc,hsq]

theorem phase_high (m k : ℕ) (z theta : ℝ) (hz : 0 < z)
    (ht : 1 ≤ theta) (htp : theta ≤ Real.pi) :
    |ExactFourier.phase (numB (2*m)) z k theta| ≤
      3*Real.exp (-(9/10:ℝ)*(m:ℝ)*unitVariance z) := by
  let d := Nat.log 2 m
  let t : ℂ := (z:ℂ)*Complex.exp ((theta:ℂ)*Complex.I)
  have hd : m < 2^(d+1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hn : ‖t‖ = z := by
    unfold t
    rw [norm_mul, Complex.norm_of_nonneg hz.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hre : t.re = z*Real.cos theta := by
    unfold t
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hc := (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 1) htp ht).trans cos_one_upper
  have hM : (9/10:ℝ)*z ≤ 2*(z-t.re) := by
    rw [hre]
    nlinarith only [mul_le_mul_of_nonneg_left hc hz.le]
  have h := family_uncut d m 0 0 (Nat.zero_le _) (by norm_num) t z (9/10) hn
    (by norm_num) (by norm_num) hM
  rw [family_source,paths_eq_numB (d+1) m hd] at h
  simp only [Nat.sub_zero] at h
  have hv := unitVariance_nonneg z hz.le
  have hv' := unitVariance_le_quarter z hz.le
  have hb : 0 ≤ 1-unitVariance z*(9/10:ℝ) := by linarith
  have he : 1-unitVariance z*(9/10:ℝ) ≤ Real.exp (-unitVariance z*(9/10)) := by
    linarith only [Real.add_one_le_exp (-unitVariance z*(9/10))]
  have hp := pow_le_pow_left₀ hb he m
  rw [← Real.exp_nat_mul] at hp
  have hp' : (1-unitVariance z*(9/10:ℝ))^m ≤
      Real.exp (-(9/10:ℝ)*(m:ℝ)*unitVariance z) := by
    convert hp using 1
    congr 1
    ring
  have hmass_eq : ExactFourier.mass (numB (2*m)) z = evalR z (numB (2*m)) := by
    unfold ExactFourier.mass evalR
    rfl
  have hmass : 0 < ExactFourier.mass (numB (2*m)) z := by
    have hP : prefixNumerator m m = numB (2*m) := by
      rw [prefixNumerator,tailFactor_self,one_mul]
    rw [Swarm.BBFM7.SourcePathKernel.JointFourier.source_mass_eq,← hP]
    exact Swarm.BBFM7.SourcePathKernel.mass_prefix_positive m m le_rfl z hz.le
  have hR : 0 < evalR z (numB (2*m)) := by rw [← hmass_eq]; exact hmass
  have hscalar : (1+2*(9/10:ℝ))*(1-unitVariance z*(9/10))^m ≤
      3*Real.exp (-(9/10:ℝ)*(m:ℝ)*unitVariance z) := by
    exact mul_le_mul (by norm_num) hp' (pow_nonneg hb _) (by norm_num)
  have hnorm : ‖evalC t (numB (2*m))‖ ≤
      3*Real.exp (-(9/10:ℝ)*(m:ℝ)*unitVariance z)*evalR z (numB (2*m)) :=
    h.trans (mul_le_mul_of_nonneg_right hscalar hR.le)
  rw [ExactFourier.phase_eval]
  have hce : (numB (2*m)).eval₂ (Int.castRingHom ℂ) t = evalC t (numB (2*m)) := rfl
  change |(((ExactFourier.mass (numB (2*m)) z:ℂ)⁻¹ *
      Complex.exp (-(k:ℂ)*(theta:ℂ)*Complex.I))*((numB (2*m)).eval₂ (Int.castRingHom ℂ) t)).re| ≤ _
  rw [hce,hmass_eq]
  have hnc : ‖Complex.exp (-(k:ℂ)*(theta:ℂ)*Complex.I)‖ = 1 := by
    rw [show -(k:ℂ)*(theta:ℂ)*Complex.I = ((-(k:ℝ)*theta:ℝ):ℂ)*Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  calc
    _ ≤ ‖((evalR z (numB (2*m)):ℂ)⁻¹ *
        Complex.exp (-(k:ℂ)*(theta:ℂ)*Complex.I))*evalC t (numB (2*m))‖ :=
      Complex.abs_re_le_norm _
    _ = ‖evalC t (numB (2*m))‖ / evalR z (numB (2*m)) := by
      rw [norm_mul,norm_mul,norm_inv,hnc,mul_one,Complex.norm_of_nonneg hR.le,inv_mul_eq_div]
    _ ≤ _ := (div_le_iff₀ hR).2 hnorm

private lemma large_unit (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1/3) :
    (9/16:ℝ)*z ≤ unitVariance z := by
  unfold unitVariance
  apply (le_div_iff₀ (by positivity : 0 < (1+z)^2)).2
  have h := pow_le_pow_left₀ (show 0 ≤ 1+z by positivity) (show 1+z ≤ (4:ℝ)/3 by linarith) 2
  nlinarith only [mul_le_mul_of_nonneg_right h hz]

private lemma moderate_unit (z : ℝ) (hz : 1/3 ≤ z) (hz' : z ≤ 8/9) :
    (3/16:ℝ) ≤ unitVariance z := by
  unfold unitVariance
  apply (le_div_iff₀ (by positivity : 0 < (1+z)^2)).2
  nlinarith only [mul_nonneg (show 0 ≤ 3*z-1 by linarith) (show 0 ≤ 3-z by linarith)]

theorem large_phase (m k : ℕ) (z theta : ℝ) (hz : 0 < z) (hz' : z ≤ 1/3)
    (ht : 1 ≤ theta) (htp : theta ≤ Real.pi) :
    |ExactFourier.phase (numB (2*m)) z k theta| ≤ 3*Real.exp (-(m:ℝ)*z/2) := by
  apply (phase_high m k z theta hz ht htp).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (large_unit z hz.le hz') (show 0 ≤ (m:ℝ) by positivity)
  nlinarith only [h,mul_nonneg (show 0 ≤ (m:ℝ) by positivity) hz.le]

theorem moderate_phase (m k : ℕ) (z theta : ℝ) (hz : 1/3 ≤ z) (hz' : z ≤ 8/9)
    (ht : 1 ≤ theta) (htp : theta ≤ Real.pi) :
    |ExactFourier.phase (numB (2*m)) z k theta| ≤ 3*Real.exp (-(m:ℝ)/6) := by
  apply (phase_high m k z theta (by linarith) ht htp).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (moderate_unit z hz hz') (show 0 ≤ (m:ℝ) by positivity)
  nlinarith only [h,show 0 ≤ (m:ℝ) by positivity]

private lemma exp_one_upper : Real.exp 1 ≤ 11/4 := by
  have h := Real.exp_bound' (x := (1:ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private lemma large_lam (l : ℝ) (h : Real.exp (-l) ≤ 1/3) : 1 ≤ l := by
  by_contra! hl
  have he := Real.exp_le_exp.mpr hl.le
  have hp := he.trans exp_one_upper
  have hprod : Real.exp l * Real.exp (-l) = 1 := by rw [← Real.exp_add]; simp
  have hh := mul_le_mul hp h (Real.exp_pos _).le (by norm_num : (0:ℝ) ≤ 11/4)
  rw [hprod] at hh
  norm_num at hh

private lemma V_nonneg (m : ℕ) (l : ℝ) (hl : 0 ≤ l) : 0 ≤ V m l := by
  unfold V Vsum
  exact sum_nonneg (fun i _ => term_nonneg m l hl i)

private lemma square_decay (x n c : ℝ) (hn : 0 < n) (hx : n ≤ x)
    (hc : 2/n ≤ c) : x^2*Real.exp (-c*x) ≤ n^2*Real.exp (-c*n) := by
  have hd : 0 ≤ x-n := sub_nonneg.mpr hx
  have h := Real.add_one_le_exp ((x-n)/n)
  have he : x/n ≤ Real.exp ((x-n)/n) := by
    have heq : (x-n)/n+1=x/n := by field_simp [hn.ne']; ring
    linarith only [h,heq]
  have hs := pow_le_pow_left₀ (div_nonneg (hn.le.trans hx) hn.le) he 2
  rw [← Real.exp_nat_mul] at hs
  have harg : (2:ℝ)*((x-n)/n) ≤ c*(x-n) := by
    have hh := mul_le_mul_of_nonneg_right hc hd
    linarith only [hh,show (2:ℝ)*((x-n)/n)=(2/n)*(x-n) by ring]
  have hs' : (x/n)^2 ≤ Real.exp (c*(x-n)) := hs.trans (Real.exp_le_exp.mpr (by exact_mod_cast harg))
  have hm := mul_le_mul_of_nonneg_right hs' (Real.exp_pos (-c*x)).le
  rw [← Real.exp_add,show c*(x-n)+ -c*x = -c*n by ring] at hm
  have hm' := mul_le_mul_of_nonneg_left hm (sq_nonneg n)
  calc
    x^2*Real.exp (-c*x) = n^2*((x/n)^2*Real.exp (-c*x)) := by field_simp
    _ ≤ _ := by linarith only [hm']

private lemma tail_budget (m k : ℕ) (z W A E : ℝ)
    (hW : 0 ≤ W) (hWA : W ≤ A) (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hp : ∀ theta ∈ Set.Icc (1:ℝ) Real.pi,
      |ExactFourier.phase (numB (2*m)) z k theta| ≤ E) :
    W*Real.sqrt W*(∫ theta in (1:ℝ)..Real.pi,
      2*(1-Real.cos theta)*|ExactFourier.phase (numB (2*m)) z k theta|) ≤ A^2*(16*E) := by
  have hab : (1:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hcont := ExactFourier.phase_continuous (numB (2*m)) z k
  have hi : Continuous (fun theta : ℝ =>
      2*(1-Real.cos theta)*|ExactFourier.phase (numB (2*m)) z k theta|) :=
    (continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul hcont.abs
  have hbound : ∀ theta ∈ Set.Icc (1:ℝ) Real.pi,
      2*(1-Real.cos theta)*|ExactFourier.phase (numB (2*m)) z k theta| ≤ 4*E := by
    intro theta ht
    exact mul_le_mul (by linarith [Real.neg_one_le_cos theta]) (hp theta ht)
      (abs_nonneg _) (by norm_num)
  have hj := intervalIntegral.integral_mono_on hab (hi.intervalIntegrable _ _)
    ((continuous_const : Continuous fun _ : ℝ => 4*E).intervalIntegrable (μ:=MeasureTheory.volume) 1 Real.pi) hbound
  rw [intervalIntegral.integral_const,smul_eq_mul] at hj
  have hj' : (∫ theta in (1:ℝ)..Real.pi,
      2*(1-Real.cos theta)*|ExactFourier.phase (numB (2*m)) z k theta|) ≤ 16*E := by
    nlinarith only [hj,mul_le_mul_of_nonneg_right (show Real.pi-1 ≤ 4 by linarith [Real.pi_lt_four]) hE]
  have hs : Real.sqrt W ≤ A := by
    have hs' := Real.sqrt_le_sqrt (show W ≤ A^2 by nlinarith only [hWA,hA,mul_nonneg (show 0 ≤ A by linarith) (show 0 ≤ A-1 by linarith)])
    rwa [Real.sqrt_sq (show 0 ≤ A by linarith)] at hs'
  have hnorm : W*Real.sqrt W ≤ A^2 := by
    simpa [pow_two] using mul_le_mul hWA hs (Real.sqrt_nonneg _) (show 0 ≤ A by linarith)
  calc
    _ ≤ W*Real.sqrt W*(16*E) := mul_le_mul_of_nonneg_left hj' (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hnorm (by positivity)

private lemma exp_neg_nat_bound (n : ℕ) :
    Real.exp (-(n:ℝ)) ≤ (3/8:ℝ)^n := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le exp_neg_one_upper n
  rw [← Real.exp_nat_mul] at h
  convert h using 1
  congr 1
  ring

/-- The entire high arc is paid uniformly, even at N=49. -/
theorem large_scaled_tail (m k : ℕ) (l : ℝ) (hz : Real.exp (-l) ≤ 1/3)
    (hN : 49 ≤ (m:ℝ)*Real.exp (-l)) :
    V m l*Real.sqrt (V m l)*(∫ theta in (1:ℝ)..Real.pi,
      2*(1-Real.cos theta)*|ExactFourier.phase (numB (2*m)) (Real.exp (-l)) k theta|) ≤ 1/1000 := by
  let z := Real.exp (-l)
  let N := (m:ℝ)*z
  have hl := large_lam l hz
  have hN' : 49 ≤ N := hN
  have h := tail_budget m k z (V m l) (5*N) (3*Real.exp (-N/2))
    (V_nonneg m l (by linarith)) (by simpa [N,z,mul_assoc] using variance_large_upper m l hl)
    (by linarith) (by positivity)
    (fun theta ht => by
      simpa [N] using large_phase m k z theta (Real.exp_pos _) hz ht.1 ht.2)
  have hd := square_decay N 49 (1/2) (by norm_num) hN' (by norm_num)
  have he : Real.exp (-(1/2:ℝ)*49) ≤ (3/8:ℝ)^24 :=
    (Real.exp_le_exp.mpr (by norm_num : -(1/2:ℝ)*49 ≤ -(24:ℝ))).trans (exp_neg_nat_bound 24)
  have hmul := mul_le_mul_of_nonneg_left he (show 0 ≤ (49:ℝ)^2 by norm_num)
  have hnum : (1200:ℝ)*49^2*(3/8)^24 ≤ 1/1000 := by norm_num
  rw [show -N/2 = -(1/2:ℝ)*N by ring] at h
  change V m l*Real.sqrt (V m l)*(∫ theta in (1:ℝ)..Real.pi,
    2*(1-Real.cos theta)*|ExactFourier.phase (numB (2*m)) z k theta|) ≤ _
  nlinarith only [h,hd,hmul,hnum]

/-- The same analytic payment covers every moderate tilt and every m≥2048. -/
theorem moderate_scaled_tail (m k : ℕ) (l : ℝ)
    (hz : 1/3 ≤ Real.exp (-l)) (hz' : Real.exp (-l) ≤ 8/9) (hm : 2048 ≤ m) :
    V m l*Real.sqrt (V m l)*(∫ theta in (1:ℝ)..Real.pi,
      2*(1-Real.cos theta)*|ExactFourier.phase (numB (2*m)) (Real.exp (-l)) k theta|) ≤ 1/1000 := by
  have hl : 1/9 ≤ l := by linarith only [Real.add_one_le_exp (-l),hz']
  have hm' : (2048:ℝ) ≤ m := by exact_mod_cast hm
  have hV : V m l ≤ 18*(m:ℝ) := by
    have h := variance_small_upper m l (by linarith)
    apply h.trans
    apply (div_le_iff₀ (show 0 < l by linarith)).2
    nlinarith only [mul_nonneg (show 0 ≤ (m:ℝ) by positivity) (show 0 ≤ l-1/9 by linarith)]
  have h := tail_budget m k (Real.exp (-l)) (V m l) (18*(m:ℝ))
    (3*Real.exp (-(m:ℝ)/6)) (V_nonneg m l (by linarith)) hV
    (by linarith) (by positivity)
    (fun theta ht => moderate_phase m k _ theta hz hz' ht.1 ht.2)
  have hd := square_decay (m:ℝ) 2048 (1/6) (by norm_num) hm' (by norm_num)
  have he : Real.exp (-(1/6:ℝ)*2048) ≤ (3/8:ℝ)^64 :=
    (Real.exp_le_exp.mpr (by norm_num : -(1/6:ℝ)*2048 ≤ -(64:ℝ))).trans (exp_neg_nat_bound 64)
  have hmul := mul_le_mul_of_nonneg_left he (show 0 ≤ (2048:ℝ)^2 by norm_num)
  have hnum : (15552:ℝ)*2048^2*(3/8)^64 ≤ 1/1000 := by norm_num
  rw [show -(m:ℝ)/6 = -(1/6:ℝ)*(m:ℝ) by ring] at h
  nlinarith only [h,hd,hmul,hnum]

end
end Swarm.BBFM7.OuterScaledTail
#print axioms Swarm.BBFM7.OuterScaledTail.large_scaled_tail
#print axioms Swarm.BBFM7.OuterScaledTail.moderate_scaled_tail
