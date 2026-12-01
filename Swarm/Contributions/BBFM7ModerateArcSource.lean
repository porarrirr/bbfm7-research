import Swarm.Contributions.BBFM7TangentArcIntegral
import Swarm.Contributions.BBFM7UncutRootDamping

open Polynomial Finset BinaryResearch MeasureTheory Set
open scoped BigOperators Interval
open Swarm.BBFM7.LiteralDyadicPaths Swarm.BBFM7.SourceFourierTail
open Swarm.BBFM7.UncutRootDamping

namespace Swarm.BBFM7.TangentOuterArc

noncomputable section

/- High-phase conversion follows #443, with the source-mass namespace
made explicit. The decay itself is the audited #308 family bound. -/
private lemma cos_one_upper : Real.cos 1 ≤ 11/20 := by
  have hs := Real.sin_ge_sub_cube (show 0 ≤ (1:ℝ)/2 by norm_num)
  have hs' : (23/48:ℝ) ≤ Real.sin (1/2) := by norm_num at hs ⊢; linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ (23/48:ℝ) by norm_num) hs' 2
  have hc := Real.cos_two_mul_eq_one_sub (1/2:ℝ)
  norm_num at hc
  nlinarith only [hc,hsq]

private theorem phase_high (m k : ℕ) (z theta : ℝ) (hz : 0 < z)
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
    convert hp using 1; congr 1; ring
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


private lemma moderate_unit (z : ℝ) (hz : 1/3 ≤ z) (hz' : z ≤ 8/9) :
    (3/16:ℝ) ≤ unitVariance z := by
  unfold unitVariance
  apply (le_div_iff₀ (by positivity : 0 < (1+z)^2)).2
  nlinarith only [mul_nonneg (show 0 ≤ 3*z-1 by linarith) (show 0 ≤ 3-z by linarith)]


theorem moderate_high_phase (m k : ℕ) (z theta : ℝ) (hz : 1/3 ≤ z) (hz' : z ≤ 8/9)
    (ht : 1 ≤ theta) (htp : theta ≤ Real.pi) :
    |ExactFourier.phase (numB (2*m)) z k theta| ≤ 3*Real.exp (-(m:ℝ)/6) := by
  apply (phase_high m k z theta (by linarith) ht htp).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (moderate_unit z hz hz') (show 0 ≤ (m:ℝ) by positivity)
  nlinarith only [h,show 0 ≤ (m:ℝ) by positivity]



open SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.AllPathReserve

def majorTail (i : ℕ) : ℝ :=
  strideR i*(8/9:ℝ)^((2:ℕ)^i)

lemma majorTail_nonneg (i : ℕ) : 0 ≤ majorTail i := by
  unfold majorTail strideR
  positivity

lemma majorTail_step (i : ℕ) (hi : 9 ≤ i) :
    majorTail (i+1) ≤ (1/2)*majorTail i := by
  have hw : 512 ≤ (2:ℕ)^i := by
    have h : (2:ℕ)^9 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by norm_num) hi
    norm_num at h
    exact h
  have hp512 : (8/9:ℝ)^512 = ((8/9:ℝ)^8)^64 := by
    rw [show 512=8*64 by norm_num,pow_mul]
  have hp : (8/9:ℝ)^((2:ℕ)^i) ≤ (1/2:ℝ)^64 := by
    calc
      _ = (8/9:ℝ)^512*(8/9:ℝ)^((2:ℕ)^i-512) := by
        rw [← pow_add,Nat.add_sub_of_le hw]
      _ ≤ (8/9:ℝ)^512*1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
      _ ≤ (1/2:ℝ)^64 := by
        rw [mul_one,hp512]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hp' : (8/9:ℝ)^((2:ℕ)^i) ≤ 1/4 := hp.trans (by norm_num)
  unfold majorTail strideR
  rw [pow_succ (2:ℝ), pow_succ (2:ℕ), pow_mul]
  have h := mul_le_mul_of_nonneg_right hp' (show 0 ≤ (8/9:ℝ)^((2:ℕ)^i) by positivity)
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^i by positivity)
  linarith only [hh]

lemma finite_major_tail (n i : ℕ) (hi : 9 ≤ i) :
    (∑ j ∈ range n, 2*majorTail (i+j)) ≤ 4*majorTail i := by
  induction n generalizing i with
  | zero =>
    simp only [range_zero,sum_empty]
    linarith [majorTail_nonneg i]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have h := ih (i+1) (by omega)
    have he : (∑ j ∈ range n, 2*majorTail (i+(j+1))) =
        ∑ j ∈ range n, 2*majorTail (i+1+j) := by
      apply sum_congr rfl
      intro j _
      congr 2
      omega
    rw [he]
    linarith only [h,majorTail_step i hi]

lemma majorTail_pad : 4*majorTail 9 ≤ 1/10^12 := by
  unfold majorTail strideR
  norm_num only [show (2:ℕ)^9=512 by norm_num,show (2:ℝ)^9=512 by norm_num]
  have hp512 : (8/9:ℝ)^512 = ((8/9:ℝ)^8)^64 := by
    rw [show 512=8*64 by norm_num,pow_mul]
  have hp : (8/9:ℝ)^512 ≤ (1/2:ℝ)^64 := by
    rw [hp512]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤512)) (by norm_num)).trans
    (by norm_num)

lemma ref_var_formula (d m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    refVariance d m z =
      ∑ i ∈ range d, 2*((m/2^i:ℕ):ℝ)*(strideR i)^2*unitV (z^(2^i:ℕ)) := by
  unfold refVariance
  apply sum_congr rfl
  intro i _
  rw [levelRow_div,levelTilt_pow,logistic_variance _ (by positivity)]
  rfl

lemma ref_var_nonneg (d m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ refVariance d m z := by
  rw [ref_var_formula d m z hz]
  apply sum_nonneg
  intro i _
  exact mul_nonneg (by positivity) (unitV_nonneg (by positivity))

private lemma ref_term_le (m i : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    2*((m/2^i:ℕ):ℝ)*(strideR i)^2*unitV (z^(2^i:ℕ)) ≤
      (m:ℝ)*(2*strideR i*unitV (z^(2^i:ℕ))) := by
  have h : ((m/2^i:ℕ):ℝ)*strideR i ≤ (m:ℝ) := by
    unfold strideR
    exact_mod_cast Nat.div_mul_le_self m (2^i)
  have hh := mul_le_mul_of_nonneg_right h
    (show 0 ≤ 2*strideR i*unitV (z^(2^i:ℕ)) by
      exact mul_nonneg (by unfold strideR; positivity) (unitV_nonneg (by positivity)))
  linarith only [hh]

/-- Uniform variance upper bound on the whole z interval. All levels
beyond 8 are paid by a finite geometric argument, independently of m. -/
theorem reference_variance_upper (d m : ℕ) (z hi : ℝ)
    (hd : 9 ≤ d) (hz : 0 ≤ z) (hzh : z ≤ hi) (hhi : hi ≤ 8/9) :
    refVariance d m z ≤ (m:ℝ)*varUpper hi := by
  have hhi0 := hz.trans hzh
  have hhi1 : hi ≤ 1 := hhi.trans (by norm_num)
  have hz89 := hzh.trans hhi
  rw [ref_var_formula d m z hz]
  calc
    _ ≤ ∑ i ∈ range d, (m:ℝ)*(2*strideR i*unitV (z^(2^i:ℕ))) :=
      sum_le_sum (fun i _ => ref_term_le m i z hz)
    _ = (m:ℝ)*∑ i ∈ range d, 2*strideR i*unitV (z^(2^i:ℕ)) := by rw [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
      have he : d = 9+(d-9) := by omega
      conv_lhs => rw [he,Finset.sum_range_add]
      unfold varUpper
      apply add_le_add
      · apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (unitV_mono (by positivity) (pow_le_pow_left₀ hz hzh _)
            (pow_le_one₀ hhi0 hhi1)) (by unfold strideR; positivity)
      · calc
          _ ≤ ∑ j ∈ range (d-9), 2*majorTail (9+j) := by
            apply sum_le_sum
            intro j _
            unfold majorTail
            have hp := (unitV_le (show 0 ≤ z^((2:ℕ)^(9+j)) by positivity)).trans
              (pow_le_pow_left₀ hz hz89 _)
            have hh := mul_le_mul_of_nonneg_left hp
              (show 0 ≤ 2*strideR (9+j) by unfold strideR; positivity)
            linarith only [hh]
          _ ≤ 4*majorTail 9 := finite_major_tail (d-9) 9 le_rfl
          _ ≤ _ := majorTail_pad

end
end Swarm.BBFM7.TangentOuterArc
