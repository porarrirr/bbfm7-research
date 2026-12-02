import Swarm.Contributions.BBFM7ModerateMeshFreeLocal

/-! The actual joint-law phase inequality on the entire moderate domain.
The Gaussian baseline uses the mean variance through a tangent, not a
pathwise upper variance or a numerical variance-ratio guard. -/
open Polynomial Finset BinaryResearch
open scoped BigOperators
namespace Swarm.BBFM7.ModerateMeshFree
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open ReferenceVariance OuterReferenceMoments OuterDependentMoments
open ActualSignedArc128 ActualGaussianIntegral
noncomputable section

lemma log_row_bound (M : ℝ) (hM : 10^12 ≤ M) :
    Real.log (2*M) ≤ 32*Real.sqrt M/10^6 := by
  have hm : 0 < M := by linarith
  have hs := Real.sq_sqrt hm.le
  have hs0 := Real.sqrt_nonneg M
  have hs1 : (10^6:ℝ) ≤ Real.sqrt M := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < 10^6+Real.sqrt M by positivity)
    nlinarith only [hh,hs,hM]
  have h4 : (54:ℝ) ≤ Real.exp 4 := by
    have h := Real.sum_le_exp_of_nonneg (x := (4:ℝ)) (by norm_num) 10
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h]
  have h32 : (2*10^12:ℝ) ≤ Real.exp 32 := by
    have h8 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 54) h4 8
    have he : (Real.exp 4)^8 = Real.exp 32 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he] at h8
    norm_num at h8 ⊢
    linarith only [h8]
  have hlog : Real.log (2*10^12:ℝ) ≤ 32 := by
    calc
      _ ≤ Real.log (Real.exp 32) := Real.log_le_log (by norm_num) h32
      _ = _ := Real.log_exp _
  let R := Real.sqrt M/10^6
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hRp : 0 < R := by linarith
  have hident : 2*M = (2*10^12)* (R*R) := by
    dsimp [R]
    nlinarith only [hs]
  rw [hident, Real.log_mul (by norm_num : (2*10^12:ℝ) ≠ 0)
      (ne_of_gt (mul_pos hRp hRp)), Real.log_mul hRp.ne' hRp.ne']
  have h := Real.log_le_sub_one_of_pos hRp
  change Real.log (2*10^12:ℝ)+(Real.log R+Real.log R) ≤ 32*Real.sqrt M/10^6
  have hright : 32*Real.sqrt M/10^6 = 32*R := by dsimp [R]; ring
  rw [hright]
  linarith only [h,hlog,hR]

/-- All-depth mean displacement, normalized to the row, using the already
audited all-tilt meanLoss theorem. The shift is allowed to be any real
number in [0,36], in particular 4/(1-z). -/
theorem actual_phase_square (d m k : ℕ) (lam S : ℝ)
    (hm : 10^12 ≤ m) (hl : 1/9 ≤ lam) (hu : lam ≤ 2)
    (hS0 : 0 ≤ S) (hS : S ≤ 36)
    (hk : (k:ℝ) = refMean (d+1) m (Real.exp (-lam))-S) :
    jointExpect (d+1) m m 0 (Real.exp (-lam))
      (fun l => (bitsMean (actualBits (d+1) m (Real.exp (-lam)) l)-(k:ℝ))^2)
      ≤ (m:ℝ)/250000 := by
  let z := Real.exp (-lam)
  let E := jointExpect (d+1) m m 0 z
  let L := meanLoss (d+1) z
  have hm' : (10^12:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hl0 : 0 < lam := by linarith
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hN : 20000 ≤ (m:ℝ)*lam := by
    nlinarith only [mul_le_mul_of_nonneg_left hl hm0.le,hm']
  let R := Real.sqrt (m:ℝ)/10^6
  have hs := Real.sq_sqrt hm0.le
  have hR : 1 ≤ R := by
    dsimp [R]
    by_contra! h
    have h1 : Real.sqrt (m:ℝ) < 10^6 := by linarith
    have h2 := mul_pos (sub_pos.mpr h1)
      (show 0 < 10^6+Real.sqrt (m:ℝ) by positivity)
    nlinarith only [h2,hs,hm']
  have hR2 : R^2 = (m:ℝ)/10^12 := by dsimp [R]; nlinarith only [hs]
  have hlog := log_row_bound (m:ℝ) hm'
  have hlog' : Real.log ((m:ℝ)*lam) ≤ 32*R := by
    have hle : (m:ℝ)*lam ≤ 2*m := by nlinarith only [mul_le_mul_of_nonneg_left hu hm0.le]
    exact (Real.log_le_log (by positivity) hle).trans (by dsimp [R]; linarith only [hlog])
  have hscaled := joint_meanLoss_L2_le (d+1) m lam hl0 hN
  change Real.sqrt (E (fun l => (lam*L l)^2)) ≤ _ at hscaled
  have hscaled' : Real.sqrt (E (fun l => (lam*L l)^2)) ≤ 176*R := by
    linarith only [hscaled,hlog']
  have hEnn : 0 ≤ E (fun l => (lam*L l)^2) :=
    joint_nonneg_all _ _ _ _ le_rfl z hz.le _ (fun l => sq_nonneg _)
  have hEsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hscaled' 2
  rw [Real.sq_sqrt hEnn] at hEsq
  have hscale : E (fun l => (lam*L l)^2) = lam^2*E (fun l => (L l)^2) := by
    have he : (fun l => (lam*L l)^2) = (fun l => lam^2*(L l)^2) := by
      funext l; ring
    rw [he]
    exact joint_scale _ _ _ _ le_rfl z hz.le _ _
  rw [hscale] at hEsq
  have hLnn : 0 ≤ E (fun l => (L l)^2) :=
    joint_nonneg_all _ _ _ _ le_rfl z hz.le _ (fun l => sq_nonneg _)
  have hla := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/9) hl 2
  have hLS : E (fun l => (L l)^2) ≤ (1584*R)^2 := by
    have hmul := mul_le_mul_of_nonneg_right hla hLnn
    nlinarith only [hmul,hEsq]
  have hcmp := joint_mono_cap (d+1) m m 0 le_rfl z hz.le
    (fun l => (bitsMean (actualBits (d+1) m z l)-(k:ℝ))^2)
    (fun l => 1*(L l)^2+0*(L l)^2+S^2) (by
      intro l hc
      rw [actual_mean _ _ _ _ hc,hk]
      have h0 := meanLoss_nonneg (d+1) z hz hz1 l
      change (refMean (d+1) m z-L l-(refMean (d+1) m z-S))^2 ≤ _
      nlinarith only [mul_nonneg hS0 h0])
  rw [joint_linear _ _ _ _ le_rfl z hz.le] at hcmp
  simp only [one_mul,zero_mul,add_zero] at hcmp
  have hSs := pow_le_pow_left₀ hS0 hS 2
  have hRR : 1 ≤ R^2 := by
    have hRnn : 0 ≤ R := by linarith
    have hsq := mul_le_mul hR hR (by norm_num) hRnn
    nlinarith only [hsq]
  change E (fun l => (bitsMean (actualBits (d+1) m z l)-(k:ℝ))^2) ≤ _
  nlinarith only [hcmp,hLS,hSs,hRR,hR2]

theorem actual_variance_expectation (m : ℕ) (lam : ℝ)
    (hm : 10^12 ≤ m) (hl : 1/9 ≤ lam) :
    jointExpect (Nat.log 2 m+1) m m 0 (Real.exp (-lam))
      (fun l => bitsVariance (actualBits (Nat.log 2 m+1) m (Real.exp (-lam)) l))
      ≤ 20*(m:ℝ) := by
  let d := Nat.log 2 m+1
  let z := Real.exp (-lam)
  have hz : 0 ≤ z := Real.exp_nonneg _
  have hl0 : 0 < lam := by linarith
  have hm' : (10^12:ℝ) ≤ m := by exact_mod_cast hm
  have h := joint_mono_cap d m m 0 le_rfl z hz
    (fun l => bitsVariance (actualBits d m z l))
    (fun l => 1*varShift d z l+0*varShift d z l+refVariance d m z)
    (by intro l hc; rw [actual_variance _ _ _ _ hc]; ring_nf; exact le_rfl)
  rw [joint_linear _ _ _ _ le_rfl z hz] at h
  simp only [one_mul,zero_mul,add_zero] at h
  have hv := joint_varShift_le d m lam hl0
  have hV := variance_small_upper m lam hl0
  have hV' : V m lam ≤ 18*(m:ℝ) := by
    apply hV.trans
    apply (div_le_iff₀ hl0).2
    nlinarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m)]
  have hL : 9/lam^2 ≤ (729:ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hl0)).2
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/9) hl 2
    nlinarith only [hh]
  have he : refVariance d m z = V m lam := refVariance_eq_V m lam
  rw [he] at h
  change _ ≤ 20*(m:ℝ)
  linarith only [h,hv,hV',hL,hm']

/-- A single pointwise tangent to exp at 20*m, averaged under the
literal law. The adverse cosine cost keeps the root damping. -/
theorem actual_gaussian_lower (m k : ℕ) (lam theta : ℝ)
    (hm : 10^12 ≤ m) (hl : 1/9 ≤ lam) (hu : lam ≤ 2)
    (hz : 1/3 ≤ Real.exp (-lam)) (S : ℝ) (hS0 : 0 ≤ S) (hS : S ≤ 36)
    (hk : (k:ℝ) = refMean (Nat.log 2 m+1) m (Real.exp (-lam))-S) :
    Real.exp (-10*(m:ℝ)*theta^2) -
      Real.exp (-(m:ℝ)*theta^2/8)*((m:ℝ)*theta^2/500000) ≤
    mixGaussian (Nat.log 2 m+1) m (Real.exp (-lam)) theta k := by
  let d := Nat.log 2 m
  let z := Real.exp (-lam)
  let E := jointExpect (d+1) m m 0 z
  let a : (ℕ → ℕ) → ℝ := fun l => bitsVariance (actualBits (d+1) m z l)
  let b : (ℕ → ℕ) → ℝ := fun l => (bitsMean (actualBits (d+1) m z l)-(k:ℝ))^2
  let G := Real.exp (-10*(m:ℝ)*theta^2)
  let D := Real.exp (-(m:ℝ)*theta^2/8)
  have hz0 : 0 ≤ z := Real.exp_nonneg _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hD0 : 0 ≤ D := Real.exp_nonneg _
  have hG0 : 0 ≤ G := Real.exp_nonneg _
  have hA := actual_variance_expectation m lam hm hl
  have hB := actual_phase_square d m k lam S hm hl hu hS0 hS hk
  change E a ≤ _ at hA
  change E b ≤ _ at hB
  have hpt : ∀ l, CapOK (d+1) m l →
      (-G*theta^2/2)*a l+(-D*theta^2/2)*b l+G*(1+10*(m:ℝ)*theta^2)
        ≤ shiftedGaussian (actualBits (d+1) m z l) theta (k:ℝ) := by
    intro l hc
    let q := (bitsMean (actualBits (d+1) m z l)-(k:ℝ))*theta
    let H := Real.exp (-(a l*theta^2/2))
    have hroot := actual_variance_root d m z l hz hz1 hc
    change (m:ℝ)/3 ≤ a l at hroot
    have hHD : H ≤ D := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right hroot (sq_nonneg theta)
      have hnon : 0 ≤ (m:ℝ)*theta^2 := by positivity
      nlinarith only [hmul,hnon]
    have htan := Real.add_one_le_exp ((20*(m:ℝ)-a l)*theta^2/2)
    have htan' := mul_le_mul_of_nonneg_left htan hG0
    have hprod : G*Real.exp ((20*(m:ℝ)-a l)*theta^2/2) = H := by
      dsimp [G,H]; rw [← Real.exp_add]; congr 1; ring
    rw [hprod] at htan'
    have hcos := Real.one_sub_sq_div_two_le_cos (x := q)
    have hcos' := mul_le_mul_of_nonneg_right hcos (Real.exp_nonneg (-(a l*theta^2/2)))
    change (1-q^2/2)*H ≤ Real.cos q*H at hcos'
    have hq : q^2 = b l*theta^2 := by dsimp [q,b]; ring
    have hd := mul_le_mul_of_nonneg_left hHD (show 0 ≤ q^2/2 by positivity)
    rw [hq] at hd hcos'
    change _ ≤ Real.cos q*H
    nlinarith only [htan',hcos',hd]
  have hh := joint_mono_cap (d+1) m m 0 le_rfl z hz0 _ _ hpt
  rw [joint_linear _ _ _ _ le_rfl z hz0] at hh
  change (-G*theta^2/2)*E a+(-D*theta^2/2)*E b+G*(1+10*(m:ℝ)*theta^2) ≤ _ at hh
  have hcoeffG : -G*theta^2/2 ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hG0) (sq_nonneg _))
      (by norm_num)
  have hcoeffD : -D*theta^2/2 ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD0) (sq_nonneg _))
      (by norm_num)
  have h1 := mul_le_mul_of_nonpos_left hA hcoeffG
  have h2 := mul_le_mul_of_nonpos_left hB hcoeffD
  rw [mixGaussian]
  change G-D*((m:ℝ)*theta^2/500000) ≤
    jointExpect (d+1) m m 0 z (fun lag =>
      shiftedGaussian (actualBits (d+1) m z lag) theta (k:ℝ))
  nlinarith only [hh,h1,h2]

/-- One explicit low-arc inequality on the actual numerator. All
constants are analytic; there is no interval mesh or moment premise. -/
theorem actual_low_phase (m k : ℕ) (lam theta S : ℝ)
    (hm : 10^12 ≤ m) (hl : 1/9 ≤ lam) (hu : lam ≤ 2)
    (hz : 1/3 ≤ Real.exp (-lam)) (ht : 0 ≤ theta) (ht8 : theta ≤ 1/8)
    (hS0 : 0 ≤ S) (hS : S ≤ 36)
    (hk : (k:ℝ) = refMean (Nat.log 2 m+1) m (Real.exp (-lam))-S) :
    Real.exp (-10*(m:ℝ)*theta^2) -
      Real.exp (-(m:ℝ)*theta^2/8) *
        ((m:ℝ)*theta^2/500000+327*(m:ℝ)*theta^4+
          2178*(m:ℝ)^2*theta^6+(66/500)*(m:ℝ)*Real.sqrt (m:ℝ)*theta^4)
      ≤ jointPhase (Nat.log 2 m+1) m (Real.exp (-lam)) k theta := by
  let d := Nat.log 2 m
  let z := Real.exp (-lam)
  let A := Real.sqrt (m:ℝ)*theta/500
  let D := Real.exp (-(m:ℝ)*theta^2/8)
  let T := 66*(m:ℝ)*theta^3
  let U := 327*(m:ℝ)*theta^4
  have hz0 : 0 ≤ z := Real.exp_nonneg _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hs := Real.sq_sqrt (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have hb := actual_phase_square d m k lam S hm hl hu hS0 hS hk
  have hphase : jointExpect (d+1) m m 0 z
      (fun l => ((bitsMean (actualBits (d+1) m z l)-(k:ℝ))*theta)^2) ≤ A^2 := by
    have he : (fun l => ((bitsMean (actualBits (d+1) m z l)-(k:ℝ))*theta)^2) =
        (fun l => theta^2*(bitsMean (actualBits (d+1) m z l)-(k:ℝ))^2) := by
      funext l; ring
    rw [he,joint_scale _ _ _ _ le_rfl z hz0]
    have hmul := mul_le_mul_of_nonneg_left hb (sq_nonneg theta)
    dsimp [A]
    rw [div_pow,mul_pow,hs]
    norm_num
    linarith only [hmul]
  have h := actual_mixture_error d m z theta k hz0 hz1 D U T A
    (by dsimp [D]; positivity) (by dsimp [T]; positivity) (by dsimp [A]; positivity)
    hphase (by
      intro l hc
      obtain ⟨he,hi⟩ := moderate_costs d m lam theta hl ht l hc
      exact ⟨root_retained d m (by omega) z theta hz hz1 ht ht8 l hc,he,hi⟩)
  have hg := actual_gaussian_lower m k lam theta hm hl hu hz S hS0 hS hk
  have he := (abs_le.mp h).1
  have hfin : Real.exp (-10*(m:ℝ)*theta^2)-D*
      ((m:ℝ)*theta^2/500000+U+T^2/2+A*T) ≤
      jointPhase (d+1) m z k theta := by
    change Real.exp (-10*(m:ℝ)*theta^2)-D*((m:ℝ)*theta^2/500000) ≤
      mixGaussian (d+1) m z theta k at hg
    linarith only [hg,he]
  convert hfin using 1
  dsimp [D,U,T,A]
  ring

#print axioms actual_phase_square
#print axioms actual_gaussian_lower
#print axioms actual_low_phase
end
end Swarm.BBFM7.ModerateMeshFree
