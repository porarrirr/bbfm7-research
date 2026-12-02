import Swarm.Contributions.BBFM7SourceDeficitPayment

/-! Uniform omitted-fine residual from the verified actual marginal
second moments. This payment is not an independent comparison variable.
The deterministic carry bound is valid even for unsupported sequences,
so no additional source support predicate is needed. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.FiniteCarryResidual

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.AllTiltDisplacement
open OuterDependentMoments SourceDeficitPayment

noncomputable section

theorem excessOf_succ_formula (m a : ℕ) (l : ℕ → ℕ) (i : ℕ) :
    excessOf m a l (i+1) =
      l (i+1)-(levelRow (i+1) m-(levelRow i m-l i)/2) := by
  induction i generalizing m a l with
  | zero => rfl
  | succ i ih =>
    change excessOf (m/2) ((m-l 0)/2) (fun j => l (j+1)) (i+1) = _
    exact ih (m/2) ((m-l 0)/2) (fun j => l (j+1))

lemma levelRow_half (i m : ℕ) :
    levelRow i (m/2)=levelRow i m/2 := by
  induction i generalizing m with
  | zero => rfl
  | succ i ih => exact ih (m/2)

theorem actual_lag_step (m : ℕ) (l : ℕ → ℕ) (i : ℕ) :
    (l (i+1):ℝ) ≤ (l i:ℝ)/2+1/2+(excessOf m m l (i+1):ℝ) := by
  have h := excessOf_succ_formula m m l i
  have hrow : levelRow (i+1) m=levelRow i m/2 := by
    change levelRow i (m/2)=levelRow i m/2
    exact levelRow_half i m
  rw [hrow] at h
  have hnat : l (i+1)≤(l i+1)/2+excessOf m m l (i+1) := by omega
  have hreal : (l (i+1):ℝ) ≤ (((l i+1)/2:ℕ):ℝ)+(excessOf m m l (i+1):ℝ) := by
    exact_mod_cast hnat
  have hf := Nat.div_mul_le_self (l i+1) 2
  have hfR : (((l i+1)/2:ℕ):ℝ)*2≤(l i:ℝ)+1 := by exact_mod_cast hf
  linarith only [hreal,hfR]

theorem actual_root_excess (m : ℕ) (l : ℕ → ℕ) :
    excessOf m m l 0=l 0 := by simp [excessOf]

/-- The literal fine marginal second moment, transported from #292.
In fact the norm is at most sqrt(27), so the existing allowance 8 is
more than sufficient. -/
theorem actual_fine_lag_norm (D m i : ℕ) (z : ℝ)
    (hz : 0<z) (hz1 : z≤1) (hi : i<D)
    (hp : (1/3:ℝ)≤SmallTilt.prob (levelTilt i z)) :
    actualNorm D m z (fun l => (l i:ℝ))≤8 := by
  let p := SmallTilt.prob (levelTilt i z)
  have hm := (actual_scaled_lag_moments i m 0 z hz hz1).2
  rw [← joint_marginal D i m m 0 hi le_rfl z hz.le
    (fun n => (p*(n:ℝ))^2)] at hm
  have hpoint (l : ℕ → ℕ) : (l i:ℝ)^2≤9*(p*(l i:ℝ))^2 := by
    have h1 : (l i:ℝ)≤3*p*(l i:ℝ) := by
      have hp' : 0≤3*p-1 := by linarith only [hp]
      nlinarith only [mul_nonneg hp' (Nat.cast_nonneg (l i))]
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg (l i)) h1 2
    nlinarith only [h2]
  have h := joint_mono D m m 0 le_rfl z hz.le
    (fun l => (l i:ℝ)^2) (fun l => 9*(p*(l i:ℝ))^2) hpoint
  rw [joint_scale D m m 0 le_rfl z hz.le] at h
  have he : jointExpect D m m 0 z (fun l => (l i:ℝ)^2)≤64 := by
    linarith only [h,hm]
  unfold actualNorm
  exact (Real.sqrt_le_sqrt he).trans_eq (by norm_num)

lemma actualNorm_scale (D m : ℕ) (z : ℝ) (hz : 0≤z)
    (c : ℝ) (hc : 0≤c) (f : (ℕ → ℕ) → ℝ) :
    actualNorm D m z (fun l => c*f l)=c*actualNorm D m z f := by
  unfold actualNorm
  have he : (fun l => (c*f l)^2)=(fun l => c^2*(f l)^2) := by
    funext l
    ring
  rw [he,joint_scale D m m 0 le_rfl z hz,Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs,abs_of_nonneg hc]

theorem fine_sum_norm (D m : ℕ) (z : ℝ) (hz : 0<z) (hz1 : z≤1)
    (F : Finset ℕ) (a : ℕ → ℝ)
    (hi : ∀ i∈F, i<D)
    (hp : ∀ i∈F, (1/3:ℝ)≤SmallTilt.prob (levelTilt i z))
    (ha : ∀ i∈F, 0≤a i) :
    actualNorm D m z (fun l => ∑ i∈F, a i*(l i:ℝ))≤8*∑ i∈F,a i := by
  have h := joint_minkowski_finset F D m m 0 le_rfl z hz.le
    (fun i l => a i*(l i:ℝ))
  apply h.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi'
  change actualNorm D m z (fun l => a i*(l i:ℝ))≤8*a i
  rw [actualNorm_scale D m z hz.le _ (ha i hi')]
  calc
    _ ≤ a i*8 := mul_le_mul_of_nonneg_left
      (actual_fine_lag_norm D m i z hz hz1 (hi i hi') (hp i hi')) (ha i hi')
    _ = _ := by ring

/-- Uniform 1/40 payment under the actual joint law.
The two remaining scalar premises are geometric sums of fine coefficients
and the carry coefficients; neither is a signed moment premise. -/
theorem finite_residual_norm (D m : ℕ) (z : ℝ) (hz : 0<z) (hz1 : z≤1)
    (F : Finset ℕ) (a : ℕ → ℝ)
    (hi : ∀ i∈F, i<D)
    (hp : ∀ i∈F, (1/3:ℝ)≤SmallTilt.prob (levelTilt i z))
    (ha : ∀ i∈F, 0≤a i)
    (hs : ∑ i∈F,a i≤1/(6*(4096:ℝ)^2))
    (P : (ℕ → ℕ) → ℝ) (hP : actualNorm D m z P≤8)
    (c : ℝ) (hc : 0≤c) (hc' : c≤1/512+1/10^20) :
    actualNorm D m z (fun l => (∑ i∈F,a i*(l i:ℝ))+c*P l)≤1/40 := by
  have h := actualNorm_add D m z hz.le
    (fun l => ∑ i∈F,a i*(l i:ℝ)) (fun l => c*P l)
  rw [actualNorm_scale D m z hz.le c hc P] at h
  have h1 := (fine_sum_norm D m z hz hz1 F a hi hp ha).trans
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤8))
  have h2 := (mul_le_mul_of_nonneg_left hP hc).trans
    (mul_le_mul_of_nonneg_right hc' (by norm_num : (0:ℝ)≤8))
  linarith only [h,h1,h2]

#print axioms actual_lag_step
#print axioms actual_fine_lag_norm
#print axioms finite_residual_norm

end
end Swarm.BBFM7.FiniteCarryResidual
