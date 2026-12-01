import Swarm.Contributions.BBFM7ExactPolarBudget
import Swarm.Contributions.BBFM7TwoLayerPolarDamping
import Swarm.Contributions.BBFM7AdaptiveBellmanCoordinate

/-! Connect the literal signed polar payment to the two-layer damping and
the adaptive Bellman moments. The final scalar certificate is separate.
No new count mesh, damping weight, or independent lag law is introduced. -/
open Polynomial Finset BinaryResearch
namespace Swarm.BBFM7.TwoLayerSignedPolar
open ExactPolar
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open AdaptiveBellmanRounding
noncomputable section

lemma pathAmp_eq_norm (d m : ℕ) (z theta : ℝ) (l : ℕ → ℕ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1/3) (hl : CapOK d m l) :
    pathAmp d m z 1 theta l =
      ‖charProduct d m z (centeredPoint z theta) l‖ := by
  have h := rawProd_path d m z 1 theta l hz hl
  simp only [one_mul] at h
  change rawProd (actualBits d m z l) theta = _ at h
  rw [← h, rawProd_polar_list _ _ (small_actual d m z l hz hz1), norm_mul]
  have hc : ‖cis (argList (actualBits d m z l) theta)‖ = 1 := by
    rw [cis, Complex.norm_exp]
    simp [Complex.mul_re]
  change ampList (actualBits d m z l) theta = _
  rw [hc, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (ampList_nonneg _ _)]

/-- The exact old-q payment appears inside the literal source Fourier
phase, with the root-plus-child reserve rather than the recursive
reserve. Every bound here applies to the supported paths. -/
theorem literal_two_layer_weighted_polar_lower (d m : ℕ) (z theta : ℝ) (k : ℕ)
    (hz : 0 < z) (hz1 : z ≤ 1/3) (ht : 0 ≤ theta) (ha : theta ≤ 1/4)
    (hm : m < 2^(d+2)) :
    let T := cubicBudget (d+2) m z (1/4)*theta^3/6
    Real.exp (-(refVariance (d+2) m z*theta^2/2+
      quarticBudget (d+2) m z (1/4)*theta^4)) -
      Real.exp (-(TwoLayerPolarDamping.reserveCoeff m z*theta^2))*
      (theta^2/2*weightedSquare (d+1) m z k+
        theta*T*weightedAdverse (d+1) m z k+
        T^2/2*weightMass (d+1) m z)
      ≤ ExactFourier.phase (numB (2*m)) z k theta := by
  intro T
  let E := jointExpect (d+2) m m 0 z
  let R := TwoLayerPolarDamping.reserveCoeff m z*theta^2
  let B := Real.exp (-(refVariance (d+2) m z*theta^2/2+
    quarticBudget (d+2) m z (1/4)*theta^4))
  let W := rootWeight z
  let f := fun l : ℕ → ℕ => W l*(centeredLoss (d+2) m z k l)^2
  let g := fun l : ℕ → ℕ => W l*max 0 (-centeredLoss (d+2) m z k l)
  let U := fun l : ℕ → ℕ =>
    Real.exp (-R)*(theta^2/2*f l+theta*T*g l+T^2/2*W l)
  have hmain : B ≤ referenceAmp (d+2) m z 1 theta := by
    apply le_trans (Real.exp_le_exp.mpr _) (referenceAmp_lower (d+2) m z theta hz.le hz1 ht)
    linarith only [actual_reference_quartic_budget (d+2) m z (1/4) theta hz.le hz1 ht ha]
  have h := joint_mono_cap (d+2) m m 0 le_rfl z hz.le
    (fun l => B-U l)
    (fun l => (centerFactor k theta*charProduct (d+2) m z
      (centeredPoint z theta) l).re) (fun l hl => by
      let delta := centeredLoss (d+2) m z k l
      let C := costList (actualBits (d+2) m z l) theta
      let A := pathAmp (d+2) m z 1 theta l
      have he := errorList_bounds (actualBits (d+2) m z l) theta ht
        (small_actual (d+2) m z l hz.le hz1)
      have hC0 : 0 ≤ C := by dsimp [C]; linarith only [he.1,he.2]
      have hCT : C ≤ T := actual_cubic_budget (d+2) m z (1/4) theta l hz.le hz1 ht ha hl
      have hP := phasePayment_mono (delta*theta) C T hC0 hCT
      have hP0 := phasePayment_nonneg (delta*theta) C hC0
      have hA0 : 0 ≤ A := ampList_nonneg _ _
      have href : B ≤ A := hmain.trans (reference_le_path (d+2) m z 1 theta l hz.le hz1 hl)
      have hW0 : 0 ≤ W l := pow_nonneg (le_trans (by norm_num)
        (rootQ_ge_one z hz.le hz1)) _
      have hU0 : 0 ≤ Real.exp (-R)*W l := mul_nonneg (Real.exp_pos _).le hW0
      have hW : A ≤ Real.exp (-R)*W l := by
        dsimp [A]
        rw [pathAmp_eq_norm (d+2) m z theta l hz.le hz1 hl]
        simpa only [R,W,rootWeight,rootQ,TwoLayerPolarDamping.oldQ,
          TwoLayerPolarDamping.v,neg_mul] using
          TwoLayerPolarDamping.literal_two_layer_oldQ d m z theta l hz.le hz1 hl ht ha
      have hmax : max 0 (-(delta*theta))=theta*max 0 (-delta) := by
        by_cases hd : 0 ≤ delta
        · rw [max_eq_left (neg_nonpos.mpr (mul_nonneg hd ht)),
            max_eq_left (neg_nonpos.mpr hd),mul_zero]
        · have hneg : delta ≤ 0 := le_of_not_ge hd
          rw [max_eq_right (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hneg ht)),
            max_eq_right (neg_nonneg.mpr hneg)]
          ring
      have hU : Real.exp (-R)*W l*phasePayment (delta*theta) T=U l := by
        unfold phasePayment
        rw [hmax]
        dsimp [U,f,g,delta]
        ring
      have hneg : A*phasePayment (delta*theta) C ≤ U l := by
        rw [← hU]
        exact mul_le_mul hW hP hP0 hU0
      have hc := signed_cos_lower (delta*theta) C _ he.1 he.2
      have hcos := mul_le_mul_of_nonneg_left hc hA0
      rw [actual_polar_real (d+2) m z theta k l hz.le hz1 hl]
      change B-U l ≤ A*Real.cos (delta*theta+errorList (actualBits (d+2) m z l) theta)
      nlinarith only [href,hneg,hcos])
  have hsub : E (fun l => B-U l) = B-E U := by
    have hh := joint_linear (d+2) m m 0 le_rfl z hz.le (fun _ => B) U 1 (-1) 0
    simpa [E,joint_const (d+2) m m 0 le_rfl z hz.le B,sub_eq_add_neg] using hh
  have hsum : E U=Real.exp (-R)*
      (theta^2/2*E f+theta*T*E g+T^2/2*E W) := by
    dsimp [U,E]
    rw [joint_scale (d+2) m m 0 le_rfl z hz.le (Real.exp (-R))
      (fun l => theta^2/2*f l+theta*T*g l+T^2/2*W l),
      joint_add (d+2) m m 0 le_rfl z hz.le
        (fun l => theta^2/2*f l+theta*T*g l) (fun l => T^2/2*W l),
      joint_add (d+2) m m 0 le_rfl z hz.le
        (fun l => theta^2/2*f l) (fun l => theta*T*g l),
      joint_scale (d+2) m m 0 le_rfl z hz.le (theta^2/2) f,
      joint_scale (d+2) m m 0 le_rfl z hz.le (theta*T) g,
      joint_scale (d+2) m m 0 le_rfl z hz.le (T^2/2) W]
  change E (fun l => B-U l) ≤ jointPhase (d+2) m z k theta at h
  rw [hsub,hsum,jointPhase_eq (d+2) m hm z hz.le] at h
  exact h

/-- No supplied stochastic moment bounds: use the #511 moment theorem
at the literal largeShift coordinate. The remaining coefficients are
the actual deterministic variance, cubic and quartic sums. -/
theorem actual_large_shift_low_phase (m k : ℕ) (z : ℝ)
    (hm : 2048 ≤ m) (hz : 0 < z) (hz1 : z ≤ 1/3)
    (hN : 49 ≤ (m:ℝ)*z) (hk : (k:ℝ)=OuterEndpoints.largeShift m z) :
    ∃ j : ℕ, j<10 ∧ (BellmanExactBreakpoints.left j:ℝ)/288≤z ∧
      z≤(BellmanExactBreakpoints.right j:ℝ)/288 ∧
      ∀ theta : ℝ, 0≤theta → theta≤1/4 →
        let n := Nat.log 2 m+6
        let N := (m:ℝ)*z
        let T := cubicBudget n m z (1/4)*theta^3/6
        Real.exp (-(refVariance n m z*theta^2/2+quarticBudget n m z (1/4)*theta^4)) -
          Real.exp (-(TwoLayerPolarDamping.reserveCoeff m z*theta^2))*
          (theta^2/2*((32/31:ℝ)*(D j)^2*N)+
            theta*T*((32/31:ℝ)*D j*Real.sqrt N)+T^2/2*(32/31:ℝ))
          ≤ ExactFourier.phase (numB (2*m)) z k theta := by
  obtain ⟨j,hj,hl,hu,hM⟩ :=
    AdaptiveBellmanCoordinate.actual_large_shift_moments m k z hm hz hz1 hN hk
  refine ⟨j,hj,hl,hu,?_⟩
  intro theta ht ha
  let d := Nat.log 2 m+4
  have hd : m < 2^(d+2) := by
    have hh := Nat.lt_pow_succ_log_self (by norm_num : (1:ℕ)<2) m
    exact hh.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega))
  let T := cubicBudget (d+2) m z (1/4)*theta^3/6
  have hMass : weightMass (d+1) m z ≤ 32/31 := hM.1
  have hSquare : weightedSquare (d+1) m z k ≤ (32/31:ℝ)*(D j)^2*((m:ℝ)*z) := hM.2.1
  have hAdverse : weightedAdverse (d+1) m z k ≤ (32/31:ℝ)*D j*Real.sqrt ((m:ℝ)*z) := by
    unfold weightedAdverse centeredLoss
    have he : (fun l : ℕ → ℕ => rootWeight z l*
      max 0 (-(refMean (d+2) m z-meanLoss (d+2) z l-(k:ℝ)))) =
      (fun l : ℕ → ℕ => rootWeight z l*
        max 0 ((k:ℝ)+meanLoss (d+2) z l-refMean (d+2) m z)) := by
      funext l
      rw [show -(refMean (d+2) m z-meanLoss (d+2) z l-(k:ℝ)) =
        (k:ℝ)+meanLoss (d+2) z l-refMean (d+2) m z by ring]
    rw [he]
    exact hM.2.2
  have hT : 0 ≤ T := by
    have he := errorList_bounds (actualBits (d+2) m z (fun _ => 0)) theta ht
      (small_actual (d+2) m z (fun _ => 0) hz.le hz1)
    have hc := actual_cubic_budget (d+2) m z (1/4) theta (fun _ => 0)
      hz.le hz1 ht ha (by intro i hi; exact Nat.zero_le _)
    dsimp [T]
    linarith only [he.1,he.2,hc]
  have hp := literal_two_layer_weighted_polar_lower d m z theta k hz hz1 ht ha hd
  change _ - Real.exp (-(TwoLayerPolarDamping.reserveCoeff m z*theta^2))*
    (theta^2/2*weightedSquare (d+1) m z k+theta*T*weightedAdverse (d+1) m z k+
      T^2/2*weightMass (d+1) m z) ≤ _ at hp
  have hpay := add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hSquare (div_nonneg (pow_nonneg ht 2) (by norm_num : (0:ℝ)≤2)))
      (mul_le_mul_of_nonneg_left hAdverse (mul_nonneg ht hT)))
    (mul_le_mul_of_nonneg_left hMass (div_nonneg (pow_nonneg hT 2) (by norm_num : (0:ℝ)≤2)))
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left hpay (Real.exp_pos _).le) _).trans hp

/-- Exact normalization into the expression used by #479 lowComparison.
No integral inequality or scalar acceptance is asserted here. -/
theorem normalize_signed_payment (V Q C R M2 M1 M0 theta : ℝ) (hV : 0<V) :
    Real.exp (-(V*theta^2/2+Q*theta^4))-
      Real.exp (-(R*theta^2))*
        (theta^2/2*M2+theta*(C*theta^3/6)*M1+(C*theta^3/6)^2/2*M0) =
    let s := Real.sqrt V*theta
    Real.exp (-s^2/2-(Q/V^2)*s^4)-
      Real.exp (-(R/V)*s^2)*
        ((M2/(2*V))*s^2+(C*M1/(6*V^2))*s^4+(C^2*M0/(72*V^3))*s^6) := by
  let s := Real.sqrt V*theta
  change Real.exp (-(V*theta^2/2+Q*theta^4))-
      Real.exp (-(R*theta^2))*
        (theta^2/2*M2+theta*(C*theta^3/6)*M1+(C*theta^3/6)^2/2*M0) =
    Real.exp (-s^2/2-(Q/V^2)*s^4)-
      Real.exp (-(R/V)*s^2)*
        ((M2/(2*V))*s^2+(C*M1/(6*V^2))*s^4+(C^2*M0/(72*V^3))*s^6)
  have hs2 : s^2=V*theta^2 := by
    dsimp [s]
    rw [mul_pow,Real.sq_sqrt hV.le]
  have hs4 : s^4=V^2*theta^4 := by
    calc
      _ = (s^2)^2 := by ring
      _ = _ := by rw [hs2]; ring
  have hs6 : s^6=V^3*theta^6 := by
    calc
      _ = (s^2)^3 := by ring
      _ = _ := by rw [hs2]; ring
  have h1 : -s^2/2-(Q/V^2)*s^4 = -(V*theta^2/2+Q*theta^4) := by
    rw [hs2,hs4]
    field_simp [hV.ne']
    ring
  have h2 : -(R/V)*s^2 = -(R*theta^2) := by
    rw [hs2]
    field_simp [hV.ne']
  have h3 : (M2/(2*V))*s^2+(C*M1/(6*V^2))*s^4+(C^2*M0/(72*V^3))*s^6 =
      theta^2/2*M2+theta*(C*theta^3/6)*M1+(C*theta^3/6)^2/2*M0 := by
    rw [hs2,hs4,hs6]
    field_simp [hV.ne']
    ring
  rw [h1,h2,h3]

end
end Swarm.BBFM7.TwoLayerSignedPolar
#print axioms Swarm.BBFM7.TwoLayerSignedPolar.literal_two_layer_weighted_polar_lower
#print axioms Swarm.BBFM7.TwoLayerSignedPolar.actual_large_shift_low_phase
#print axioms Swarm.BBFM7.TwoLayerSignedPolar.normalize_signed_payment
