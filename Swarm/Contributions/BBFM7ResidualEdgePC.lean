import Swarm.Contributions.BBFM7CubicEdge
import BBFM.Binary.Positivity
import BBFM.Binary.PowerConcavity
import Swarm.Contributions.BBFM7ResidualSlopeReduction
import Swarm.Contributions.BBFM7ReverseBernoulli

open Polynomial Finset BinaryResearch BinaryShape
open Swarm.BBFM7.UniformEdge Swarm.BBFM7.BinomialMoments

namespace Swarm.BBFM7.ResidualEdgePC

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-- Retain a quantitative margin after inverse Bernoulli smoothing. The
three coefficients are scaled by the same positive factor. -/
theorem scaled_pc (K t M a b c S : ℚ)
    (hK : 3 ≤ K) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hbudget : 32*K*t ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hS : 0 ≤ S)
    (hmid : (1-4*t)*S ≤ b)
    (hcross : a*c ≤ (1-1/K)*S^2)
    (htop : K*(b*c) ≤ 3*M*S^2) :
    (b-a)*(c-b) ≤ (4*M+2)*(b^2-a*c) := by
  have hKpos : 0 < K := by linarith
  have hb : 0 ≤ b := ha.trans hab
  have hsmall : 4*t ≤ 1 := by
    nlinarith only [hbudget, mul_nonneg (show 0 ≤ K-3 by linarith) ht]
  have hl : 0 ≤ (1-4*t)*S := mul_nonneg (by linarith) hS
  have hsq : ((1-4*t)*S)^2 ≤ b^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmid) (add_nonneg hb hl)]
  have hi : K*(1/K)=1 := by field_simp [ne_of_gt hKpos] <;> ring
  have hf : 3 ≤ 4*K*((1-4*t)^2-(1-1/K)) := by
    nlinarith only [hi,hbudget,mul_nonneg hKpos.le (sq_nonneg t)]
  have hD0 : ((1-4*t)^2-(1-1/K))*S^2 ≤ b^2-a*c := by
    nlinarith only [hsq,hcross]
  have hD1 := mul_le_mul_of_nonneg_left hD0 (show 0 ≤ 4*K by positivity)
  have hD2 := mul_le_mul_of_nonneg_right hf (sq_nonneg S)
  have hD : 3*S^2 ≤ 4*K*(b^2-a*c) := by nlinarith only [hD1,hD2]
  have hDnn : 0 ≤ b^2-a*c := by
    by_contra! hn
    have hh := mul_neg_of_pos_of_neg (show 0 < 4*K by positivity) hn
    nlinarith only [hh,hD,sq_nonneg S]
  have hmul := mul_le_mul_of_nonneg_left hD hM
  have hbc : K*(b*c) ≤ K*((4*M+2)*(b^2-a*c)) := by
    nlinarith only [hmul,htop,mul_nonneg (show 0 ≤ 2*K by positivity) hDnn]
  have hbcright : (b*c)*K ≤ ((4*M+2)*(b^2-a*c))*K := by
    calc
      (b*c)*K = K*(b*c) := by ring
      _ ≤ K*((4*M+2)*(b^2-a*c)) := hbc
      _ = ((4*M+2)*(b^2-a*c))*K := by ring
  have hbc' := (mul_le_mul_iff_left₀ hKpos).mp hbcright
  have hprod : (b-a)*(c-b) ≤ b*c := by
    nlinarith only [mul_nonneg hb (sub_nonneg.mpr hab),mul_nonneg ha hc]
  exact hprod.trans hbc'

/-- Upper ratio for the actual weighted binomial moments; monotonicity
of the weights is not needed for this direction. -/
lemma scaledMoment_upper_step (m r : ℕ) (w : ℕ → ℚ)
    (hw : ∀ j, 0 ≤ w j) :
    ((r:ℚ)+1)*scaledMoment m (r+1) w ≤ 2*(m:ℚ)*scaledMoment m r w := by
  have h : ((r:ℚ)+1)*binomialMoment m (r+1) w ≤
      (m:ℚ)*binomialMoment m r w := by
    unfold binomialMoment
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro j hj
    have hjm : j ≤ m := by have := mem_range.mp hj; omega
    by_cases hr : r ≤ j
    · have hs := choose_step_cast j r hr
      have hsub : (j:ℚ)-r ≤ m := by
        have h' : (j:ℚ) ≤ m := by exact_mod_cast hjm
        linarith [show 0 ≤ (r:ℚ) by positivity]
      have hh := mul_le_mul_of_nonneg_left hsub
        (show 0 ≤ (j.choose r:ℚ) by positivity)
      have hh' := mul_le_mul_of_nonneg_right hh (hw j)
      have hs' := congrArg (fun x : ℚ => x*w j) hs
      unfold chooseQ
      nlinarith only [hh',hs']
    · have hz : j.choose (r+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
      simp only [chooseQ,hz,Nat.cast_zero,zero_mul,mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hw j))
  have hs := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(2:ℚ)^r by positivity)
  unfold scaledMoment
  rw [pow_succ]
  nlinarith only [hs]

noncomputable def residualQ (m k : ℕ) : ℚ := (residual (2*m)).coeff k

lemma residualQ_nonneg (m k : ℕ) (hm : 24 ≤ m) : 0 ≤ residualQ m k := by
  unfold residualQ
  exact_mod_cast (strong_even m hm).residualShape.nonneg k

/-- Below the correction index the inverse Bernoulli identity is exact. -/
lemma residualQ_step (m r : ℕ) (hr : r+1 < center (2*m)) :
    residualQ m (r+1)+residualQ m r=sourceCoeff m (r+1) := by
  have h := congrArg (fun P : ℤ[X] => P.coeff (r+1)) (residual_identity (2*m))
  have hne : r+1 ≠ center (2*m) := by omega
  have hne' : center (2*m) ≠ r+1 := Ne.symm hne
  simp only [add_mul,one_mul,coeff_add,coeff_X_mul,coeff_sub,coeff_C_mul,
    coeff_X_pow,hne,hne',if_false,mul_zero,sub_zero] at h
  unfold residualQ sourceCoeff
  exact_mod_cast h

lemma residualQ_le_source (m r : ℕ) (hm : 24 ≤ m)
    (hr : r < center (2*m)) : residualQ m r ≤ sourceCoeff m r := by
  cases r with
  | zero =>
    unfold residualQ sourceCoeff
    rw [residual_coeff_zero _ (by omega),numB_coeff_zero]
  | succ r =>
    have h := residualQ_step m r hr
    linarith only [h,residualQ_nonneg m r hm]

/-- Direct quantitative lower-edge theorem for the residual invariant
required by the doubled-PC terminal reduction. No variation assumption. -/
theorem residual_pc_cubic_edge (m k : ℕ) (hk : 1 ≤ k)
    (hm : 32*(k+2)^3 ≤ m) :
    PowerConcaveAt (4*(m:ℤ)+2)
      ((residual (2*m)).coeff (k-1))
      ((residual (2*m)).coeff k)
      ((residual (2*m)).coeff (k+1)) := by
  let K : ℚ := (k+2:ℕ)
  let M : ℚ := m
  let t : ℚ := K^2/M
  let q : ℚ := 1-3*t
  let S : ℚ := sourceMoment m k
  have hK : 3 ≤ K := by dsimp [K]; exact_mod_cast (show 3 ≤ k+2 by omega)
  have hKpos : 0 < K := by linarith
  have hpow : k+2 ≤ (k+2)^3 := by
    calc
      k+2 ≤ (k+2)*1 := by simp
      _ ≤ (k+2)*(k+2)^2 := Nat.mul_le_mul_left _ (by
        have hp : 0 < (k+2)^2 := by positivity
        omega)
      _ = _ := by ring
  have hm24 : 24 ≤ m := by omega
  have hM : 0 < M := by dsimp [M]; exact_mod_cast (show 0 < m by omega)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hbudget : 32*K*t ≤ 1 := by
    have h := (show (32:ℚ)*K^3 ≤ M by dsimp [K,M]; exact_mod_cast hm)
    dsimp [t]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hM).mpr
    nlinarith only [h]
  have hq : 0 < q := by
    dsimp [q]
    nlinarith only [hbudget,mul_nonneg (show 0 ≤ K-3 by linarith) ht]
  have hcenter : k+1 < center (2*m) := by
    rw [center_double]
    omega
  have henv (r : ℕ) (hr : r ≤ k+1) : q*sourceCoeff m r ≤ sourceMoment m r := by
    have h := (cubicEnvelope_all m k hk (by omega) r hr).2
    dsimp [q,t,K,M]
    convert h using 1 <;> ring
  have hupper (r : ℕ) (hr : r ≤ k+1) : q*residualQ m r ≤ sourceMoment m r :=
    (mul_le_mul_of_nonneg_left (residualQ_le_source m r hm24 (by omega)) hq.le).trans (henv r hr)
  have hS : 0 ≤ S := scaledMoment_nonneg m k _ sourceWeight_nonneg
  have hprev : sourceMoment m (k-1) ≤ (K/M)*S := by
    have h := moment_drop_bound m k 1 K (by omega) (by omega) hk
      (by dsimp [K]; push_cast; linarith) sourceWeight sourceWeight_mono (sourceWeight_nonneg 0)
    have hscale := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℚ)^(k-1) by positivity)
    have hk' : k-1+1=k := by omega
    unfold sourceMoment scaledMoment
    change (2:ℚ)^(k-1)*binomialMoment m (k-1) sourceWeight ≤
      (K/M)*((2:ℚ)^k*binomialMoment m k sourceWeight)
    have hpow2 : (2:ℚ)^k = 2*(2:ℚ)^(k-1) := by
      calc
        _ = (2:ℚ)^(k-1+1) := by rw [hk']
        _ = _ := by rw [pow_succ]; ring
    rw [hpow2]
    dsimp [M]
    simp only [pow_one] at hscale
    calc
      (2:ℚ)^(k-1)*binomialMoment m (k-1) sourceWeight ≤
          2^(k-1)*(2*K/↑m*binomialMoment m k sourceWeight) := hscale
      _ = (K/↑m)*(2*2^(k-1)*binomialMoment m k sourceWeight) := by ring
  have hKt : K/M ≤ t := by
    dsimp [t]
    apply div_le_div_of_nonneg_right _ hM.le
    nlinarith only [mul_nonneg hKpos.le (show 0 ≤ K-1 by linarith)]
  have hrel : residualQ m k+residualQ m (k-1)=sourceCoeff m k := by
    have h := residualQ_step m (k-1) (by omega)
    rwa [show k-1+1=k by omega] at h
  have hlow := mul_le_mul_of_nonneg_left (sourceMoment_lower m k) hq.le
  have hprior := hupper (k-1) (by omega)
  have hprior' := hprior.trans (hprev.trans (mul_le_mul_of_nonneg_right hKt hS))
  have hmid : (1-4*t)*S ≤ q*residualQ m k := by
    have h := congrArg (fun x : ℚ => q*x) hrel
    change q*S ≤ q*sourceCoeff m k at hlow
    dsimp [q] at hlow h ⊢
    change (1-3*t)*residualQ m (k-1) ≤ t*S at hprior'
    nlinarith only [hlow,h,hprior']
  let a := q*residualQ m (k-1)
  let b := q*residualQ m k
  let c := q*residualQ m (k+1)
  have ha : 0 ≤ a := mul_nonneg hq.le (residualQ_nonneg m _ hm24)
  have hb : 0 ≤ b := mul_nonneg hq.le (residualQ_nonneg m _ hm24)
  have hc : 0 ≤ c := mul_nonneg hq.le (residualQ_nonneg m _ hm24)
  have hab : a ≤ b := by
    apply mul_le_mul_of_nonneg_left _ hq.le
    have h := (strong_even m hm24).residualShape.mono (k-1) (by omega)
    rw [show k-1+1=k by omega] at h
    unfold residualQ
    exact_mod_cast h
  have hcross : a*c ≤ (1-1/K)*S^2 := by
    have hh := mul_le_mul (hupper (k-1) (by omega)) (hupper (k+1) (by omega))
      hc (scaledMoment_nonneg _ _ _ sourceWeight_nonneg)
    change a*c ≤ sourceMoment m (k-1)*sourceMoment m (k+1) at hh
    have hmargin := scaledMoment_margin m (k-1) sourceWeight (by omega)
      sourceWeight_mono (sourceWeight_nonneg 0)
    rw [show k-1+2=k+1 by omega,show k-1+1=k by omega,Nat.cast_sub hk] at hmargin
    have hKval : K=(k:ℚ)+2 := by dsimp [K]; push_cast <;> ring
    change ((k:ℚ)-1+3)*sourceMoment m (k-1)*sourceMoment m (k+1) ≤
      ((k:ℚ)-1+2)*S^2 at hmargin
    have hmargin' : K*(sourceMoment m (k-1)*sourceMoment m (k+1)) ≤ (K-1)*S^2 := by
      rw [hKval]
      nlinarith only [hmargin]
    have hi : K*(1-1/K)=K-1 := by field_simp [ne_of_gt hKpos] <;> ring
    apply (mul_le_mul_iff_right₀ hKpos).mp
    have hh' := mul_le_mul_of_nonneg_left hh hKpos.le
    have hi' := congrArg (fun x : ℚ => x*S^2) hi
    nlinarith only [hh',hmargin',hi']
  have htop : K*(b*c) ≤ 3*M*S^2 := by
    have hh := mul_le_mul (hupper k (by omega)) (hupper (k+1) (by omega)) hc hS
    change b*c ≤ S*sourceMoment m (k+1) at hh
    have hs := scaledMoment_upper_step m k sourceWeight sourceWeight_nonneg
    change ((k:ℚ)+1)*sourceMoment m (k+1) ≤ 2*M*S at hs
    have hKval : K=(k:ℚ)+2 := by dsimp [K]; push_cast <;> ring
    have hKcmp : 2*K ≤ 3*((k:ℚ)+1) := by
      have hk' : (1:ℚ) ≤ k := by exact_mod_cast hk
      linarith
    have h1 := mul_le_mul_of_nonneg_right hs hS
    have h2 := mul_le_mul_of_nonneg_right hKcmp
      (mul_nonneg hS (scaledMoment_nonneg m (k+1) sourceWeight sourceWeight_nonneg))
    have h3 := mul_le_mul_of_nonneg_left hh hKpos.le
    change 2*K*(S*sourceMoment m (k+1)) ≤
      3*(↑k+1)*(S*sourceMoment m (k+1)) at h2
    nlinarith only [h1,h2,h3]
  have hp := scaled_pc K t M a b c S hK ht hM.le hbudget ha hab hc hS hmid hcross htop
  have hq2 : 0 < q^2 := by positivity
  have hp' : q^2*((residualQ m k-residualQ m (k-1))*
      (residualQ m (k+1)-residualQ m k)) ≤
      q^2*((4*M+2)*(residualQ m k^2-residualQ m (k-1)*residualQ m (k+1))) := by
    dsimp [a,b,c] at hp
    nlinarith only [hp]
  have hpcomm : ((residualQ m k-residualQ m (k-1))*
      (residualQ m (k+1)-residualQ m k))*q^2 ≤
      ((4*M+2)*(residualQ m k^2-residualQ m (k-1)*residualQ m (k+1)))*q^2 := by
    calc
      ((residualQ m k-residualQ m (k-1))*(residualQ m (k+1)-residualQ m k))*q^2
          = q^2*((residualQ m k-residualQ m (k-1))*
              (residualQ m (k+1)-residualQ m k)) := by ring
      _ ≤ q^2*((4*M+2)*(residualQ m k^2-
              residualQ m (k-1)*residualQ m (k+1))) := hp'
      _ = ((4*M+2)*(residualQ m k^2-
              residualQ m (k-1)*residualQ m (k+1)))*q^2 := by ring
  have hp'' := (mul_le_mul_iff_left₀ hq2).mp hpcomm
  unfold PowerConcaveAt
  dsimp [M,residualQ] at hp''
  exact_mod_cast hp''

/-- The zero-extended boundary of the required residual invariant. -/
theorem residual_pc_zero (m : ℕ) (hm : 24 ≤ m) :
    PowerConcaveAt (4*(m:ℤ)+2) 0
      ((residual (2*m)).coeff 0) ((residual (2*m)).coeff 1) := by
  have hc : 1 < center (2*m) := by rw [center_double]; omega
  have hq := residualQ_le_source m 1 hm hc
  unfold residualQ sourceCoeff at hq
  have hle : (residual (2*m)).coeff 1 ≤ (numB (2*m)).coeff 1 := by
    exact_mod_cast hq
  have hfirst := numB_first_ratio_bound (2*m)
  have hzero : (residual (2*m)).coeff 0 = (numB (2*m)).coeff 0 := by
    rw [residual_coeff_zero _ (by omega),numB_coeff_zero]
  have hnon := (strong_even m hm).residualShape.nonneg 0
  have hm' : 0 ≤ (m:ℤ) := by positivity
  have hbound : (residual (2*m)).coeff 1 ≤
      (4*(m:ℤ)+3)*(residual (2*m)).coeff 0 := by
    rw [← hzero] at hfirst
    push_cast at hfirst
    nlinarith only [hle,hfirst,mul_nonneg (show 0 ≤ 2*(m:ℤ)+3 by omega) hnon]
  have hh := mul_le_mul_of_nonneg_left hbound hnon
  unfold PowerConcaveAt
  nlinarith only [hh]

/-- Only the complementary lower-half region of the residual PC
obstruction remains; reflection also handles the upper half. -/
theorem residual_pc_of_middle (m : ℕ) (hm : 49 ≤ m)
    (hmid : ∀ k : ℕ, 1 ≤ k → 2*k ≤ 2*center (2*m)-1 →
      m < 32*(k+2)^3 →
      PowerConcaveAt (4*(m:ℤ)+2)
        ((residual (2*m)).coeff (k-1))
        ((residual (2*m)).coeff k)
        ((residual (2*m)).coeff (k+1))) :
    PowerConcave (4*(m:ℤ)+2) (residual (2*m)) := by
  have hc : 0 < center (2*m) := by rw [center_double]; omega
  apply Swarm.BBFM7.ReverseBernoulli.pc_of_lower_symmetric _ _
    (2*center (2*m)-1) (residual_support _) (fun k hk => residual_symmetry _ k hc hk)
  intro k hk
  cases k with
  | zero =>
    change PowerConcaveAt (4*(m:ℤ)+2) (intCoeff (residual (2*m)) (-1))
      (intCoeff (residual (2*m)) 0) (intCoeff (residual (2*m)) 1)
    have hz : intCoeff (residual (2*m)) (-1) = 0 := by
      exact if_neg (by omega)
    rw [hz,show (0:ℤ)=(0:ℕ) by norm_num,intCoeff_nat,
      show (1:ℤ)=(1:ℕ) by norm_num,intCoeff_nat]
    exact residual_pc_zero m (by omega)
  | succ k =>
    rw [show ((k+1:ℕ):ℤ)-1=(k:ℤ) by omega,intCoeff_nat,intCoeff_nat,
      show ((k+1:ℕ):ℤ)+1=((k+1+1:ℕ):ℤ) by omega,intCoeff_nat]
    by_cases hedge : 32*(k+1+2)^3 ≤ m
    · simpa only [Nat.add_sub_cancel] using residual_pc_cubic_edge m (k+1) (by omega) hedge
    · simpa only [Nat.add_sub_cancel] using hmid (k+1) (by omega) hk (by omega)

/-- Existing terminal route with the residual edge and boundary
discharged. This is a conditional reduction, not a terminal proof. -/
theorem revisedConjecture7_of_middle_and_slope
    (hmid : ∀ m : ℕ, 49 ≤ m → ∀ k : ℕ, 1 ≤ k →
      2*k ≤ 2*center (2*m)-1 → m < 32*(k+2)^3 →
      PowerConcaveAt (4*(m:ℤ)+2)
        ((residual (2*m)).coeff (k-1))
        ((residual (2*m)).coeff k)
        ((residual (2*m)).coeff (k+1)))
    (hslope : ∀ m : ℕ, 50 ≤ m → ∀ k : ℕ, 1 ≤ k → k ≤ center (2*m) →
      let A := jump (m-1)*numB (2*(m-1))
      let B := (1+X)^(2*m)*(numB m).comp (X^2)
      2*(A.coeff (k-1)*B.coeff k-B.coeff (k-1)*A.coeff k)*
        (B.coeff (k+1)*A.coeff k-A.coeff (k+1)*B.coeff k) ≤
        (A.coeff k)^2*((B.coeff k)^2-B.coeff (k-1)*B.coeff (k+1))) :
    BBFM.RevisedConjecture7 := by
  apply Swarm.BBFM7.ResidualSlopeReduction.revisedConjecture7_of_residualPC_and_slope
  · intro m hm
    have h := residual_pc_of_middle (m-1) (by omega) (hmid (m-1) (by omega))
    rw [show 4*((m-1:ℕ):ℤ)+2=4*(m:ℤ)-2 by omega] at h
    exact h
  · exact hslope

#print axioms residual_pc_cubic_edge
#print axioms revisedConjecture7_of_middle_and_slope

end Swarm.BBFM7.ResidualEdgePC
