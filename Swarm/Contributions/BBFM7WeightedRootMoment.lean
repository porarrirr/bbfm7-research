import Swarm.Contributions.BBFM7WeightedRootCurvature

/-! Connect the modified geometric excess moments to the original
source joint expectation, including its normalizing mass. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.WeightedRootCurvature

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open LiteralDyadicPaths AdaptivePhase JointLiteralPayoff

noncomputable section

theorem pathPay_const (r : ℕ → ℝ) (d m a b w : ℕ) (c : ℝ) :
    pathPay r d m a b w (fun _ => c) = c*cutMass r d m b a w := by
  simpa only [mul_one, pathPay_one] using
    pathPay_scale r d m a b w c (fun _ => 1)

/-- Reflection from the literal block index to excess over the minimum
lag, for the modified law itself. -/
theorem pathPay_root (r : ℕ → ℝ) (d m a b w : ℕ)
    (ha : a ≤ m) (hb : b ≤ a) (F : ℕ → ℝ) :
    pathPay r (d+1) m a b w (fun l => F (l 0)) =
      r w^(m-a)*weighted (modifiedExcess r d m a b w)
        (fun e => F (m-a+e)) (a-b+1) := by
  have hreflect : weighted (modifiedExcess r d m a b w)
        (fun e => F (m-a+e)) (a-b+1) =
      ∑ j ∈ range (a-b+1),
        modifiedExcess r d m a b w (a-b+1-1-j) *
          F (m-a+(a-b+1-1-j)) := by
    unfold weighted
    exact (sum_range_reflect
      (fun e => modifiedExcess r d m a b w e * F (m-a+e)) (a-b+1)).symm
  rw [pathPay, hreflect, mul_sum, show a+1-b=a-b+1 by omega]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have he : a-b-j ≤ a-b := by omega
  simp only [consLag]
  rw [pathPay_const, cutMass_zero_lo,
    show a-b+1-1-j=a-b-j by omega, modifiedExcess, ite_eq_left he,
    show a-(a-b-j)=b+j by omega,
    show m-a+(a-b-j)=m-(b+j) by omega]
  have hp : r w^(m-(b+j)) = r w^(m-a)*r w^(a-b-j) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp]
  ring

def rootDeficit (z : ℝ) : ℝ := 2*(prob z-prob (z^2))

theorem rootDeficit_payments (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ rootDeficit z ∧ rootDeficit z*rho z ≤ 1-rho z ∧
      rootDeficit z*(1+rho z) ≤ 2*(1-rho z) := by
  let p := prob z
  let r := rho z
  let A := rootDeficit z
  have hp := prob_pos z hz
  have hr0 : 0 < r := by dsimp [r, rho]; positivity
  have hr1 : 0 < 1-r := sub_pos.mpr (rho_lt_one z hz)
  have hA : 0 ≤ A := by
    dsimp [A, rootDeficit]
    linarith only [prob_square_le z hz hz1]
  have he : A*r = (1-r)*(1-2*p) := by
    dsimp [A, r, p, rootDeficit, prob, rho]
    field_simp
    ring
  have hr : r = 1-2*p*(1-p) := rho_prob z hz
  have h1 : A*r ≤ 1-r := by
    nlinarith only [he, mul_nonneg hr1.le hp.le]
  have hx : (1-2*p)*(1+r) ≤ 2*r := by
    nlinarith only [hr, mul_nonneg hp.le (add_nonneg hp.le hr0.le)]
  have h2 : A*(1+r) ≤ 2*(1-r) := by
    apply le_of_mul_le_mul_left _ hr0
    calc
      r*(A*(1+r)) = (A*r)*(1+r) := by ring
      _ = (1-r)*((1-2*p)*(1+r)) := by rw [he]; ring
      _ ≤ (1-r)*(2*r) := mul_le_mul_of_nonneg_left hx hr1.le
      _ = _ := by ring
  exact ⟨hA, h1, h2⟩

/-- Reweight by the reciprocal tangent bound 1/(1-u*(1-r)).
The old centered relative-moment inequalities survive with inflation
K=1/(1-u), including their cancellation term. -/
theorem ratio_inflation (r A u : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hA : 0 ≤ A) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hfirst : A*r ≤ 1-r) (hsecond : A*(1+r) ≤ 2*(1-r)) :
    let R := r/(1-u*(1-r))
    let K := 1/(1-u)
    0 ≤ R ∧ R < 1 ∧ 1 ≤ K ∧
      A*R ≤ K*(1-R) ∧ A*(1+R) ≤ 2*K*(1-R) := by
  dsimp only
  let D := 1-u*(1-r)
  let R := r/D
  let K := 1/(1-u)
  change 0 ≤ R ∧ R < 1 ∧ 1 ≤ K ∧
    A*R ≤ K*(1-R) ∧ A*(1+R) ≤ 2*K*(1-R)
  have hU : 0 < 1-u := sub_pos.mpr hu1
  have hD : 0 < D := by
    dsimp [D]
    nlinarith only [hu1, mul_nonneg hu0 hr0]
  have hD1 : D ≤ 1 := by
    dsimp [D]
    linarith only [mul_nonneg hu0 (sub_nonneg.mpr hr1.le)]
  have hR : 1-R = (1-u)*(1-r)/D := by
    dsimp [R, D] at *
    field_simp [hD.ne']
    ring
  have hK : 1 ≤ K := by
    dsimp [K]
    exact (le_div_iff₀ hU).2 (by linarith)
  have hcancel : K*(1-R) = (1-r)/D := by
    rw [hR]
    dsimp [K]
    field_simp [hU.ne', hD.ne']
  refine ⟨div_nonneg hr0 hD.le, sub_pos.mp (by rw [hR]; positivity), hK, ?_, ?_⟩
  · rw [hcancel]
    dsimp [R]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hfirst hD.le
  · calc
      A*(1+R) = A*(D+r)/D := by dsimp [R]; field_simp [hD.ne']
      _ ≤ A*(1+r)/D := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by simpa [add_comm] using add_le_add_right hD1 r) hA) hD.le
      _ ≤ (2*(1-r))/D := div_le_div_of_nonneg_right hsecond hD.le
      _ = 2*K*(1-R) := by
        rw [show 2*K*(1-R)=2*(K*(1-R)) by ring,hcancel]
        ring

/-- Actual root centered-square payment under arbitrary positive
suffix reweighting, provided only its root factor is the indicated
tangent reciprocal. The actual source law is still jointExpect. -/
theorem actual_weighted_root_square (d m : ℕ) (z u : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hd : m < 2^(d+1)) (s : ℕ → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hroot : s 1 = 1/(1-u*(1-rho z))) :
    let K := 1/(1-u)
    jointExpect (d+1) m m 0 z
      (fun l => weightProd s (d+1) 1 l*(rootDeficit z*(l 0:ℝ)-1)^2) ≤
      (1+2*(K-1)*K)*jointExpect (d+1) m m 0 z (weightProd s (d+1) 1) := by
  dsimp only
  let K := 1/(1-u)
  let r : ℕ → ℝ := fun i => tiltRatio z i*s i
  let A := rootDeficit z
  let C := cutMass (tiltRatio z) (d+1) m 0 m 1
  have hC : 0 < C := literal_cut_pos (tiltRatio z)
    (fun i => by unfold tiltRatio; positivity) _ _ _ _ _ (by omega)
  have hr : ∀ i, 0 ≤ r i := fun i =>
    mul_nonneg (tiltRatio_nonneg z hz.le i) (hs i)
  have hr1 : r 1 = rho z/(1-u*(1-rho z)) := by
    dsimp [r]
    rw [hroot]
    simp only [tiltRatio, rho, Nat.mul_one, pow_one, div_eq_mul_inv, one_mul]
  have hA := rootDeficit_payments z hz hz1
  change 0 ≤ A ∧ A*rho z ≤ 1-rho z ∧ A*(1+rho z) ≤ 2*(1-rho z) at hA
  have hi := ratio_inflation (rho z) A u (rho_nonneg z) (rho_lt_one z hz)
    hA.1 hu0 hu1 hA.2.1 hA.2.2
  dsimp only at hi
  rw [← hr1] at hi
  change 0 ≤ r 1 ∧ r 1 < 1 ∧ 1 ≤ K ∧
    A*r 1 ≤ K*(1-r 1) ∧ A*(1+r 1) ≤ 2*K*(1-r 1) at hi
  have hpay := modified_centered_square r hr d m m 0 1 A K
    hi.2.1 hA.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2
  simp only [Nat.sub_zero] at hpay
  have hn := actual_reweighted_payoff z hz.le s (d+1) m m 0 1 hd le_rfl
    (by omega) (fun l => (A*(l 0:ℝ)-1)^2)
  have hZ := actual_reweighted_payoff z hz.le s (d+1) m m 0 1 hd le_rfl
    (by omega) (fun _ => 1)
  simp only [pow_one, mul_one] at hn hZ
  change C*jointExpect (d+1) m m 0 z
    (fun l => weightProd s (d+1) 1 l*(A*(l 0:ℝ)-1)^2) =
      pathPay r (d+1) m m 0 1 (fun l => (A*(l 0:ℝ)-1)^2) at hn
  change C*jointExpect (d+1) m m 0 z (weightProd s (d+1) 1) =
    pathPay r (d+1) m m 0 1 (fun _ => 1) at hZ
  have hnpay : pathPay r (d+1) m m 0 1 (fun l => (A*(l 0:ℝ)-1)^2) =
      r 1^(m-m)*weighted (modifiedExcess r d m m 0 1)
        (fun e => (A*((m-m+e:ℕ):ℝ)-1)^2) (m-0+1) :=
    pathPay_root r d m m 0 1 le_rfl (by omega) (fun x => (A*x-1)^2)
  rw [hnpay] at hn
  have hzpay : pathPay r (d+1) m m 0 1 (fun _ => 1) =
      r 1^(m-m)*weighted (modifiedExcess r d m m 0 1) (fun _ => 1) (m-0+1) :=
    pathPay_root r d m m 0 1 le_rfl (by omega) (fun _ => 1)
  rw [hzpay] at hZ
  simp only [Nat.sub_self, Nat.sub_zero, zero_add, pow_zero, one_mul] at hn hZ
  change jointExpect (d+1) m m 0 z
    (fun l => weightProd s (d+1) 1 l*(A*(l 0:ℝ)-1)^2) ≤
      (1+2*(K-1)*K)*jointExpect (d+1) m m 0 z (weightProd s (d+1) 1)
  apply le_of_mul_le_mul_left _ hC
  rw [hn, show C*((1+2*(K-1)*K)*jointExpect (d+1) m m 0 z (weightProd s (d+1) 1)) =
      (1+2*(K-1)*K)*(C*jointExpect (d+1) m m 0 z (weightProd s (d+1) 1)) by ring, hZ]
  exact hpay

#print axioms pathPay_root
#print axioms ratio_inflation
#print axioms actual_weighted_root_square

end
end Swarm.BBFM7.WeightedRootCurvature
