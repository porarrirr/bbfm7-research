import Swarm.Contributions.BBFM7AdaptivePhase
import Mathlib.Tactic

/-! Exact product-reference moments and the signed-square payment. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.AdaptivePhase
open Swarm.BBFM7.LiteralDyadicPaths

noncomputable section

theorem actualLagPay_const_one (r b : ℕ → ℝ) (d m lo a w : ℕ) (x : ℝ) :
    actualLagPay r b (fun _ => 1) d m lo a w x = cutMass r d m lo a w := by
  induction d generalizing m lo a w x with
  | zero => rfl
  | succ d ih =>
    rw [actualLagPay, cutMass, layerMass]
    apply sum_congr rfl
    intro j _
    rw [ih, cutMass_zero_lo]

theorem cutMass_nonneg (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (d m lo a w : ℕ) : 0 ≤ cutMass r d m lo a w := by
  cases d with
  | zero => norm_num [cutMass]
  | succ d =>
    rw [cutMass, layerMass]
    exact sum_nonneg (fun j _ => mul_nonneg (pow_nonneg (hr w) _)
      (mass_nonneg r hr d (m/2) ((lo+j)/2) (2*w)))

theorem actualLagPay_payoff_le (r b : ℕ → ℝ) (F G : ℝ → ℝ)
    (hr : ∀ w, 0 ≤ r w) (hb : ∀ w, 0 ≤ b w)
    (hFG : ∀ x, 0 ≤ x → F x ≤ G x)
    (d m lo a w : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    actualLagPay r b F d m lo a w x ≤ actualLagPay r b G d m lo a w x := by
  induction d generalizing m lo a w x with
  | zero => exact hFG x hx
  | succ d ih =>
    rw [actualLagPay, actualLagPay]
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hr w) _)
    apply ih
    exact add_nonneg hx (mul_nonneg (hb w) (Nat.cast_nonneg _))

theorem refLagPay_payoff_le (ρ b : ℕ → ℝ) (K : ℕ → ℕ → ℕ) (F G : ℝ → ℝ)
    (hρ : ∀ w, 0 ≤ ρ w) (hρ' : ∀ w, ρ w ≤ 1) (hb : ∀ w, 0 ≤ b w)
    (hFG : ∀ x, 0 ≤ x → F x ≤ G x)
    (d m w : ℕ) (p x : ℝ) (hp : 0 ≤ p) (hx : 0 ≤ x) :
    refLagPay ρ b K F d m w p x ≤ refLagPay ρ b K G d m w p x := by
  induction d generalizing m w p x with
  | zero => exact hFG x hx
  | succ d ih =>
    rw [refLagPay, refLagPay]
    apply geoPay_mono _ (hρ w) (hρ' w)
    intro e
    apply ih
    · positivity
    · exact add_nonneg hx (mul_nonneg (hb w) (add_nonneg hp (Nat.cast_nonneg _)))

theorem geoPay_add (ρ : ℝ) (K : ℕ) (f g : ℕ → ℝ) :
    geoPay ρ K (fun e => f e + g e) = geoPay ρ K f + geoPay ρ K g := by
  simp only [geoPay, mul_add, sum_add_distrib]
  ring

theorem geoPay_scale (ρ : ℝ) (K : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    geoPay ρ K (fun e => c*f e) = c*geoPay ρ K f := by
  unfold geoPay
  rw [mul_add, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro e _
    ring
  · ring

def geoMean (ρ : ℝ) (K : ℕ) : ℝ :=
  geoPay ρ K (fun e => (e:ℝ))

def geoVar (ρ : ℝ) (K : ℕ) : ℝ :=
  geoPay ρ K (fun e => ((e:ℝ)-geoMean ρ K)^2)

/-- Exact variance addition for one independent reference innovation.
No inequality or approximation is used in the signed cross term. -/
theorem geoPay_affine_square (ρ : ℝ) (K : ℕ) (A a c : ℝ) :
    geoPay ρ K (fun e => A+(a+c*(e:ℝ))^2) =
      A+(a+c*geoMean ρ K)^2+c^2*geoVar ρ K := by
  let μ := geoMean ρ K
  have hc : geoPay ρ K (fun e => (e:ℝ)-μ) = 0 := by
    simp only [sub_eq_add_neg]
    rw [geoPay_add, geoPay_const]
    change μ + -μ = 0
    ring
  calc
    _ = geoPay ρ K (fun e => (A+(a+c*μ)^2) +
          (2*(a+c*μ)*c)*((e:ℝ)-μ) + c^2*((e:ℝ)-μ)^2) := by
      apply congrArg (geoPay ρ K)
      funext e
      ring
    _ = geoPay ρ K (fun _ => A+(a+c*μ)^2) +
        geoPay ρ K (fun e => (2*(a+c*μ)*c)*((e:ℝ)-μ)) +
        geoPay ρ K (fun e => c^2*((e:ℝ)-μ)^2) := by
      rw [geoPay_add, geoPay_add]
    _ = _ := by
      rw [geoPay_const, geoPay_scale, geoPay_scale, hc]
      change A+(a+c*μ)^2+(2*(a+c*μ)*c)*0+
        c^2*geoVar ρ K = _
      ring

def lagCoeff (b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | d+1, w => b w + lagCoeff b d (2*w)/2

def refOffset (ρ b : ℕ → ℝ) (K : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | d+1, m, w =>
    refOffset ρ b K d (m/2) (2*w) + lagCoeff b d (2*w)/2 +
      lagCoeff b (d+1) w * geoMean (ρ w) (K m w)

def refVariance (ρ b : ℕ → ℝ) (K : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | d+1, m, w =>
    refVariance ρ b K d (m/2) (2*w) +
      (lagCoeff b (d+1) w)^2 * geoVar (ρ w) (K m w)

/-- The full signed quadratic reference expectation, exactly evaluated
by backward affine coefficients, means and variances. -/
theorem refLagPay_square (ρ b : ℕ → ℝ) (K : ℕ → ℕ → ℕ) (A h : ℝ)
    (d m w : ℕ) (p x : ℝ) :
    refLagPay ρ b K (fun y => A+(y-h)^2) d m w p x =
      A+(x-h+lagCoeff b d w*p+refOffset ρ b K d m w)^2+
        refVariance ρ b K d m w := by
  induction d generalizing m w p x with
  | zero => simp [refLagPay, lagCoeff, refOffset, refVariance]
  | succ d ih =>
    let c := lagCoeff b d (2*w)
    let o := refOffset ρ b K d (m/2) (2*w)
    let v := refVariance ρ b K d (m/2) (2*w)
    let C := b w+c/2
    calc
      _ = geoPay (ρ w) (K m w) (fun e =>
          A+v+(x-h+c/2+o+C*p+C*(e:ℝ))^2) := by
        rw [refLagPay]
        apply congrArg (geoPay (ρ w) (K m w))
        funext e
        rw [ih]
        dsimp [c, o, v, C]
        ring
      _ = A+v+(x-h+c/2+o+C*p+C*geoMean (ρ w) (K m w))^2+
          C^2*geoVar (ρ w) (K m w) :=
        geoPay_affine_square (ρ w) (K m w) (A+v) (x-h+c/2+o+C*p) C
      _ = _ := by
        simp only [lagCoeff, refOffset, refVariance]
        dsimp [c, o, v, C]
        ring

/-- Actual signed-square payment with the explicit independent-reference
variance, not an assumption of independent literal path lags. The bound
is unnormalized and therefore valid even when the source mass is zero. -/
theorem actual_signed_square (r ρ b : ℕ → ℝ) (K : ℕ → ℕ → ℕ)
    (hr : ∀ w, 0 ≤ r w) (hρ : ∀ w, 0 ≤ ρ w) (hρ' : ∀ w, ρ w ≤ 1)
    (hdom : ∀ w, r w ≤ ρ w ∨ ρ w = 1)
    (hb : ∀ w, 0 ≤ b w) (hK : ∀ m w, m ≤ K m w)
    (d m lo a w : ℕ) (p x h : ℝ) (ha : a ≤ m) (hlo : lo ≤ a)
    (hp : ((m-a : ℕ) : ℝ) ≤ p) (hx : 0 ≤ x) :
    actualLagPay r b (fun y => (h-y)^2) d m lo a w x ≤
      cutMass r d m lo a w *
        (h^2+(x-h+lagCoeff b d w*p+refOffset ρ b K d m w)^2+
          refVariance ρ b K d m w) := by
  have hp0 : 0 ≤ p := (Nat.cast_nonneg _).trans hp
  have h0 := actualLagPay_payoff_le r b (fun y => (h-y)^2) (signedPay h)
    hr hb (fun y hy => signedPay_envelope h y y hy le_rfl) d m lo a w x hx
  have h1 := actual_lag_compare r ρ b K (signedPay h) hr hρ hρ' hdom hb hK
    (signedPay_mono h) d m lo a w p x ha hlo hp
  have h2 := refLagPay_payoff_le ρ b K (signedPay h) (fun y => h^2+(y-h)^2)
    hρ hρ' hb (signedPay_upper h) d m w p x hp0 hx
  rw [refLagPay_square] at h2
  exact h0.trans (h1.trans (mul_le_mul_of_nonneg_left h2
    (cutMass_nonneg r hr d m lo a w)))

/-- Specialization to the exact modulus-reweighted path ratios of #160,
with the positive-core root deletion. -/
theorem modulus_root_signed_square (t : ℂ) (ρ b : ℕ → ℝ)
    (K : ℕ → ℕ → ℕ) (hρ : ∀ w, 0 ≤ ρ w) (hρ' : ∀ w, ρ w ≤ 1)
    (hdom : ∀ w, factorRatio (complexA t) (complexB t) w ≤ ρ w ∨ ρ w = 1)
    (hb : ∀ w, 0 ≤ b w) (hK : ∀ m w, m ≤ K m w)
    (d m : ℕ) (hm : 1 ≤ m) (h : ℝ) :
    actualLagPay (factorRatio (complexA t) (complexB t)) b (fun y => (h-y)^2)
        (d+1) m 1 m 1 0 ≤
      cutMass (factorRatio (complexA t) (complexB t)) (d+1) m 1 m 1 *
        (h^2+(0-h+lagCoeff b (d+1) 1*0+refOffset ρ b K (d+1) m 1)^2+
          refVariance ρ b K (d+1) m 1) := by
  apply actual_signed_square _ _ _ _ (complex_ratio_nonneg t) hρ hρ' hdom hb hK
    (d+1) m 1 m 1 0 0 h le_rfl hm (by simp) le_rfl

/-- Allow outward interval upper bounds on each nonnegative phase
coefficient without replacing the true signed square by a nonmonotone
payoff. -/
theorem actualLagPay_weights_le (r b B : ℕ → ℝ) (F : ℝ → ℝ)
    (hr : ∀ w, 0 ≤ r w) (hb : ∀ w, b w ≤ B w) (hF : Monotone F)
    (d m lo a w : ℕ) (x X : ℝ) (hx : x ≤ X) :
    actualLagPay r b F d m lo a w x ≤ actualLagPay r B F d m lo a w X := by
  induction d generalizing m lo a w x X with
  | zero => exact hF hx
  | succ d ih =>
    rw [actualLagPay, actualLagPay]
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hr w) _)
    apply ih
    exact add_le_add hx (mul_le_mul_of_nonneg_right (hb w) (Nat.cast_nonneg _))

theorem actual_signed_square_upper (r ρ b B : ℕ → ℝ) (K : ℕ → ℕ → ℕ)
    (hr : ∀ w, 0 ≤ r w) (hρ : ∀ w, 0 ≤ ρ w) (hρ' : ∀ w, ρ w ≤ 1)
    (hdom : ∀ w, r w ≤ ρ w ∨ ρ w = 1)
    (hb : ∀ w, 0 ≤ b w) (hB : ∀ w, b w ≤ B w)
    (hK : ∀ m w, m ≤ K m w)
    (d m lo a w : ℕ) (p x X h : ℝ) (ha : a ≤ m) (hlo : lo ≤ a)
    (hp : ((m-a : ℕ) : ℝ) ≤ p) (hx : 0 ≤ x) (hX : x ≤ X) :
    actualLagPay r b (fun y => (h-y)^2) d m lo a w x ≤
      cutMass r d m lo a w *
        (h^2+(X-h+lagCoeff B d w*p+refOffset ρ B K d m w)^2+
          refVariance ρ B K d m w) := by
  have hb' : ∀ w, 0 ≤ B w := fun w => (hb w).trans (hB w)
  have hp0 : 0 ≤ p := (Nat.cast_nonneg _).trans hp
  have h0 := actualLagPay_payoff_le r b (fun y => (h-y)^2) (signedPay h)
    hr hb (fun y hy => signedPay_envelope h y y hy le_rfl) d m lo a w x hx
  have hm := actualLagPay_weights_le r b B (signedPay h) hr hB
    (signedPay_mono h) d m lo a w x X hX
  have h1 := actual_lag_compare r ρ B K (signedPay h) hr hρ hρ' hdom hb' hK
    (signedPay_mono h) d m lo a w p X ha hlo hp
  have h2 := refLagPay_payoff_le ρ B K (signedPay h) (fun y => h^2+(y-h)^2)
    hρ hρ' hb' (signedPay_upper h) d m w p X hp0 (hx.trans hX)
  rw [refLagPay_square] at h2
  exact h0.trans (hm.trans (h1.trans (mul_le_mul_of_nonneg_left h2
    (cutMass_nonneg r hr d m lo a w))))


/-- Raw second moment of the capped geometric distribution. -/
def geoSecond (ρ : ℝ) (K : ℕ) : ℝ :=
  geoPay ρ K (fun e => (e:ℝ)^2)

theorem geoMean_succ (ρ : ℝ) (K : ℕ) :
    geoMean ρ (K+1) = geoMean ρ K + ρ^(K+1) := by
  unfold geoMean
  rw [geoPay_tail, geoPay_tail, sum_range_succ]
  push_cast
  ring

theorem geoSecond_succ (ρ : ℝ) (K : ℕ) :
    geoSecond ρ (K+1) = geoSecond ρ K + ρ^(K+1)*(2*(K:ℝ)+1) := by
  unfold geoSecond
  rw [geoPay_tail, geoPay_tail, sum_range_succ]
  push_cast
  ring

/-- Denominator-cleared mean formula, valid even at rho=1. -/
theorem geoMean_closed_mul (ρ : ℝ) (K : ℕ) :
    (1-ρ)*geoMean ρ K = ρ*(1-ρ^K) := by
  induction K with
  | zero => simp [geoMean, geoPay]
  | succ K ih =>
    simp only [geoMean_succ, pow_succ]
    calc
      _ = (1-ρ)*geoMean ρ K + (1-ρ)*(ρ^K*ρ) := by ring
      _ = _ := by rw [ih]; ring

/-- Denominator-cleared raw second moment formula used in #160. -/
theorem geoSecond_closed_mul (ρ : ℝ) (K : ℕ) :
    (1-ρ)^2*geoSecond ρ K =
      ρ*((1+ρ)-((2*(K:ℝ)+1)-(2*(K:ℝ)-1)*ρ)*ρ^K) := by
  induction K with
  | zero => simp [geoSecond, geoPay]
  | succ K ih =>
    simp only [geoSecond_succ, pow_succ, Nat.cast_succ]
    calc
      _ = (1-ρ)^2*geoSecond ρ K +
          (1-ρ)^2*(ρ^K*ρ*(2*(K:ℝ)+1)) := by ring
      _ = _ := by rw [ih]; ring

theorem geoMean_closed (ρ : ℝ) (K : ℕ) (h : ρ ≠ 1) :
    geoMean ρ K = ρ*(1-ρ^K)/(1-ρ) := by
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm h))).mpr
  rw [mul_comm]
  exact geoMean_closed_mul ρ K

theorem geoSecond_closed (ρ : ℝ) (K : ℕ) (h : ρ ≠ 1) :
    geoSecond ρ K =
      ρ*((1+ρ)-((2*(K:ℝ)+1)-(2*(K:ℝ)-1)*ρ)*ρ^K)/(1-ρ)^2 := by
  apply (eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm h)))).mpr
  rw [mul_comm]
  exact geoSecond_closed_mul ρ K

theorem geoVar_eq_second_sub (ρ : ℝ) (K : ℕ) :
    geoVar ρ K = geoSecond ρ K - (geoMean ρ K)^2 := by
  unfold geoVar
  calc
    _ = geoPay ρ K (fun e => (e:ℝ)^2 + (-2*geoMean ρ K)*(e:ℝ) +
          (geoMean ρ K)^2) := by
      apply congrArg (geoPay ρ K)
      funext e
      ring
    _ = _ := by
      rw [geoPay_add, geoPay_add, geoPay_scale, geoPay_const]
      change geoSecond ρ K + (-2*geoMean ρ K)*geoMean ρ K +
        (geoMean ρ K)^2 = _
      ring

theorem geoPay_one (K : ℕ) (f : ℕ → ℝ) : geoPay 1 K f = f K := by
  simp [geoPay]


end

#print axioms geoSecond_closed
#print axioms geoVar_eq_second_sub
#print axioms actual_signed_square_upper
#print axioms actualLagPay_const_one
#print axioms refLagPay_square
#print axioms actual_signed_square
#print axioms modulus_root_signed_square

end Swarm.BBFM7.AdaptivePhase
