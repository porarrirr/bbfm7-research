import Swarm.Contributions.BBFM7ActualGaussianIntegral
import Swarm.Contributions.BBFM7AllTiltDisplacement
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! Recover angular damping from the same literal source law using a joint
quadratic exponential envelope. Integrate the envelope as a sum of Gaussian
moments, rather than replacing the recovered exponential by a slab endpoint.
The finite interval arithmetic and full signed-curvature endpoint remain
separate proof obligations. -/

open Finset MeasureTheory Set
open scoped BigOperators

namespace Swarm.BBFM7.IntegratedAngularEnvelope

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits

noncomputable section

private def expTerm (c : ℝ) (n : ℕ) : ℝ :=
  ((n.factorial:ℝ))⁻¹ • c^n

private lemma expTerm_hasSum (c : ℝ) : HasSum (expTerm c) (Real.exp c) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c

private lemma tail_hasSum (c : ℝ) :
    HasSum (fun n => expTerm c (n+2)) (Real.exp c-1-c) := by
  have h : HasSum (fun n => expTerm c (n+2))
      (Real.exp c - ∑ i ∈ range 2, expTerm c i) :=
    (hasSum_nat_add_iff' 2).2 (expTerm_hasSum c)
  have hsum : (∑ i ∈ range 2, expTerm c i) = 1+c := by
    norm_num [Finset.sum_range_succ, expTerm]
  rw [hsum] at h
  convert h using 1
  ring

/-- The second and all higher Taylor terms retain the same square factor. -/
theorem exp_quadratic (c x : ℝ) (hc : 0 ≤ c)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (c*x) ≤ 1+c*x+(Real.exp c-1-c)*x^2 := by
  have hp : ∀ n : ℕ, x^n ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      calc
        x^n*x ≤ 1*x := mul_le_mul_of_nonneg_right ih hx0
        _ ≤ 1 := by simpa only [one_mul] using hx1
  have hterms : ∀ n, expTerm (c*x) (n+2) ≤ x^2*expTerm c (n+2) := by
    intro n
    have hxpow : x^(n+2) ≤ x^2 := by
      rw [pow_add]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hp n) (sq_nonneg x)
    unfold expTerm
    rw [mul_pow]
    have hcoef : 0 ≤ (((n+2).factorial:ℝ))⁻¹*c^(n+2) :=
      mul_nonneg (inv_nonneg.mpr (by positivity)) (pow_nonneg hc _)
    calc
      (((n+2).factorial:ℝ))⁻¹ • (c^(n+2)*x^(n+2)) =
          ((((n+2).factorial:ℝ))⁻¹*c^(n+2))*x^(n+2) := by
        rw [smul_eq_mul]
        ring
      _ ≤ ((((n+2).factorial:ℝ))⁻¹*c^(n+2))*x^2 :=
        mul_le_mul_of_nonneg_left hxpow hcoef
      _ = x^2*((((n+2).factorial:ℝ))⁻¹ • c^(n+2)) := by
        rw [smul_eq_mul]
        ring
  have h := hasSum_le hterms (tail_hasSum (c*x)) ((tail_hasSum c).mul_left (x^2))
  nlinarith only [h]

theorem damped_quadratic (c x : ℝ) (hc : 0 ≤ c)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-(c*(1-x))) ≤ Real.exp (-c)+c*Real.exp (-c)*x+
      (1-(1+c)*Real.exp (-c))*x^2 := by
  have hcancel : Real.exp (-c)*Real.exp c = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    Real.exp (-(c*(1-x))) = Real.exp (-c)*Real.exp (c*x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-c)*(1+c*x+(Real.exp c-1-c)*x^2) :=
      mul_le_mul_of_nonneg_left (exp_quadratic c x hc hx0 hx1) (Real.exp_pos _).le
    _ = Real.exp (-c)+c*Real.exp (-c)*x+
          (Real.exp (-c)*Real.exp c-(1+c)*Real.exp (-c))*x^2 := by ring
    _ = _ := by rw [hcancel]

lemma quadratic_coefficient_nonneg (c : ℝ) :
    0 ≤ 1-(1+c)*Real.exp (-c) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp c) (Real.exp_pos (-c)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith only [h]

/-- No independence is needed: both input moments use the literal joint law. -/
theorem joint_quadratic (d m : ℕ) (z c a b : ℝ) (hz : 0 ≤ z) (hc : 0 ≤ c)
    (f : (ℕ → ℕ) → ℝ)
    (hf : ∀ l, CapOK d m l → 0 ≤ f l ∧ f l ≤ 1)
    (ha : jointExpect d m m 0 z f ≤ a)
    (hb : jointExpect d m m 0 z (fun l => (f l)^2) ≤ b) :
    jointExpect d m m 0 z (fun l => Real.exp (-(c*(1-f l)))) ≤
      b+(1-b)*Real.exp (-c)+(a-b)*c*Real.exp (-c) := by
  let e := Real.exp (-c)
  have h := joint_mono_cap d m m 0 le_rfl z hz
    (fun l => Real.exp (-(c*(1-f l))))
    (fun l => (c*e)*f l+(1-(1+c)*e)*(f l)^2+e)
    (fun l hl => by
      have hh := damped_quadratic c (f l) hc (hf l hl).1 (hf l hl).2
      dsimp [e]
      linarith only [hh])
  rw [joint_linear d m m 0 le_rfl z hz] at h
  have h1 := mul_le_mul_of_nonneg_left ha (mul_nonneg hc (Real.exp_pos (-c)).le)
  have h2 := mul_le_mul_of_nonneg_left hb (quadratic_coefficient_nonneg c)
  dsimp [e] at h
  nlinarith only [h,h1,h2]

/-- Cauchy--Schwarz with strictly positive supplied L2 envelopes, proved
by the nonnegative square on the actual normalized finite path law. -/
theorem joint_cross (d m : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (f g : (ℕ → ℕ) → ℝ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hf : jointExpect d m m 0 z (fun l => (f l)^2) ≤ A^2)
    (hg : jointExpect d m m 0 z (fun l => (g l)^2) ≤ B^2) :
    jointExpect d m m 0 z (fun l => f l*g l) ≤ A*B := by
  have hn := joint_mono d m m 0 le_rfl z hz (fun _ => 0)
    (fun l => (B*f l-A*g l)^2) (fun l => sq_nonneg _)
  rw [joint_const d m m 0 le_rfl z hz] at hn
  have he : (fun l => (B*f l-A*g l)^2) =
      (fun l => 1*(B^2*(f l)^2+A^2*(g l)^2+0)+
        (-(2*A*B))*(f l*g l)+0) := by
    funext l
    ring
  rw [he, joint_linear d m m 0 le_rfl z hz,
    joint_linear d m m 0 le_rfl z hz] at hn
  have h1 := mul_le_mul_of_nonneg_left hf (sq_nonneg B)
  have h2 := mul_le_mul_of_nonneg_left hg (sq_nonneg A)
  apply (mul_le_mul_iff_right₀ (show 0 < 2*A*B by positivity)).1
  nlinarith only [hn,h1,h2]

/-- Exact joint L2 bound for a finite weighted sum. Cross terms are
bounded under the same law, not replaced by products of means. -/
theorem joint_weighted_square (d m : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (s : Finset ℕ) (w B : ℕ → ℝ) (f : ℕ → (ℕ → ℕ) → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hB : ∀ i ∈ s, 0 < B i)
    (hf : ∀ i ∈ s, jointExpect d m m 0 z (fun l => (f i l)^2) ≤ (B i)^2) :
    jointExpect d m m 0 z (fun l => (∑ i ∈ s, w i*f i l)^2) ≤
      (∑ i ∈ s, w i*B i)^2 := by
  have he : (fun l => (∑ i ∈ s, w i*f i l)^2) =
      (fun l => ∑ i ∈ s, ∑ j ∈ s, (w i*w j)*(f i l*f j l)) := by
    funext l
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he, joint_sum d m m 0 le_rfl z hz]
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [joint_sum d m m 0 le_rfl z hz]
  apply Finset.sum_le_sum
  intro j hj
  rw [joint_scale d m m 0 le_rfl z hz]
  have h := mul_le_mul_of_nonneg_left
    (joint_cross d m z hz (f i) (f j) (B i) (B j) (hB i hi) (hB j hj)
      (hf i hi) (hf j hj)) (mul_nonneg (hw i hi) (hw j hj))
  calc
    (w i*w j)*jointExpect d m m 0 z (fun l => f i l*f j l) ≤
        (w i*w j)*(B i*B j) := h
    _ = _ := by ring

def lagFraction (i m : ℕ) (l : ℕ → ℕ) : ℝ :=
  (l i:ℝ)/(levelRow i m:ℝ)

theorem fraction_unit (d m i : ℕ) (hi : i < d)
    (hrow : 0 < levelRow i m) (l : ℕ → ℕ) (hl : CapOK d m l) :
    0 ≤ lagFraction i m l ∧ lagFraction i m l ≤ 1 := by
  have hle : l i ≤ levelRow i m := by
    rw [levelRow_div]
    exact hl i hi
  have hpos : 0 < (levelRow i m:ℝ) := by exact_mod_cast hrow
  unfold lagFraction
  exact ⟨by positivity, (div_le_iff₀ hpos).2 (by simpa using
    (show (l i:ℝ) ≤ (levelRow i m:ℝ) by exact_mod_cast hle))⟩

/-- The exact #292 marginal moments transferred to the normalized
joint source law, with the actual floor capacity as denominator. -/
theorem actual_fraction_budget (d m i : ℕ) (hi : i < d)
    (hrow : 0 < levelRow i m) (lam : ℝ) (hlam : 0 ≤ lam) :
    let z := Real.exp (-lam)
    let p := SmallTilt.prob (levelTilt i z)
    let C := p*(levelRow i m:ℝ)
    jointExpect d m m 0 z (lagFraction i m) ≤ (3/2)/C ∧
      jointExpect d m m 0 z (fun l => (lagFraction i m l)^2) ≤ ((7/4)/C)^2 ∧
      jointExpect d m m 0 z (fun l => (lagFraction i m l)^2) ≤
        ((7/8+(45/32)*Real.exp (-lam*(2:ℝ)^i/2)+
          (1/2)*Real.exp (-lam*(2:ℝ)^i))/C)^2 := by
  dsimp only
  let z := Real.exp (-lam)
  let p := SmallTilt.prob (levelTilt i z)
  let C := p*(levelRow i m:ℝ)
  let D := 7/8+(45/32)*Real.exp (-lam*(2:ℝ)^i/2)+
    (1/2)*Real.exp (-lam*(2:ℝ)^i)
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp : 0 < p := SmallTilt.prob_pos _ (AllTiltDisplacement.tilt_all i z hz hz1).1
  have hr : 0 < (levelRow i m:ℝ) := by exact_mod_cast hrow
  have hC : 0 < C := mul_pos hp hr
  have hm := AllTiltDisplacement.actual_scaled_lag_moments i m 0 z hz hz1
  have h1 : jointExpect d m m 0 z (fun l => p*(l i:ℝ)) ≤ 3/2 := by
    rw [joint_marginal d i m m 0 hi le_rfl z hz.le
      (fun li => p*(li:ℝ))]
    exact hm.1
  have h2 : jointExpect d m m 0 z (fun l => (p*(l i:ℝ))^2) ≤ 3 := by
    rw [joint_marginal d i m m 0 hi le_rfl z hz.le
      (fun li => (p*(li:ℝ))^2)]
    exact hm.2
  have hnon : 0 ≤ jointExpect d m m 0 z (fun l => (p*(l i:ℝ))^2) := by
    have h := joint_mono d m m 0 le_rfl z hz.le (fun _ => 0)
      (fun l => (p*(l i:ℝ))^2) (fun l => sq_nonneg _)
    rwa [joint_const d m m 0 le_rfl z hz.le] at h
  have hn : Real.sqrt (jointExpect d m m 0 z (fun l => (p*(l i:ℝ))^2)) ≤ D := by
    rw [joint_marginal d i m m 0 hi le_rfl z hz.le
      (fun li => (p*(li:ℝ))^2)]
    exact AllTiltDisplacement.actual_norm_budget i m 0 lam hlam
  have hn2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
  rw [Real.sq_sqrt hnon] at hn2
  have he (l : ℕ → ℕ) : p*(l i:ℝ) = C*lagFraction i m l := by
    dsimp [C,lagFraction]
    field_simp [hr.ne']
  have he2 : (fun l => (p*(l i:ℝ))^2) = (fun l => C^2*(lagFraction i m l)^2) := by
    funext l
    rw [he, mul_pow]
  rw [show (fun l => p*(l i:ℝ)) = (fun l => C*lagFraction i m l) by
    funext l; exact he l, joint_scale d m m 0 le_rfl z hz.le] at h1
  rw [he2, joint_scale d m m 0 le_rfl z hz.le] at h2 hn2
  change jointExpect d m m 0 z (lagFraction i m) ≤ (3/2)/C ∧
    jointExpect d m m 0 z (fun l => (lagFraction i m l)^2) ≤ ((7/4)/C)^2 ∧
    jointExpect d m m 0 z (fun l => (lagFraction i m l)^2) ≤ (D/C)^2
  refine ⟨(le_div_iff₀ hC).2 (by linarith only [h1]), ?_, ?_⟩
  · rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos hC)).2
    nlinarith only [h2]
  · rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos hC)).2
    nlinarith only [hn2]

def gaussianWeight (d : ℝ) (r : ℕ) (s : ℝ) : ℝ :=
  |s|^r*Real.exp (-d*s^2)

def gaussianMoment (d : ℝ) (r : ℕ) (μ : Measure ℝ) : ℝ :=
  ∫ s, gaussianWeight d r s ∂μ

/-- Integrate the quadratic envelope exactly as three Gaussian moment
payments. The measure can be any restricted nonnegative-frequency slab;
absolute powers make the statement valid even without a support premise. -/
theorem integrated_joint_quadratic (depth m : ℕ) (z c a b d : ℝ)
    (r : ℕ) (μ : Measure ℝ) (hz : 0 ≤ z) (hc : 0 ≤ c)
    (f : (ℕ → ℕ) → ℝ)
    (hf : ∀ l, CapOK depth m l → 0 ≤ f l ∧ f l ≤ 1)
    (ha : jointExpect depth m m 0 z f ≤ a)
    (hb : jointExpect depth m m 0 z (fun l => (f l)^2) ≤ b)
    (h0 : Integrable (gaussianWeight d r) μ)
    (h1 : Integrable (gaussianWeight (d+c) r) μ)
    (h2 : Integrable (gaussianWeight (d+c) (r+2)) μ)
    (hpay : Integrable (fun s => gaussianWeight d r s *
      jointExpect depth m m 0 z (fun l => Real.exp (-(c*s^2*(1-f l))))) μ) :
    (∫ s, gaussianWeight d r s *
      jointExpect depth m m 0 z (fun l => Real.exp (-(c*s^2*(1-f l)))) ∂μ) ≤
      b*gaussianMoment d r μ+(1-b)*gaussianMoment (d+c) r μ+
        (a-b)*c*gaussianMoment (d+c) (r+2) μ := by
  let R := fun s => b*gaussianWeight d r s+(1-b)*gaussianWeight (d+c) r s+
    ((a-b)*c)*gaussianWeight (d+c) (r+2) s
  have hR : Integrable R μ := ((h0.const_mul b).add (h1.const_mul (1-b))).add
    (h2.const_mul ((a-b)*c))
  have hpoint (s : ℝ) : gaussianWeight d r s *
      jointExpect depth m m 0 z (fun l => Real.exp (-(c*s^2*(1-f l)))) ≤ R s := by
    have h := joint_quadratic depth m z (c*s^2) a b hz
      (mul_nonneg hc (sq_nonneg s)) f hf ha hb
    have hnn : 0 ≤ gaussianWeight d r s := by unfold gaussianWeight; positivity
    calc
      _ ≤ gaussianWeight d r s *
          (b+(1-b)*Real.exp (-(c*s^2))+(a-b)*(c*s^2)*Real.exp (-(c*s^2))) :=
        mul_le_mul_of_nonneg_left h hnn
      _ = R s := by
        dsimp [R,gaussianWeight]
        rw [show -(d+c)*s^2 = -d*s^2 + -(c*s^2) by ring, Real.exp_add, pow_add, sq_abs]
        ring
  calc
    _ ≤ ∫ s, R s ∂μ := integral_mono hpay hR hpoint
    _ = _ := by
      dsimp [R,gaussianMoment]
      have hdecomp : (fun s => b*gaussianWeight d r s+
          (1-b)*gaussianWeight (d+c) r s+
          (a-b)*c*gaussianWeight (d+c) (r+2) s) =
          (fun s => (((fun s => b*gaussianWeight d r s)+
          (fun s => (1-b)*gaussianWeight (d+c) r s)+
          (fun s => (a-b)*c*gaussianWeight (d+c) (r+2) s)) s)) := by
        funext s
        rfl
      rw [hdecomp,
        integral_add' ((h0.const_mul b).add (h1.const_mul (1-b))) (h2.const_mul ((a-b)*c)),
        integral_add' (h0.const_mul b) (h1.const_mul (1-b))]
      simp only [integral_const_mul]

end
end Swarm.BBFM7.IntegratedAngularEnvelope
