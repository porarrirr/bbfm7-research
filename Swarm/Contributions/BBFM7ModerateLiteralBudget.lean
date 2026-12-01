import Swarm.Contributions.BBFM7ModerateCarry
import Swarm.Contributions.BBFM7ModerateSignedWide

/-! Literal source input for the moderate signed evaluator. The prefix
comparison and the coarse payments are on the actual jointExpect law.
No previous-row log-concavity, independent actual lags, or infinite
row cutoff is assumed. -/
open Finset
open scoped BigOperators

namespace Swarm.BBFM7.ModerateLiteralBudget

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open SourcePathKernel.JointMoments.TruncatedComparison
open RetainedFourier RetainedFourier.GoodPath
open ActualSignedArc128 OuterDependentMoments ModerateCarry

noncomputable section

def lossCoeff (z : ℝ) (i : ℕ) : ℝ :=
  2*(2:ℝ)^i*(probability (levelTilt i z)-probability ((levelTilt i z)^2))

lemma lossCoeff_nonneg (z : ℝ) (hz : 0<z) (hz1 : z≤1) (i : ℕ) :
    0≤lossCoeff z i := by
  have ht := levelTilt_range i z hz hz1
  have hsq : (levelTilt i z)^2≤levelTilt i z := by
    nlinarith only [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr
    (prob_mono' _ _ (sq_nonneg _) hsq))

lemma literal_score (d : ℕ) (z : ℝ) (l : ℕ→ℕ) :
    score d (lossCoeff z) l=meanLoss d z l := by
  rw [score_sum]
  rfl

/-- Taking a marginal prefix of the true joint distribution discards
no normalization factor: every omitted conditional suffix has mass one. -/
theorem joint_prefix_score (D d m a b : ℕ) (hD : d≤D) (ha : a≤m)
    (z : ℝ) (hz : 0≤z) (c : ℕ→ℝ) (f : ℝ→ℝ) :
    jointExpect D m a b z (fun l => f (score d c l)) =
      jointExpect d m a b z (fun l => f (score d c l)) := by
  induction d generalizing D m a b z c f with
  | zero =>
    simp only [score]
    rw [joint_const D m a b ha z hz, joint_const 0 m a b ha z hz]
  | succ d ih =>
    cases D with
    | zero => omega
    | succ D =>
      simp only [jointExpect,score,consLag]
      apply congrArg (conditional m a b z)
      funext l
      exact ih D (m/2) ((m-l)/2) 0 (by omega) (by omega) (z^2)
        (sq_nonneg z) (fun i => c (i+1)) (fun x => f (c 0*(l:ℝ)+x))

/-- Literal signed displacement on an arbitrary retained prefix.
The ratio hypotheses are explicit scalar row enclosures and not
hypotheses about any joint lag moment. -/
theorem literal_prefix_budget (D d m : ℕ) (hD : d≤D) (z S : ℝ)
    (hz : 0<z) (hz1 : z≤1) (hS : 0≤S)
    (r : ℕ→ℝ) (K : ℕ→ℕ)
    (hr : ∀ i, 0≤r i) (hr1 : ∀ i, r i<1)
    (hK : ∀ i<d, levelRow i m≤K i)
    (hR : ∀ i<d, rho (levelTilt i z)≤r i)
    (t : ℝ) (ht : 0<t) :
    let w := coeffs d (lossCoeff z)
    let M := carryBase d (lossCoeff z)+totalMean d r w
    let V := totalVar d r w
    jointExpect D m m 0 z (fun l => (meanLoss d z l-S)^2)≤S^2+(M-S)^2+V ∧
    jointExpect D m m 0 z (fun l => max 0 (meanLoss d z l-S))≤
      ((M-S)^2+V)/(4*t)+t/4+(M-S)/2 := by
  simp only [← literal_score]
  rw [joint_prefix_score D d m m 0 hD le_rfl z hz.le (lossCoeff z)
    (fun x => (x-S)^2),
    joint_prefix_score D d m m 0 hD le_rfl z hz.le (lossCoeff z)
    (fun x => max 0 (x-S))]
  exact actual_signed_score_budget d m z S hz hS r K (lossCoeff z)
    hr hr1 (lossCoeff_nonneg z hz hz1) hK hR t ht

/-- Increasing a comparison coefficient or the deterministic offset
increases every monotone payoff. This allows outward rounded exact
adjoint weights, rather than outward rounding each lag coefficient
before summing it. -/
theorem eval_coeff_mono (d : ℕ) (r : ℕ→ℝ) (K : ℕ→ℕ)
    (c C : ℕ→ℝ) (x y : ℝ) (hxy : x≤y)
    (hr : ∀ i, 0≤r i) (hr1 : ∀ i, r i<1)
    (hc : ∀ i, c i≤C i) (f : ℝ→ℝ) (hf : Monotone f) :
    eval d r K c x f≤eval d r K C y f := by
  induction d generalizing r K c C x y with
  | zero => exact hf hxy
  | succ d ih =>
    simp only [eval,completed]
    apply clip_mono _ _ (hr 0) (hr1 0).le
    intro e
    have he : 0≤(e:ℝ)+missing (r 0) (K 0) :=
      add_nonneg (Nat.cast_nonneg _)
        (div_nonneg (pow_nonneg (hr 0) _) (sub_nonneg.mpr (hr1 0).le))
    apply ih _ _ _ _ _ _ (add_le_add hxy
      (mul_le_mul_of_nonneg_right (hc 0) he))
      (fun i => hr (i+1)) (fun i => hr1 (i+1)) (fun i => hc (i+1))

lemma coeffs_after (d : ℕ) (c : ℕ→ℝ) (i : ℕ) (hi : d ≤ i) :
    coeffs d c i=0 := by
  induction d generalizing c i with
  | zero => rfl
  | succ d ih =>
    cases i with
    | zero => omega
    | succ i => exact ih (fun j => c (j+1)) i (by omega)

theorem carryBase_sum (d : ℕ) (c : ℕ→ℝ) :
    carryBase d c=∑ i ∈ range d, coeffs d c (i+1)/2 := by
  induction d generalizing c with
  | zero => simp [carryBase]
  | succ d ih =>
    simp only [carryBase,coeffs]
    rw [ih,Finset.sum_range_succ']

theorem coeff_telescope (d j i : ℕ) (hi : i<d) (p : ℕ→ℝ) :
    coeffs d (fun t => 2*(2:ℝ)^(j+t)*(p (j+t)-p (j+t+1))) i =
      2*(2:ℝ)^(j+i)*(p (j+i)-p (j+d)) := by
  induction d generalizing j i with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero =>
      simpa only [Nat.add_zero] using coeff_head_telescope (d+1) j p
    | succ i =>
      change coeffs d (fun t => 2*(2:ℝ)^(j+(t+1))*
        (p (j+(t+1))-p (j+(t+1)+1))) i = _
      have he : (fun t => 2*(2:ℝ)^(j+(t+1))*
          (p (j+(t+1))-p (j+(t+1)+1))) =
          (fun t => 2*(2:ℝ)^(j+1+t)*(p (j+1+t)-p (j+1+t+1))) := by
        funext t
        rw [show j+(t+1)=j+1+t by omega]
      rw [he,ih (j+1) i (by omega)]
      rw [show j+1+i=j+(i+1) by omega,show j+1+d=j+(d+1) by omega]

theorem literal_coeff_telescope (d i : ℕ) (hi : i<d) (z : ℝ) :
    coeffs d (lossCoeff z) i =
      2*(2:ℝ)^i*(probability (levelTilt i z)-probability (levelTilt d z)) := by
  have he : lossCoeff z = (fun t => 2*(2:ℝ)^(0+t)*
      (probability (levelTilt (0+t) z)-probability (levelTilt (0+t+1) z))) := by
    funext t
    rw [Nat.zero_add,levelTilt_step]
    rfl
  rw [he]
  simpa only [Nat.zero_add] using coeff_telescope d 0 i hi
    (fun t => probability (levelTilt t z))

/-- Actual first and second scaled-lag caps, propagated with the
conditional first moment in the mixed term, not Minkowski. The
coefficients R and B are scalar upper bounds for the actual transition. -/
def lagCap1 (R B : ℕ→ℝ) : ℕ→ℝ
  | 0 => 1/2
  | i+1 => min (3/2) (R i*lagCap1 R B i+B i+1/2)
def lagCap2 (R B : ℕ→ℝ) : ℕ→ℝ
  | 0 => 3/4
  | i+1 => min 3 (R i^2*lagCap2 R B i+
      (2*R i*B i+R i)*lagCap1 R B i+B i^2+B i+3/4)

theorem actual_recursive_caps (i m : ℕ) (z : ℝ) (hz : 0<z) (hz1 : z≤1)
    (R B : ℕ→ℝ) (hR0 : ∀ j, 0≤R j) (hB0 : ∀ j, 0≤B j)
    (hR : ∀ j, SmallTilt.prob ((levelTilt j z)^2)≤
      2*R j*SmallTilt.prob (levelTilt j z))
    (hB : ∀ j, SmallTilt.prob ((levelTilt j z)^2)≤2*B j) :
    pathExpect i m m 0 z (fun l => SmallTilt.prob (levelTilt i z)*(l:ℝ))≤lagCap1 R B i ∧
    pathExpect i m m 0 z (fun l => (SmallTilt.prob (levelTilt i z)*(l:ℝ))^2)≤lagCap2 R B i := by
  induction i with
  | zero =>
    have h := (AllTiltDisplacement.conditional_scaled_all m m 0 le_rfl z hz hz1)
    simp only [Nat.sub_self,Nat.cast_zero,mul_zero,zero_add,
      zero_pow (by decide : 2≠0),add_zero] at h
    exact h
  | succ i ih =>
    have h := AllTiltDisplacement.actual_child_payment i m 0 z (R i) (B i)
      hz hz1 (hR i) (hB i)
    have hu := AllTiltDisplacement.actual_scaled_lag_moments (i+1) m 0 z hz hz1
    constructor
    · apply le_min hu.1
      exact h.1.trans (by linarith only [
        mul_le_mul_of_nonneg_left ih.1 (hR0 i)])
    · apply le_min hu.2
      have h2cap := mul_le_mul_of_nonneg_left ih.2 (sq_nonneg (R i))
      have h1cap := mul_le_mul_of_nonneg_left ih.1
        (add_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ)≤2 by norm_num) (hR0 i)) (hB0 i)) (hR0 i))
      exact h.2.trans (by linarith only [h2cap,h1cap])

/-- The exact finite row cap gives a second-moment interpolation
using the FIRST moment, not the larger L2 norm. This is the key
coarse-layer saving in the unbounded moderate replay. -/
theorem literal_capacity_second (D m i : ℕ) (hi : i<D) (z : ℝ)
    (hz : 0<z) (hz1 : z≤1) :
    let p := SmallTilt.prob (levelTilt i z)
    jointExpect D m m 0 z (fun l => (p*(l i:ℝ))^2) ≤
      p*(levelRow i m:ℝ)*jointExpect D m m 0 z (fun l => p*(l i:ℝ)) := by
  dsimp only
  let p := SmallTilt.prob (levelTilt i z)
  have hp : 0≤p := SmallTilt.prob_nonneg _ (levelTilt_range i z hz hz1).1.le
  have h := joint_mono_cap D m m 0 le_rfl z hz.le
    (fun l => (p*(l i:ℝ))^2)
    (fun l => (p*(levelRow i m:ℝ))*(p*(l i:ℝ))) (by
      intro l hl
      have hcap : l i≤levelRow i m := by
        rw [levelRow_div]
        exact hl i hi
      have hc : (l i:ℝ)≤(levelRow i m:ℝ) := by exact_mod_cast hcap
      have hmul := mul_le_mul_of_nonneg_left hc hp
      have hn : 0≤p*(l i:ℝ) := mul_nonneg hp (Nat.cast_nonneg _)
      nlinarith only [mul_le_mul_of_nonneg_right hmul hn])
  rw [joint_scale D m m 0 le_rfl z hz.le] at h
  exact h

#print axioms literal_prefix_budget
#print axioms literal_coeff_telescope
#print axioms actual_recursive_caps
#print axioms literal_capacity_second

end
end Swarm.BBFM7.ModerateLiteralBudget
