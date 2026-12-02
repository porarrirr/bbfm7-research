import Swarm.Contributions.BBFM7MultiBitBlocks

/-! Exact moments of the finite comparison operator, and the adverse
positive-part square under the literal dependent source. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.MultiBitMoments
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
noncomputable section

lemma capAvg_add (T : ℕ → ℝ) (K : ℕ) (f g : ℕ → ℝ) :
    capAvg T K (fun e => f e+g e) = capAvg T K f+capAvg T K g := by
  unfold capAvg
  simp only [mul_add, Finset.sum_add_distrib]
  ring

lemma capAvg_scale (T : ℕ → ℝ) (K : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    capAvg T K (fun e => a*f e) = a*capAvg T K f := by
  unfold capAvg
  rw [mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · ring

lemma capAvg_const (T : ℕ → ℝ) (K : ℕ) (hT : T 0 = 1) (a : ℝ) :
    capAvg T K (fun _ => a) = a := by
  rw [capAvg_eq T hT]
  simp

lemma capAvg_affine_sq (T : ℕ → ℝ) (K : ℕ) (hT : T 0 = 1)
    (a b v : ℝ) :
    capAvg T K (fun e : ℕ => (a+b*(e:ℝ))^2+v) =
      (a+b*capMean T K)^2+b^2*capVar T K+v := by
  have he : (fun e : ℕ => (a+b*(e:ℝ))^2+v) =
      (fun e : ℕ => b^2*(e:ℝ)^2 + (2*a*b)*(e:ℝ) + (a^2+v)) := by
    funext e
    ring
  rw [he, capAvg_add, capAvg_add, capAvg_scale, capAvg_scale, capAvg_const T K hT]
  simp only [capMean,capVar,capSecond]
  ring

/-- The accumulated coefficient of the current excess. -/
def slope : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | d+1, C => C 0+slope d (fun i => C (i+1))/2

/-- Mean of the comparison reward with zero initial offset and reward. -/
def rewardMean : ℕ → ℕ → (ℕ → ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _, _ => 0
  | d+1, U, T, C =>
    rewardMean d (U/2) (fun i => T (i+1)) (fun i => C (i+1)) +
    slope d (fun i => C (i+1))/2 +
    slope (d+1) C*capMean (T 0) U

/-- Exact variance, not a bound by the squared sum of marginal norms. -/
def rewardVar : ℕ → ℕ → (ℕ → ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _, _ => 0
  | d+1, U, T, C =>
    rewardVar d (U/2) (fun i => T (i+1)) (fun i => C (i+1)) +
    slope (d+1) C ^ 2 * capVar (T 0) U

theorem dom_payoff_mono (d U : ℕ) (T : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (u x : ℝ) (f g : ℝ → ℝ) (hT : TailOK T) (h : ∀ y, f y ≤ g y) :
    dom d U T C u x f ≤ dom d U T C u x g := by
  induction d generalizing U T C u x with
  | zero => exact h x
  | succ d ih =>
    rw [dom, dom]
    apply capAvg_mono _ (hT 0).2.2 (hT 0).2.1
    intro e
    exact ih _ _ _ _ _ (tailOK_shift T hT)

theorem dom_mean (d U : ℕ) (T : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (u x : ℝ) (hT : TailOK T) :
    dom d U T C u x (fun y => y) = x+slope d C*u+rewardMean d U T C := by
  induction d generalizing U T C u x with
  | zero => simp [dom, slope, rewardMean]
  | succ d ih =>
    let Ts := fun i => T (i+1)
    let Cs := fun i => C (i+1)
    let a := x+slope (d+1) C*u+slope d Cs/2+rewardMean d (U/2) Ts Cs
    let b := slope (d+1) C
    rw [dom]
    change capAvg (T 0) U (fun e => dom d (U/2) Ts Cs
      ((u+(e:ℝ)+1)/2) (x+C 0*(u+(e:ℝ))) (fun y => y)) = _
    have he : (fun e : ℕ => dom d (U/2) Ts Cs
      ((u+(e:ℝ)+1)/2) (x+C 0*(u+(e:ℝ))) (fun y => y)) =
      (fun e : ℕ => b*(e:ℝ)+a) := by
      funext e
      rw [ih _ _ _ _ _ (tailOK_shift T hT)]
      dsimp [a, b, slope, Cs]
      ring
    rw [he, capAvg_add, capAvg_scale, capAvg_const _ _ (hT 0).1]
    change b*capMean (T 0) U+a = _
    dsimp [a, b, rewardMean, Ts, Cs]
    ring

/-- The recurrence gives the exact centered square for every real shift,
including shifts exceeding the comparison mean. -/
theorem dom_centered_sq (d U : ℕ) (T : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (u x s : ℝ) (hT : TailOK T) :
    dom d U T C u x (fun y => (y-s)^2) =
      (x+slope d C*u+rewardMean d U T C-s)^2+rewardVar d U T C := by
  induction d generalizing U T C u x with
  | zero => simp [dom, slope, rewardMean, rewardVar]
  | succ d ih =>
    let Ts := fun i => T (i+1)
    let Cs := fun i => C (i+1)
    let a := x+slope (d+1) C*u+slope d Cs/2+rewardMean d (U/2) Ts Cs-s
    let b := slope (d+1) C
    let v := rewardVar d (U/2) Ts Cs
    rw [dom]
    change capAvg (T 0) U (fun e => dom d (U/2) Ts Cs
      ((u+(e:ℝ)+1)/2) (x+C 0*(u+(e:ℝ))) (fun y => (y-s)^2)) = _
    have he : (fun e : ℕ => dom d (U/2) Ts Cs
      ((u+(e:ℝ)+1)/2) (x+C 0*(u+(e:ℝ))) (fun y => (y-s)^2)) =
      (fun e : ℕ => (a+b*(e:ℝ))^2+v) := by
      funext e
      rw [ih _ _ _ _ _ (tailOK_shift T hT)]
      dsimp [a, b, v, slope, Cs]
      ring
    rw [he, capAvg_affine_sq _ _ (hT 0).1]
    dsimp [a, b, v, rewardMean, rewardVar, Ts, Cs]
    ring

theorem positive_sq_monotone (s : ℝ) : Monotone (fun y : ℝ => (max 0 (y-s))^2) := by
  intro a b hab
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_right hab s)) 2

/-- Shift at the larger of the threshold and the comparison mean.
This avoids paying the square of a negative mean displacement. -/
theorem dom_positive_sq (d U : ℕ) (T : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (s : ℝ) (hT : TailOK T) :
    dom d U T C 0 0 (fun y => (max 0 (y-s))^2) ≤
      rewardVar d U T C + (max 0 (rewardMean d U T C-s))^2 := by
  let mu := rewardMean d U T C
  let t := min mu s
  have hp : ∀ y : ℝ, (max 0 (y-s))^2 ≤ (y-t)^2 := by
    intro y
    by_cases hy : y ≤ s
    · rw [max_eq_left (sub_nonpos.mpr hy)]
      simpa using sq_nonneg (y-t)
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hy))]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge hy))
        (sub_le_sub_left (min_le_right mu s) y) 2
  have h := dom_payoff_mono d U T C 0 0 _ _ hT hp
  rw [dom_centered_sq _ _ _ _ _ _ _ hT] at h
  simp only [mul_zero, zero_add] at h
  have ht : mu-t = max 0 (mu-s) := by
    by_cases hm : mu ≤ s
    · rw [show t = mu by exact min_eq_left hm, max_eq_left (sub_nonpos.mpr hm), sub_self]
    · rw [show t = s by exact min_eq_right (le_of_not_ge hm),
        max_eq_right (sub_nonneg.mpr (le_of_not_ge hm))]
  change _ ≤ (mu-t)^2+rewardVar d U T C at h
  rw [ht] at h
  simpa only [mu, add_comm] using h

/-- The stochastic obligation on the actual dependent root law is now
a deterministic ratio/weight/cap obligation, with the exact variance. -/
theorem actual_positive_sq (d m U : ℕ) (z s : ℝ)
    (D : ℕ → ℕ) (r : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (hm : m ≤ U) (hz : 0 < z)
    (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1)
    (hratio : ∀ i j, rho (levelTilt j (levelTilt i z)) ≤ r i j)
    (hC : ∀ i, 0 ≤ C i) :
    jointExpect d m m 0 z (fun l => (max 0 (lagPay d C l-s))^2) ≤
      rewardVar d U (fun i => surv (D i+1) (r i)) C +
      (max 0 (rewardMean d U (fun i => surv (D i+1) (r i)) C-s))^2 := by
  have hT : TailOK (fun i => surv (D i+1) (r i)) := fun i =>
    ⟨surv_zero _ _, surv_nonneg _ _ (fun j => (hr i j).1), surv_antitone _ _ (hr i)⟩
  exact (actual_root_payoff_le_dom d m U z D r C _ hm hz hr hratio hC
    (positive_sq_monotone s)).trans (dom_positive_sq d U _ C s hT)

lemma adverse_le_positive_sq (x s : ℝ) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    max 0 (x*(x-2*s)) ≤ (max 0 (x-s))^2 := by
  by_cases h : x ≤ s
  · rw [max_eq_left (sub_nonpos.mpr h)]
    exact max_le (by norm_num) (by
      have hneg : x-2*s ≤ 0 := by linarith
      simpa using mul_nonpos_of_nonneg_of_nonpos hx hneg)
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
    exact max_le (sq_nonneg _) (by nlinarith [sq_nonneg s])

end
#print axioms dom_centered_sq
#print axioms actual_positive_sq
end Swarm.BBFM7.MultiBitMoments
