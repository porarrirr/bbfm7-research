import Swarm.Contributions.BBFM7MultiBitLaw

/-! Exact moments of the finite comparison operator, and the adverse
positive-part square under the literal dependent source. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.SingleGeometricMoments
open MultiBitMoments
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
noncomputable section

/-! The generic affine comparison induction below is adapted from the
#493 reward module (d6ce44a55b7490fd2f01314fa932084a5bf133b6), with explicit
Nat binders. No dyadic block or uncapped-series theorem is imported. -/

def capMean (T : ℕ → ℝ) (K : ℕ) : ℝ := capAvg T K (fun j : ℕ => (j:ℝ))
def capSecond (T : ℕ → ℝ) (K : ℕ) : ℝ := capAvg T K (fun j : ℕ => (j:ℝ)^2)
def capVar (T : ℕ → ℝ) (K : ℕ) : ℝ := capSecond T K-(capMean T K)^2

lemma capAvg_add (T : ℕ → ℝ) (K : ℕ) (f g : ℕ → ℝ) :
    capAvg T K (fun e : ℕ => f e+g e) = capAvg T K f+capAvg T K g := by
  unfold capAvg
  simp only [mul_add, Finset.sum_add_distrib]
  ring

lemma capAvg_scale (T : ℕ → ℝ) (K : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    capAvg T K (fun e : ℕ => a*f e) = a*capAvg T K f := by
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
  unfold capVar capMean capSecond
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
    change capAvg (T 0) U (fun e : ℕ => dom d (U/2) Ts Cs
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
    change capAvg (T 0) U (fun e : ℕ => dom d (U/2) Ts Cs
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


/-- Geometric memorylessness holds for the finite law with all remaining
mass at K. This identity needs no infinite sums. -/
lemma geomAvg_succ (r : ℝ) (K : ℕ) (f : ℕ → ℝ) :
    capAvg (fun h => r^h) (K+1) f =
      (1-r)*f 0+r*capAvg (fun h => r^h) K (fun e : ℕ => f (e+1)) := by
  rw [capAvg_eq _ (by simp) (K+1) f,
    capAvg_eq _ (by simp) K (fun e : ℕ => f (e+1))]
  rw [Finset.sum_range_succ' (fun h => (f (h+1)-f h)*r^(h+1)) K]
  have hs :
      (∑ h ∈ range K, (f (h+1+1)-f (h+1))*r^(h+1+1)) =
        r*∑ h ∈ range K, (f (h+1+1)-f (h+1))*r^(h+1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [pow_succ]
    ring
  rw [hs]
  simp only [Nat.zero_add, pow_one]
  ring

lemma geomMean_succ (r : ℝ) (K : ℕ) :
    capMean (fun h => r^h) (K+1) =
      r*(1+capMean (fun h => r^h) K) := by
  unfold capMean
  rw [geomAvg_succ]
  have he : (fun e : ℕ => ((e+1:ℕ):ℝ)) =
      (fun e : ℕ => (e:ℝ)+1) := by
    funext e
    simp
  rw [he, capAvg_add, capAvg_const _ _ (by simp)]
  simp only [Nat.cast_zero, mul_zero, zero_add] <;> ring

lemma geomSecond_succ (r : ℝ) (K : ℕ) :
    capSecond (fun h => r^h) (K+1) =
      r*(1+2*capMean (fun h => r^h) K+capSecond (fun h => r^h) K) := by
  unfold capSecond capMean
  rw [geomAvg_succ]
  have he : (fun e : ℕ => (((e+1:ℕ):ℝ)^2)) =
      (fun e : ℕ => (e:ℝ)^2+2*(e:ℝ)+1) := by
    funext e
    push_cast
    ring
  rw [he, capAvg_add, capAvg_add, capAvg_scale, capAvg_const _ _ (by simp)]
  simp only [Nat.cast_zero, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_add] <;> ring

lemma geomVar_succ (r : ℝ) (K : ℕ) :
    capVar (fun h => r^h) (K+1) =
      r*capVar (fun h => r^h) K+
        r*(1-r)*(1+capMean (fun h => r^h) K)^2 := by
  unfold capVar
  rw [geomSecond_succ, geomMean_succ]
  ring

lemma geom_tail_antitone (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    Antitone (fun h : ℕ => r^h) :=
  fun i j hij => pow_antitone_unit r hr hr1 i j hij

lemma capAvg_le_const_on (T : ℕ → ℝ) (K : ℕ) (h0 : T 0 = 1)
    (ha : Antitone T) (hn : ∀ i, 0 ≤ T i) (f : ℕ → ℝ) (a : ℝ)
    (hf : ∀ i ≤ K, f i ≤ a) :
    capAvg T K f ≤ a := by
  calc
    _ ≤ capAvg T K (fun _ => a) := by
      unfold capAvg
      apply add_le_add
      · apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hf i (Nat.le_of_lt (Finset.mem_range.mp hi)))
          (sub_nonneg.mpr (ha (by omega)))
      · exact mul_le_mul_of_nonneg_left (hf K le_rfl) (hn K)
    _ = a := capAvg_const T K h0 a

lemma geomMean_nonneg (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ capMean (fun h => r^h) K := by
  have h := capAvg_mono (fun h => r^h) (geom_tail_antitone r hr hr1)
    (fun i => pow_nonneg hr i) K (fun _ => 0) (fun e : ℕ => (e:ℝ))
    (fun e => Nat.cast_nonneg e)
  rw [capAvg_const _ _ (by simp) 0] at h
  exact h

lemma geomMean_le_cap (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    capMean (fun h => r^h) K ≤ (K:ℝ) := by
  exact capAvg_le_const_on _ _ (by simp) (geom_tail_antitone r hr hr1)
    (fun i => pow_nonneg hr i) _ _ (fun i hi => by exact_mod_cast hi)

lemma geomVar_nonneg (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ capVar (fun h => r^h) K := by
  induction K with
  | zero => simp [capVar, capSecond, capMean, capAvg]
  | succ K ih =>
    rw [geomVar_succ]
    exact add_nonneg (mul_nonneg hr ih)
      (mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hr1)) (sq_nonneg _))

/-- The unbounded-row case uses this uniform bound on finite caps,
not an infinite comparison measure. -/
theorem geomMean_le_ratio (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r < 1) :
    capMean (fun h => r^h) K ≤ r/(1-r) := by
  have hden : 0 < 1-r := sub_pos.mpr hr1
  induction K with
  | zero =>
    simp [capMean, capAvg]
    exact div_nonneg hr hden.le
  | succ K ih =>
    rw [geomMean_succ]
    calc
      _ ≤ r*(1+r/(1-r)) := mul_le_mul_of_nonneg_left (show 1+capMean (fun h => r^h) K ≤ 1+r/(1-r) by linarith) hr
      _ = _ := by field_simp [hden.ne']; ring

theorem geomVar_le_ratio (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r < 1) :
    capVar (fun h => r^h) K ≤ r/(1-r)^2 := by
  have hden : 0 < 1-r := sub_pos.mpr hr1
  induction K with
  | zero =>
    simp [capVar, capSecond, capMean, capAvg]
    exact div_nonneg hr (sq_nonneg _)
  | succ K ih =>
    rw [geomVar_succ]
    have hm := geomMean_le_ratio r K hr hr1
    have hmn := geomMean_nonneg r K hr hr1.le
    have hs : (1+capMean (fun h => r^h) K)^2 ≤ (1+r/(1-r))^2 :=
      pow_le_pow_left₀ (by linarith) (show 1+capMean (fun h => r^h) K ≤ 1+r/(1-r) by linarith) 2
    calc
      _ ≤ r*(r/(1-r)^2)+r*(1-r)*(1+r/(1-r))^2 :=
        add_le_add (mul_le_mul_of_nonneg_left ih hr)
          (mul_le_mul_of_nonneg_left hs (mul_nonneg hr hden.le))
      _ = _ := by field_simp [hden.ne']; ring

/-- The elementary interval variance bound (Popoviciu), proved by a
pointwise square on the finite cap support, not stochastic variance
monotonicity between different laws. -/
theorem geomVar_le_cap (r : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    capVar (fun h => r^h) K ≤ (K:ℝ)^2/4 := by
  let T : ℕ → ℝ := fun h => r^h
  have h := capAvg_le_const_on T K (by simp [T])
    (geom_tail_antitone r hr hr1) (fun i => pow_nonneg hr i)
    (fun e : ℕ => ((e:ℝ)-(K:ℝ)/2)^2) ((K:ℝ)^2/4) (by
      intro i hi
      have hi0 : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
      have hik : (i:ℝ) ≤ (K:ℝ) := by exact_mod_cast hi
      nlinarith only [mul_nonneg hi0 (sub_nonneg.mpr hik)])
  have he : capAvg T K (fun e : ℕ => ((e:ℝ)-(K:ℝ)/2)^2) =
      (capMean T K-(K:ℝ)/2)^2+capVar T K := by
    calc
      _ = capAvg T K (fun e : ℕ => (-(K:ℝ)/2+1*(e:ℝ))^2+0) := by
        congr 1
        funext e
        ring
      _ = _ := by rw [capAvg_affine_sq T K (by simp [T])]; ring
  rw [he] at h
  change capVar T K ≤ (K:ℝ)^2/4
  linarith only [h, sq_nonneg (capMean T K-(K:ℝ)/2)]

theorem geom_one (K : ℕ) :
    capMean (fun h : ℕ => (1:ℝ)^h) K = (K:ℝ) ∧
    capVar (fun h : ℕ => (1:ℝ)^h) K = 0 := by
  induction K with
  | zero => simp [capMean, capVar, capSecond, capAvg]
  | succ K ih =>
    constructor
    · rw [geomMean_succ, ih.1]
      push_cast
      ring
    · rw [geomVar_succ, ih.2]
      norm_num

/-- The single-stage actual tail transport uses only D=0 in the audited
generic conditional comparison. R is a deterministic upper ratio, not
an assumption on the joint law. -/
theorem actual_geom_root_le_dom (d m U : ℕ) (z : ℝ)
    (R C : ℕ → ℝ) (f : ℝ → ℝ) (hm : m ≤ U) (hz : 0 < z)
    (hr : ∀ i, 0 ≤ R i ∧ R i ≤ 1)
    (hR : ∀ i, rho (levelTilt i z) ≤ R i)
    (hC : ∀ i, 0 ≤ C i) (hf : Monotone f) :
    jointExpect d m m 0 z (fun l => f (lagPay d C l)) ≤
      dom d U (fun i h => R i^h) C 0 0 f := by
  let T : ℕ → ℕ → ℝ := fun i h => R i^h
  have hT : TailOK T := fun i =>
    ⟨by simp [T], fun h => pow_nonneg (hr i).1 h,
      geom_tail_antitone (R i) (hr i).1 (hr i).2⟩
  have hratio : ∀ i h, multiRatio ((fun _ : ℕ => 0) i+1) (levelTilt i z) h ≤ T i h := by
    intro i h
    simpa [multiRatio, T] using pow_le_pow_left₀ (rho_nonneg (levelTilt i z)) (hR i) h
  have h := joint_payoff_le_dom d m m U z (fun _ => 0) T C 0 0 f
    le_rfl hm hz (by simp) hT hC hratio hf
  simpa only [zero_add, T] using h

/-- Arbitrarily large m is allowed: for the final row band set U=m.
The ratios/weights and scalar mean/variance bounds are deterministic. -/
theorem actual_geom_positive_sq (d m U : ℕ) (z s : ℝ)
    (R C : ℕ → ℝ) (hm : m ≤ U) (hz : 0 < z)
    (hr : ∀ i, 0 ≤ R i ∧ R i ≤ 1)
    (hR : ∀ i, rho (levelTilt i z) ≤ R i)
    (hC : ∀ i, 0 ≤ C i) :
    jointExpect d m m 0 z (fun l => (max 0 (lagPay d C l-s))^2) ≤
      rewardVar d U (fun i h => R i^h) C+
      (max 0 (rewardMean d U (fun i h => R i^h) C-s))^2 := by
  let T : ℕ → ℕ → ℝ := fun i h => R i^h
  have hT : TailOK T := fun i =>
    ⟨by simp [T], fun h => pow_nonneg (hr i).1 h,
      geom_tail_antitone (R i) (hr i).1 (hr i).2⟩
  exact (actual_geom_root_le_dom d m U z R C _ hm hz hr hR hC
    (positive_sq_monotone s)).trans (dom_positive_sq d U T C s hT)

lemma dom_scale (d U : ℕ) (T : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (u x a : ℝ) (f : ℝ → ℝ) :
    dom d U T C u x (fun y => a*f y) = a*dom d U T C u x f := by
  induction d generalizing U T C u x with
  | zero => rfl
  | succ d ih =>
    simp only [dom, ih, capAvg_scale]

/-- Directed first positive-part estimate. The input t is a strictly
positive outward square-root bound; no square-root equality, Jensen
on the actual dependent law, or infinite comparison law is required. -/
theorem dom_positive_first_upper (d U : ℕ) (T : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (s mu v t : ℝ) (hT : TailOK T)
    (hm : rewardMean d U T C ≤ mu) (hv : rewardVar d U T C ≤ v)
    (ht : 0 < t) (hguard : v+(mu-s)^2 ≤ t^2) :
    dom d U T C 0 0 (fun y => max 0 (y-s)) ≤ (t+mu-s)/2 := by
  let a := s-t-(mu-rewardMean d U T C)
  have hpoint : ∀ y : ℝ, max 0 (y-s) ≤ (1/(4*t))*(y-a)^2 := by
    intro y
    apply max_le
    · positivity
    · have hdelta : 0 ≤ mu-rewardMean d U T C := sub_nonneg.mpr hm
      have hh : (y-s)*(4*t) ≤ (y-a)^2 := by
        dsimp [a]
        nlinarith only [sq_nonneg (y-s+(mu-rewardMean d U T C)-t),
          mul_nonneg (show 0 ≤ 4*t by positivity) hdelta]
      calc
        _ ≤ (y-a)^2/(4*t) := (le_div_iff₀ (by positivity)).2 hh
        _ = _ := by ring
  have h := dom_payoff_mono d U T C 0 0 _ _ hT hpoint
  rw [dom_scale, dom_centered_sq _ _ _ _ _ _ _ hT] at h
  simp only [mul_zero, zero_add] at h
  have he : rewardMean d U T C-a = mu-s+t := by dsimp [a]; ring
  rw [he] at h
  apply h.trans
  have hp : 0 < 4*t := by positivity
  calc
    _ ≤ (1/(4*t))*((mu-s+t)^2+v) :=
      mul_le_mul_of_nonneg_left (show (mu-s+t)^2+rewardVar d U T C ≤ (mu-s+t)^2+v by linarith) (by positivity)
    _ = ((mu-s+t)^2+v)/(4*t) := by ring
    _ ≤ (t+mu-s)/2 := by
      apply (div_le_iff₀ hp).2
      nlinarith only [hguard]

theorem actual_geom_positive_first (d m U : ℕ) (z s mu v t : ℝ)
    (R C : ℕ → ℝ) (hm : m ≤ U) (hz : 0 < z)
    (hr : ∀ i, 0 ≤ R i ∧ R i ≤ 1)
    (hR : ∀ i, rho (levelTilt i z) ≤ R i)
    (hC : ∀ i, 0 ≤ C i)
    (hmu : rewardMean d U (fun i h => R i^h) C ≤ mu)
    (hv : rewardVar d U (fun i h => R i^h) C ≤ v)
    (ht : 0 < t) (hguard : v+(mu-s)^2 ≤ t^2) :
    jointExpect d m m 0 z (fun l => max 0 (lagPay d C l-s)) ≤
      (t+mu-s)/2 := by
  let T : ℕ → ℕ → ℝ := fun i h => R i^h
  have hT : TailOK T := fun i =>
    ⟨by simp [T], fun h => pow_nonneg (hr i).1 h,
      geom_tail_antitone (R i) (hr i).1 (hr i).2⟩
  have hmono : Monotone (fun y : ℝ => max 0 (y-s)) :=
    fun _ _ h => max_le_max le_rfl (sub_le_sub_right h s)
  exact (actual_geom_root_le_dom d m U z R C _ hm hz hr hR hC hmono).trans
    (dom_positive_first_upper d U T C s mu v t hT hmu hv ht hguard)

end
#print axioms geomMean_le_ratio
#print axioms geomVar_le_ratio
#print axioms geomVar_le_cap
#print axioms actual_geom_positive_sq
#print axioms actual_geom_positive_first
end Swarm.BBFM7.SingleGeometricMoments
