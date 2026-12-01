import Swarm.Contributions.BBFM7LiteralDyadicPaths
import Mathlib.Tactic

/-!
Exact finite stochastic comparison for adaptive dyadic excesses. The
reference law is an independent product; the actual law is not. Finite
summation by parts replaces the informal inverse-CDF coupling in #158/#160.
-/
open Finset
open scoped BigOperators

namespace Swarm.BBFM7.PhaseDomination

noncomputable section

def average (K : ℕ) (T f : ℕ → ℝ) : ℝ :=
  ∑ e ∈ range (K+1), (T e - T (e+1)) * f e

theorem summation_parts (K : ℕ) (T f : ℕ → ℝ) :
    average K T f =
      T 0 * f 0 + (∑ e ∈ range K, T (e+1) * (f (e+1)-f e)) -
        T (K+1)*f K := by
  induction K with
  | zero => simp [average]; ring
  | succ K ih =>
    simp only [average] at ih ⊢
    rw [sum_range_succ, ih, sum_range_succ]
    ring

def geoTail (K : ℕ) (r : ℝ) (e : ℕ) : ℝ :=
  if e ≤ K then r^e else 0

structure TailOK (K : ℕ) (T : ℕ → ℝ) : Prop where
  start : T 0 = 1
  stop : T (K+1) = 0
  step : ∀ e, T (e+1) ≤ T e

theorem geo_ok (K : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    TailOK K (geoTail K r) := by
  constructor
  · simp [geoTail]
  · simp [geoTail, show ¬ K+1 ≤ K by omega]
  · intro e
    by_cases h : e+1 ≤ K
    · have h' : e ≤ K := by omega
      rw [geoTail, ite_eq_left h, geoTail, ite_eq_left h', pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hr _) hr1
    · rw [geoTail, ite_eq_right h]
      unfold geoTail
      split_ifs <;> positivity

theorem average_mono {K : ℕ} {T f g : ℕ → ℝ}
    (hT : TailOK K T) (hfg : ∀ e ∈ range (K+1), f e ≤ g e) :
    average K T f ≤ average K T g := by
  unfold average
  exact sum_le_sum (fun e he =>
    mul_le_mul_of_nonneg_left (hfg e he) (sub_nonneg.mpr (hT.step e)))

theorem average_tail_le {K : ℕ} {T U f : ℕ → ℝ}
    (hT : TailOK K T) (hU : TailOK K U)
    (hTU : ∀ e ≤ K, T e ≤ U e) (hf : Monotone f) :
    average K T f ≤ average K U f := by
  rw [summation_parts, summation_parts, hT.start, hT.stop, hU.start, hU.stop]
  simp only [one_mul, zero_mul, sub_zero]
  apply add_le_add_right
  apply sum_le_sum
  intro e he
  exact mul_le_mul_of_nonneg_right (hTU (e+1) (by have := mem_range.mp he; omega))
    (sub_nonneg.mpr (hf (by omega)))

theorem average_const {K : ℕ} {T : ℕ → ℝ}
    (hT : TailOK K T) (c : ℝ) :
    average K T (fun _ => c) = c := by
  rw [summation_parts, hT.start, hT.stop]
  simp

variable {ι σ : Type*}

/-- Actual adaptive law: the state may retain the entire past; each
conditional excess distribution is specified by its exact survival function. -/
def adaptive (cap : ι → ℕ) (cost : ι → ℝ)
    (T : ι → σ → ℕ → ℝ) (next : ι → σ → ℕ → σ) (f : ℝ → ℝ) :
    List ι → σ → ℝ → ℝ
  | [], _, x => f x
  | s::ss, a, x =>
    average (cap s) (T s a)
      (fun e => adaptive cap cost T next f ss (next s a e) (x+cost s*e))

/-- Independent capped geometric reference: its stage law is independent
of every previous state and previous sample. -/
def independent (cap : ι → ℕ) (cost ratio : ι → ℝ) (f : ℝ → ℝ) :
    List ι → ℝ → ℝ
  | [], x => f x
  | s::ss, x =>
    average (cap s) (geoTail (cap s) (ratio s))
      (fun e => independent cap cost ratio f ss (x+cost s*e))

theorem independent_mono (cap : ι → ℕ) (cost ratio : ι → ℝ)
    (hr : ∀ s, 0 ≤ ratio s) (hr1 : ∀ s, ratio s ≤ 1)
    (f : ℝ → ℝ) (hf : Monotone f) (ss : List ι) :
    Monotone (independent cap cost ratio f ss) := by
  induction ss with
  | nil => exact hf
  | cons s ss ih =>
    intro x y hxy
    simp only [independent]
    apply average_mono (geo_ok _ _ (hr s) (hr1 s))
    intro e _
    exact ih (add_le_add_left hxy _)

theorem independent_payoff_le (cap : ι → ℕ) (cost ratio : ι → ℝ)
    (hr : ∀ s, 0 ≤ ratio s) (hr1 : ∀ s, ratio s ≤ 1)
    (f g : ℝ → ℝ) (hfg : ∀ x, f x ≤ g x) (ss : List ι) (x : ℝ) :
    independent cap cost ratio f ss x ≤ independent cap cost ratio g ss x := by
  induction ss generalizing x with
  | nil => exact hfg x
  | cons s ss ih =>
    simp only [independent]
    apply average_mono (geo_ok _ _ (hr s) (hr1 s))
    intro e _
    exact ih _

/-- Full finite domination; neither independence nor identical
distributions of the actual excesses is used. -/
theorem adaptive_le_independent (cap : ι → ℕ) (cost ratio : ι → ℝ)
    (T : ι → σ → ℕ → ℝ) (next : ι → σ → ℕ → σ)
    (hr : ∀ s, 0 ≤ ratio s) (hr1 : ∀ s, ratio s ≤ 1)
    (hc : ∀ s, 0 ≤ cost s)
    (hT : ∀ s a, TailOK (cap s) (T s a))
    (hbound : ∀ s a e, e ≤ cap s → T s a e ≤ geoTail (cap s) (ratio s) e)
    (f : ℝ → ℝ) (hf : Monotone f) (ss : List ι) (a : σ) (x : ℝ) :
    adaptive cap cost T next f ss a x ≤ independent cap cost ratio f ss x := by
  induction ss generalizing a x with
  | nil => exact le_rfl
  | cons s ss ih =>
    simp only [adaptive, independent]
    calc
      _ ≤ average (cap s) (T s a)
          (fun e => independent cap cost ratio f ss (x+cost s*e)) := by
        apply average_mono (hT s a)
        intro e _
        exact ih (next s a e) _
      _ ≤ _ := by
        apply average_tail_le (hT s a) (geo_ok _ _ (hr s) (hr1 s)) (hbound s a)
        intro e d hed
        apply independent_mono cap cost ratio hr hr1 f hf ss
        have hedR : (e : ℝ) ≤ d := by exact_mod_cast hed
        exact add_le_add_right (mul_le_mul_of_nonneg_left hedR (hc s)) _

/-- Monotone envelope of the shifted square on a nonnegative interval.
This avoids applying stochastic domination directly to a nonmonotone
quadratic, which would be invalid. -/
def phaseEnvelope (h z : ℝ) : ℝ := max (h^2) ((max 0 z-h)^2)

theorem phaseEnvelope_mono (h : ℝ) : Monotone (phaseEnvelope h) := by
  intro x y hxy
  have hx : 0 ≤ max 0 x := le_max_left _ _
  have hxy' : max 0 x ≤ max 0 y := max_le_max le_rfl hxy
  unfold phaseEnvelope
  by_cases hsmall : max 0 x ≤ 2*h
  · have hs : (max 0 x-h)^2 ≤ h^2 := by
      nlinarith only [mul_nonneg hx (sub_nonneg.mpr hsmall)]
    rw [max_eq_left hs]
    exact le_max_left _ _
  · have hs : (max 0 x-h)^2 ≤ (max 0 y-h)^2 := by
      have hh : 0 ≤ max 0 x+max 0 y-2*h := by linarith
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxy') hh]
    exact max_le_max le_rfl hs

theorem shifted_square_le_envelope (h y z : ℝ) (hy : 0 ≤ y) (hyz : y ≤ z) :
    (h-y)^2 ≤ phaseEnvelope h z := by
  have he : (h-y)^2 ≤ phaseEnvelope h y := by
    unfold phaseEnvelope
    rw [max_eq_right hy]
    have hh : (h-y)^2 = (y-h)^2 := by ring
    rw [hh]
    exact le_max_right _ _
  exact he.trans (phaseEnvelope_mono h hyz)

theorem envelope_upper (h z : ℝ) (hz : 0 ≤ z) :
    phaseEnvelope h z ≤ h^2+(z-h)^2 := by
  unfold phaseEnvelope
  rw [max_eq_right hz]
  exact max_le (by nlinarith [sq_nonneg (z-h)]) (by nlinarith [sq_nonneg h])

/-- Exact finite geometric moments. These are computed from survival
differences, including the terminal atom r^K, not a truncated mass
with the last atom silently discarded. -/
def geoMean (K : ℕ) (r : ℝ) : ℝ :=
  average K (geoTail K r) (fun e => (e : ℝ))

def geoSecond (K : ℕ) (r : ℝ) : ℝ :=
  average K (geoTail K r) (fun e => (e : ℝ)^2)

theorem geoMean_tail (K : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    geoMean K r = ∑ e ∈ range K, r^(e+1) := by
  have h := geo_ok K r hr hr1
  unfold geoMean
  rw [summation_parts, h.start, h.stop]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, sub_zero]
  apply sum_congr rfl
  intro e he
  rw [geoTail, ite_eq_left (by have := mem_range.mp he; omega)]
  push_cast
  ring

theorem geoSecond_tail (K : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    geoSecond K r = ∑ e ∈ range K, (2*(e : ℝ)+1)*r^(e+1) := by
  have h := geo_ok K r hr hr1
  unfold geoSecond
  rw [summation_parts, h.start, h.stop]
  simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
    zero_mul, zero_add, sub_zero]
  apply sum_congr rfl
  intro e he
  rw [geoTail, ite_eq_left (by have := mem_range.mp he; omega)]
  push_cast
  ring

def refMean (cap : ι → ℕ) (cost ratio : ι → ℝ) : List ι → ℝ
  | [] => 0
  | s::ss => cost s * geoMean (cap s) (ratio s) + refMean cap cost ratio ss

def refVariance (cap : ι → ℕ) (cost ratio : ι → ℝ) : List ι → ℝ
  | [] => 0
  | s::ss => cost s^2 * (geoSecond (cap s) (ratio s) -
      geoMean (cap s) (ratio s)^2) + refVariance cap cost ratio ss

theorem average_quadratic {K : ℕ} {T : ℕ → ℝ} (hT : TailOK K T)
    (a b c : ℝ) :
    average K T (fun e => a*(e : ℝ)^2+b*e+c) =
      a*average K T (fun e => (e : ℝ)^2) +
      b*average K T (fun e => (e : ℝ)) + c := by
  have he : (∑ e ∈ range (K+1), (T e-T (e+1))) = 1 := by
    have hh := average_const hT 1
    simpa [average] using hh
  unfold average
  calc
    _ = ∑ e ∈ range (K+1), (a*((T e-T (e+1))*(e : ℝ)^2) +
      b*((T e-T (e+1))*(e : ℝ)) + c*(T e-T (e+1))) := by
      apply sum_congr rfl
      intro e _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, he, mul_one]

theorem independent_square (cap : ι → ℕ) (cost ratio : ι → ℝ)
    (hr : ∀ s, 0 ≤ ratio s) (hr1 : ∀ s, ratio s ≤ 1)
    (ss : List ι) (x h c : ℝ) :
    independent cap cost ratio (fun z => c+(z-h)^2) ss x =
      c+refVariance cap cost ratio ss+(x+refMean cap cost ratio ss-h)^2 := by
  induction ss generalizing x with
  | nil => simp [independent, refVariance, refMean]
  | cons s ss ih =>
    simp only [independent, refVariance, refMean]
    let b := x+refMean cap cost ratio ss-h
    let v := refVariance cap cost ratio ss
    have he : (fun e : ℕ => independent cap cost ratio (fun z => c+(z-h)^2)
        ss (x+cost s*e)) =
        (fun e : ℕ => cost s^2*(e : ℝ)^2 + (2*b*cost s)*e + (c+v+b^2)) := by
      funext e
      rw [ih]
      dsimp [b, v]
      ring
    rw [he, average_quadratic (geo_ok _ _ (hr s) (hr1 s))]
    change cost s^2*geoSecond (cap s) (ratio s) +
      (2*b*cost s)*geoMean (cap s) (ratio s) + (c+v+b^2) = _
    dsimp [b, v]
    ring

theorem independent_envelope_bound (cap : ι → ℕ) (cost ratio : ι → ℝ)
    (hr : ∀ s, 0 ≤ ratio s) (hr1 : ∀ s, ratio s ≤ 1)
    (hc : ∀ s, 0 ≤ cost s) (ss : List ι) (x h : ℝ) (hx : 0 ≤ x) :
    independent cap cost ratio (phaseEnvelope h) ss x ≤
      h^2+refVariance cap cost ratio ss+(x+refMean cap cost ratio ss-h)^2 := by
  have hle : ∀ (ss : List ι) (x : ℝ), 0 ≤ x →
      independent cap cost ratio (phaseEnvelope h) ss x ≤
      independent cap cost ratio (fun z => h^2+(z-h)^2) ss x := by
    intro ss
    induction ss with
    | nil => intro x hx; exact envelope_upper h x hx
    | cons s ss ih =>
      intro x hx
      simp only [independent]
      apply average_mono (geo_ok _ _ (hr s) (hr1 s))
      intro e _
      exact ih _ (add_nonneg hx (mul_nonneg (hc s) (Nat.cast_nonneg e)))
  exact (hle ss x hx).trans_eq (independent_square cap cost ratio hr hr1 ss x h (h^2))

end
end Swarm.BBFM7.PhaseDomination
