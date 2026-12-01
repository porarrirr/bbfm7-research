import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! The literal omitted high relative dyadic levels in #160, section 2.
The proof uses the actual capacity constraint: a scale beyond N contributes
zero. Thus at most four high levels can be nonzero. No MPFR enclosures,
geometric infinite series, or earlier-row shape hypothesis are needed. -/

noncomputable section
namespace Swarm.BBFM7.OmittedHigh

open Set
open scoped BigOperators

def prob (z : ℝ) : ℝ := z / (1+z)
def phase (z x : ℝ) : ℝ :=
  Real.arctan (z*Real.sin x/(1+z*Real.cos x))
def deficit (z x : ℝ) : ℝ := prob z*x-phase z x
def carry (z x : ℝ) : ℝ := 2*phase z x-phase (z^2) (2*x)
def logOne (z x : ℝ) : ℝ :=
  Real.log (1-4*prob z*(1-prob z)*Real.sin (x/2)^2)
def logTwo (z x : ℝ) : ℝ := logOne (z^2) (2*x)/2

private theorem arctan_le_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x := by
  let f : ℝ → ℝ := fun u => u-Real.arctan u
  have hd (u : ℝ) : HasDerivAt f (1-1/(1+u^2)) u :=
    (hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)
  have hm : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · intro u _
      exact (hd u).continuousAt.continuousWithinAt
    · intro u _
      exact (hd u).differentiableAt.differentiableWithinAt
    · intro u _
      rw [(hd u).deriv]
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (by positivity : 0 < 1+u^2)).2
      nlinarith only [sq_nonneg u]
  have h := hm ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simpa [f, sub_nonneg] using h

private theorem abs_arctan_bound (x : ℝ) : |Real.arctan x| ≤ |x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, abs_of_nonneg (Real.arctan_nonneg.mpr hx)]
    exact arctan_le_nonneg hx
  · have hn : x ≤ 0 := le_of_not_ge hx
    have h := arctan_le_nonneg (neg_nonneg.mpr hn)
    rw [Real.arctan_neg] at h
    rw [abs_of_nonpos hn, abs_of_nonpos (Real.arctan_le_zero.mpr hn)]
    exact h

private theorem prob_bounds {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ prob z ∧ prob z ≤ z := by
  unfold prob
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < 1+z)).2
    nlinarith only [sq_nonneg z]

theorem phase_bound {z x : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1/8) :
    |phase z x| ≤ 2*z := by
  have hd : 1/2 ≤ 1+z*Real.cos x := by
    have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x) hz
    linarith
  have hdp : 0 < 1+z*Real.cos x := by linarith
  have hs : |Real.sin x| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩
  unfold phase
  calc
    _ ≤ |z*Real.sin x/(1+z*Real.cos x)| := abs_arctan_bound _
    _ = z*|Real.sin x|/(1+z*Real.cos x) := by
      rw [abs_div, abs_mul, abs_of_nonneg hz, abs_of_pos hdp]
    _ ≤ 2*z := by
      apply (div_le_iff₀ hdp).2
      have h1 := mul_le_mul_of_nonneg_left hs hz
      have h2 := mul_le_mul_of_nonneg_right hd (show 0 ≤ 2*z by positivity)
      linarith

theorem deficit_bound {z x : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1/8)
    (hx : 0 ≤ x) : |deficit z x| ≤ z*(x+2) := by
  obtain ⟨hp, hpz⟩ := prob_bounds hz
  unfold deficit
  rw [sub_eq_add_neg]
  calc
    _ ≤ |prob z*x|+|-phase z x| := abs_add_le _ _
    _ = prob z*x+|phase z x| := by
      rw [abs_mul, abs_of_nonneg hp, abs_of_nonneg hx, abs_neg]
    _ ≤ z*x+2*z := add_le_add (mul_le_mul_of_nonneg_right hpz hx)
      (phase_bound hz hz1)
    _ = _ := by ring

private theorem square_le_self {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1/8) :
    z^2 ≤ z := by
  nlinarith only [mul_nonneg hz (show 0 ≤ 1-z by linarith)]

theorem carry_bound {z x : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1/8) :
    |carry z x| ≤ 6*z := by
  have hz2 := square_le_self hz hz1
  have h2 := phase_bound (z := z^2) (x := 2*x) (sq_nonneg z) (hz2.trans hz1)
  unfold carry
  rw [sub_eq_add_neg]
  calc
    _ ≤ |2*phase z x|+|-phase (z^2) (2*x)| := abs_add_le _ _
    _ = 2*|phase z x|+|phase (z^2) (2*x)| := by
      rw [abs_mul, abs_neg]
      norm_num
    _ ≤ 2*(2*z)+2*z^2 :=
      add_le_add (mul_le_mul_of_nonneg_left (phase_bound hz hz1) (by norm_num)) h2
    _ ≤ _ := by linarith

private theorem log_loss {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1/2) :
    |Real.log (1-a)| ≤ 2*a := by
  have hp : 0 < 1-a := by linarith
  have hinv : (1-a)⁻¹ ≤ 1+2*a := by
    rw [← one_div]
    apply (div_le_iff₀ hp).2
    nlinarith only [mul_nonneg ha (show 0 ≤ 1-2*a by linarith)]
  have hlo := Real.one_sub_inv_le_log_of_pos hp
  have hhi := Real.log_le_sub_one_of_pos hp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem logOne_bound {z x : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1/8) :
    |logOne z x| ≤ 8*z := by
  obtain ⟨hp, hpz⟩ := prob_bounds hz
  let v := prob z*(1-prob z)
  have hv0 : 0 ≤ v := mul_nonneg hp (by linarith)
  have hv : v ≤ z := by
    dsimp [v]
    nlinarith only [hpz, sq_nonneg (prob z)]
  have hs : Real.sin (x/2)^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (Real.sin_le_one (x/2)))
      (show 0 ≤ 1+Real.sin (x/2) by linarith [Real.neg_one_le_sin (x/2)])]
  let a := 4*v*Real.sin (x/2)^2
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha : a ≤ 4*z := by
    have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*v by positivity)
    dsimp [a] at *
    linarith
  have hh := log_loss ha0 (show a ≤ 1/2 by linarith)
  have ha_eq : a = 4*prob z*(1-prob z)*Real.sin (x/2)^2 := by
    dsimp [a, v]
    ring
  unfold logOne
  rw [← ha_eq]
  linarith

theorem logTwo_bound {z x : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1/8) :
    |logTwo z x| ≤ 8*z := by
  have hz2 := square_le_self hz hz1
  have h := logOne_bound (z := z^2) (x := 2*x) (sq_nonneg z) (hz2.trans hz1)
  unfold logTwo
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

def tiny : ℝ := 1/2^64

private theorem exp_nat_eq (n : ℕ) : Real.exp (n:ℝ) = Real.exp 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, Real.exp_add, ih, pow_succ]

theorem exp_high {t : ℝ} (ht : 64 ≤ t) : Real.exp (-t) ≤ tiny := by
  have hbase : (2:ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1:ℝ)]
  have he : (2:ℝ)^64 ≤ Real.exp 64 := by
    calc
      _ ≤ Real.exp 1 ^ 64 :=
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hbase 64
      _ = Real.exp 64 := by simp [← exp_nat_eq 64]
  calc
    Real.exp (-t) ≤ Real.exp (-64) := Real.exp_le_exp.mpr (by linarith)
    _ = 1/Real.exp 64 := by rw [Real.exp_neg, one_div]
    _ ≤ tiny := one_div_le_one_div_of_le (by positivity) he

private theorem pow_ge_one (i : ℕ) : (1:ℝ) ≤ 2^i := by
  induction i with
  | zero => norm_num
  | succ i ih => rw [pow_succ]; linarith

def scale (T : ℝ) (i : ℕ) : ℝ := T*2^i

private theorem scale_ge {T : ℝ} (hT : 64 ≤ T) (i : ℕ) :
    64 ≤ scale T i := by
  unfold scale
  have h := mul_le_mul_of_nonneg_left (pow_ge_one i) (show 0 ≤ T by linarith)
  linarith

private theorem scale_ge_four {T : ℝ} (hT : 64 ≤ T) {i : ℕ} (hi : 4 ≤ i) :
    1024 ≤ scale T i := by
  have hp : (2:ℝ)^i = 16*2^(i-4) := by
    calc
      _ = 2^(4+(i-4)) := congrArg (fun j : ℕ => (2:ℝ)^j) (by omega)
      _ = _ := by rw [pow_add]; norm_num
  unfold scale
  rw [hp]
  have h := mul_le_mul_of_nonneg_left (pow_ge_one (i-4))
    (show 0 ≤ T*16 by linarith)
  nlinarith only [h, hT]

/-- The three actual weighted omitted-level terms, with the true count n
and a lag l≤n. The capacity inequality also permits absent levels (n=0). -/
theorem level_budget (t beta : ℝ) (n l : ℕ)
    (ht : 64 ≤ t) (hb : 0 ≤ beta) (hb8 : beta ≤ 8)
    (hn : (n:ℝ)*t ≤ 512) (hl : l ≤ n) :
    2*(n:ℝ)*|deficit (Real.exp (-t)) (t*beta)| ≤ 8224*tiny ∧
    (l:ℝ)*|carry (Real.exp (-t)) (t*beta)| ≤ 8224*tiny ∧
    |((n:ℝ)-(l:ℝ))*logOne (Real.exp (-t)) (t*beta) +
      (l:ℝ)*logTwo (Real.exp (-t)) (t*beta)| ≤ 8224*tiny := by
  let z := Real.exp (-t)
  let x := t*beta
  have hz : 0 ≤ z := (Real.exp_pos _).le
  have hzT : z ≤ tiny := exp_high ht
  have hz8 : z ≤ 1/8 := hzT.trans (by norm_num [tiny])
  have hx : 0 ≤ x := mul_nonneg (by linarith) hb
  have hn8 : (n:ℝ) ≤ 8 := by
    have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ (n:ℝ) by positivity)
    linarith
  have hlr : (l:ℝ) ≤ n := by exact_mod_cast hl
  have hnx : (n:ℝ)*x ≤ 4096 := by
    calc
      _ = ((n:ℝ)*t)*beta := by dsimp [x]; ring
      _ ≤ 512*beta := mul_le_mul_of_nonneg_right hn hb
      _ ≤ _ := by linarith
  have hda := deficit_bound (x := x) hz hz8 hx
  have hca := carry_bound (x := x) hz hz8
  have hL1 := logOne_bound (x := x) hz hz8
  have hL2 := logTwo_bound (x := x) hz hz8
  change 2*(n:ℝ)*|deficit z x| ≤ 8224*tiny ∧
    (l:ℝ)*|carry z x| ≤ 8224*tiny ∧
    |((n:ℝ)-(l:ℝ))*logOne z x+(l:ℝ)*logTwo z x| ≤ 8224*tiny
  constructor
  · calc
      _ ≤ (2*(n:ℝ))*(z*(x+2)) :=
        mul_le_mul_of_nonneg_left hda (by positivity)
      _ = (2*((n:ℝ)*x)+4*(n:ℝ))*z := by ring
      _ ≤ 8224*z := mul_le_mul_of_nonneg_right (by linarith) hz
      _ ≤ _ := mul_le_mul_of_nonneg_left hzT (by norm_num)
  constructor
  · calc
      _ ≤ (l:ℝ)*(6*z) := mul_le_mul_of_nonneg_left hca (by positivity)
      _ = (6*(l:ℝ))*z := by ring
      _ ≤ 8224*z := mul_le_mul_of_nonneg_right (by linarith) hz
      _ ≤ _ := mul_le_mul_of_nonneg_left hzT (by norm_num)
  · have hdiff : 0 ≤ (n:ℝ)-(l:ℝ) := by linarith
    calc
      _ ≤ |((n:ℝ)-(l:ℝ))*logOne z x|+|(l:ℝ)*logTwo z x| := abs_add_le _ _
      _ = ((n:ℝ)-(l:ℝ))*|logOne z x|+(l:ℝ)*|logTwo z x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hdiff, abs_of_nonneg (by positivity : 0 ≤ (l:ℝ))]
      _ ≤ ((n:ℝ)-(l:ℝ))*(8*z)+(l:ℝ)*(8*z) :=
        add_le_add (mul_le_mul_of_nonneg_left hL1 hdiff)
          (mul_le_mul_of_nonneg_left hL2 (by positivity))
      _ = (8*(n:ℝ))*z := by ring
      _ ≤ 8224*z := mul_le_mul_of_nonneg_right (by linarith) hz
      _ ≤ _ := mul_le_mul_of_nonneg_left hzT (by norm_num)

private theorem sum_four (f : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ i, f i ≤ C) (hz : ∀ i, 4 ≤ i → f i = 0) (d : ℕ) :
    (∑ i ∈ Finset.range d, f i) ≤ 4*C := by
  have h (e : ℕ) : (∑ i ∈ Finset.range e, f i) ≤ ((min e 4 : ℕ):ℝ)*C := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ]
      by_cases he : e < 4
      · rw [Nat.min_eq_left (show e+1 ≤ 4 by omega)]
        rw [Nat.min_eq_left (show e ≤ 4 by omega)] at ih
        push_cast
        linarith [hf e]
      · have he4 : 4 ≤ e := by omega
        rw [Nat.min_eq_right (show 4 ≤ e+1 by omega), hz e he4, add_zero]
        rw [Nat.min_eq_right he4] at ih
        exact ih
  exact (h d).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.min_le_right d 4) hC)

/-- All omitted relative levels j≥7, with arbitrary finite depth and actual
lags. T is the first omitted scale (128*u). The conclusion bounds the sums
of absolute contributions, hence also every signed sum and every averaging
over the finite source paths. -/
theorem omitted_high_budget (T beta : ℝ) (d : ℕ) (n l : ℕ → ℕ)
    (hT : 64 ≤ T) (hb : 0 ≤ beta) (hb8 : beta ≤ 8)
    (hc : ∀ i, (n i:ℝ)*scale T i ≤ 512) (hl : ∀ i, l i ≤ n i) :
    (∑ i ∈ Finset.range d, 2*(n i:ℝ)*
      |deficit (Real.exp (-scale T i)) (scale T i*beta)|) ≤ 1/10^12 ∧
    (∑ i ∈ Finset.range d, (l i:ℝ)*
      |carry (Real.exp (-scale T i)) (scale T i*beta)|) ≤ 1/10^12 ∧
    (∑ i ∈ Finset.range d,
      |((n i:ℝ)-(l i:ℝ))*logOne (Real.exp (-scale T i)) (scale T i*beta)+
       (l i:ℝ)*logTwo (Real.exp (-scale T i)) (scale T i*beta)|) ≤ 1/10^12 := by
  have hzero (i : ℕ) (hi : 4 ≤ i) : n i = 0 ∧ l i = 0 := by
    have ht := scale_ge_four hT hi
    have hn0 : n i = 0 := by
      by_contra h
      have hn : (1:ℝ) ≤ (n i:ℝ) := by exact_mod_cast (show 1 ≤ n i by omega)
      have hm := mul_le_mul_of_nonneg_right hn (show 0 ≤ scale T i by linarith)
      linarith [hc i]
    exact ⟨hn0, by have h := hl i; omega⟩
  have hlevel (i : ℕ) := level_budget (scale T i) beta (n i) (l i)
    (scale_ge hT i) hb hb8 (hc i) (hl i)
  have hC : 0 ≤ 8224*tiny := by norm_num [tiny]
  have hsmall : 4*(8224*tiny) ≤ (1:ℝ)/10^12 := by norm_num [tiny]
  refine ⟨?_, ?_, ?_⟩
  · apply le_trans (sum_four _ _ hC (fun i => (hlevel i).1) ?_ d) hsmall
    intro i hi
    simp [(hzero i hi).1]
  · apply le_trans (sum_four _ _ hC (fun i => (hlevel i).2.1) ?_ d) hsmall
    intro i hi
    simp [(hzero i hi).2]
  · apply le_trans (sum_four _ _ hC (fun i => (hlevel i).2.2) ?_ d) hsmall
    intro i hi
    simp [(hzero i hi).1, (hzero i hi).2]

/-- The exact floor capacities of #160 imply the hypothesis of the preceding
theorem, including at integer endpoints of the continuous N/u boxes. -/
theorem literal_capacity (u N : ℝ) (hu : 1/2 ≤ u) (hN : 0 ≤ N)
    (hN1 : N ≤ 512) (i : ℕ) :
    (⌊N/scale (128*u) i⌋₊:ℝ)*scale (128*u) i ≤ 512 := by
  have ht : 0 < scale (128*u) i := by
    have h := scale_ge (T := 128*u) (by linarith) i
    linarith
  have hf := Nat.floor_le (div_nonneg hN ht.le : 0 ≤ N/scale (128*u) i)
  exact ((le_div_iff₀ ht).mp hf).trans hN1


/-- Unconditional analytic budget for the literal omitted counts in the
certificate. The lag constraint is just the source support, not a shape,
stochastic, or numerical premise. -/
theorem literal_omitted_high_budget (u N beta : ℝ) (d : ℕ) (l : ℕ → ℕ)
    (hu : 1/2 ≤ u) (hN : 0 ≤ N) (hN1 : N ≤ 512)
    (hb : 0 ≤ beta) (hb8 : beta ≤ 8)
    (hl : ∀ i, l i ≤ ⌊N/scale (128*u) i⌋₊) :
    let T := 128*u
    let n := fun i => ⌊N/scale T i⌋₊
    (∑ i ∈ Finset.range d, 2*(n i:ℝ)*
      |deficit (Real.exp (-scale T i)) (scale T i*beta)|) ≤ 1/10^12 ∧
    (∑ i ∈ Finset.range d, (l i:ℝ)*
      |carry (Real.exp (-scale T i)) (scale T i*beta)|) ≤ 1/10^12 ∧
    (∑ i ∈ Finset.range d,
      |((n i:ℝ)-(l i:ℝ))*logOne (Real.exp (-scale T i)) (scale T i*beta)+
       (l i:ℝ)*logTwo (Real.exp (-scale T i)) (scale T i*beta)|) ≤ 1/10^12 := by
  exact omitted_high_budget (128*u) beta d
    (fun i => ⌊N/scale (128*u) i⌋₊) l (by linarith) hb hb8
    (literal_capacity u N hu hN hN1) hl

end Swarm.BBFM7.OmittedHigh
