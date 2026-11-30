import BBFM.Binary.Results
import BBFM.Binary.PrefixBudget
import BBFM.Binary.Positivity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Tactic

/-!
# Literal dyadic paths

An all-depth finite positive sum for the protected source, including the
deleted root and exact tilted conditional tail bound. The two-level
tail-factor identity is the main-only version of the identity in #105;
the arbitrary-depth expansion and tilted partition function below are
the new source-level steps. No earlier-row LC/PC assumption.
-/

open Polynomial Finset BinaryResearch
open scoped BigOperators

namespace Swarm.BBFM7.LiteralDyadicPaths

noncomputable section

private lemma tail_two (m j : ℕ) (hj : j ≤ m) :
    tailFactor m j = (1 + X^2)^(m-j) *
      (tailFactor (m/2) (j/2)).comp (X^2) := by
  induction m, hj using Nat.le_induction with
  | base => simp [tailFactor_self]
  | succ m hm ih =>
    rw [tailFactor_top_step m j hm, ih, show m+1-j=m-j+1 by omega,
      pow_succ (1 + X^2 : ℤ[X]) (m-j)]
    rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩
    · rw [hr, jump_even_index, show (2*r+1)/2=(2*r)/2 by omega]
      ring
    · rw [hr, jump_odd_index, show (2*r+1)/2=r by omega,
        show (2*r+1+1)/2=r+1 by omega,
        tailFactor_top_step r (j/2) (by omega), mul_comp]
      ring

theorem prefix_dyadic_step (m a : ℕ) (ha : a ≤ m) :
    prefixNumerator m a =
      ∑ j ∈ range (a+1), (1+X)^(2*j) * (1+X^2)^(m-j) *
        (prefixNumerator (m/2) (j/2)).comp (X^2) := by
  rw [prefixNumerator_eq_blocks m a ha]
  apply sum_congr rfl
  intro j hj
  have hjm : j ≤ m := by have := mem_range.mp hj; omega
  rw [sourceBlock, tail_two m j hjm, prefixNumerator, mul_comp,
    ← numB_even_part j]
  ring

theorem prefix_dyadic_scaled (m a w : ℕ) (ha : a ≤ m) :
    (prefixNumerator m a).comp (X^w) =
      ∑ j ∈ range (a+1), (1+X^w)^(2*j) * (1+X^(2*w))^(m-j) *
        (prefixNumerator (m/2) (j/2)).comp (X^(2*w)) := by
  rw [prefix_dyadic_step m a ha, Polynomial.sum_comp]
  apply sum_congr rfl
  intro j _
  simp only [mul_comp, pow_comp, add_comp, one_comp, X_comp,
    comp_assoc, ← pow_mul]
  rw [show w*2 = 2*w by omega]

/-- At depth i the reference capacity is floor(m/2^i), the retained
singleton-pair count is j_i, and the next cutoff is floor(j_i/2).
All exponents in every term are actual nonnegative natural numbers. -/
def paths : ℕ → ℕ → ℕ → ℕ → ℤ[X]
  | 0, _, _, _ => 1
  | d+1, m, a, w =>
    ∑ j ∈ range (a+1), (1+X^w)^(2*j) * (1+X^(2*w))^(m-j) *
      paths d (m/2) (j/2) (2*w)

/-- Full finite path law, for every depth large enough to reach zero,
not just the first two dyadic levels. -/
theorem paths_eq_prefix (d m a w : ℕ) (hm : m < 2^d) (ha : a ≤ m) :
    paths d m a w = (prefixNumerator m a).comp (X^w) := by
  induction d generalizing m a w with
  | zero =>
    have hm0 : m = 0 := by norm_num at hm; omega
    have ha0 : a = 0 := by omega
    subst m
    subst a
    simp [paths, prefixNumerator, tailFactor_self, numB_zero]
  | succ d ih =>
    rw [paths, prefix_dyadic_scaled m a w ha]
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m := by have := mem_range.mp hj; omega
    have hhalf : m/2 < 2^d := by rw [pow_succ] at hm; omega
    rw [ih (m/2) (j/2) (2*w) hhalf (by omega)]

theorem paths_eq_numB (d m : ℕ) (hm : m < 2^d) :
    paths d m m 1 = numB (2*m) := by
  rw [paths_eq_prefix d m m 1 hm le_rfl, prefixNumerator,
    tailFactor_self, one_mul, pow_one, Polynomial.comp_X]

/-- Delete the unique all-zero j-path, and remove two root unit factors.
The index j in this sum is the actual root j_0 minus one. -/
def rootCore (d m : ℕ) : ℤ[X] :=
  ∑ j ∈ range m, (1+X)^(2*j) * (1+X^2)^(m-(j+1)) *
    paths d (m/2) ((j+1)/2) 2

theorem root_split (d m : ℕ) :
    paths (d+1) m m 1 = paths (d+1) m 0 1 + (1+X)^2 * rootCore d m := by
  change (∑ j ∈ range (m+1), (1+X^1)^(2*j) * (1+X^(2*1))^(m-j) *
      paths d (m/2) (j/2) (2*1)) =
    (∑ j ∈ range (0+1), (1+X^1)^(2*j) * (1+X^(2*1))^(m-j) *
      paths d (m/2) (j/2) (2*1)) + (1+X)^2 * rootCore d m
  rw [sum_range_succ', sum_range_one, rootCore, mul_sum]
  simp only [pow_one, Nat.mul_one]
  have he : (∑ j ∈ range m, (1+X)^(2*(j+1)) * (1+X^2)^(m-(j+1)) *
        paths d (m/2) ((j+1)/2) 2) =
      ∑ j ∈ range m, (1+X)^2 * ((1+X)^(2*j) * (1+X^2)^(m-(j+1)) *
        paths d (m/2) ((j+1)/2) 2) := by
    apply sum_congr rfl
    intro j _
    rw [show 2*(j+1)=2+2*j by omega, pow_add]
    ring
  rw [he]
  ring

private lemma append_allOnes' (n : ℕ) :
    appendOne (allOnes n) = allOnes (n+1) := by
  apply Subtype.ext
  apply Nat.Partition.ext
  simp [appendOne, allOnes, Multiset.replicate_succ]

theorem zero_prefix (m : ℕ) :
    prefixNumerator m 0 = hBPartition (2*m) (allOnes (2*m)).val := by
  induction m with
  | zero => simp [prefixNumerator, tailFactor_self, numB_zero, hBPartition, allOnes]
  | succ m ih =>
    rw [prefixNumerator_top_step m 0 (by omega), ih,
      show 2*(m+1)=2*m+2 by omega]
    have he : appendOne (appendOne (allOnes (2*m))) = allOnes (2*m+2) := by
      rw [append_allOnes', append_allOnes']
    rw [← he]
    exact (summand_appendTwo m (allOnes (2*m))).symm

/-- Source-level identity for the actual all-ones summand, not a surrogate
subtraction. This identifies the root-deleted path sum with the exact
positive quotient of #86. -/
theorem root_core_identity (d m : ℕ) (hm : m < 2^(d+1)) :
    numB (2*m) = hBPartition (2*m) (allOnes (2*m)).val +
      (1+X)^2 * rootCore d m := by
  rw [← paths_eq_numB (d+1) m hm, root_split,
    paths_eq_prefix (d+1) m 0 1 hm (by omega), pow_one, Polynomial.comp_X,
    zero_prefix]

theorem root_core_unique (d m : ℕ) (hm : m < 2^(d+1)) (C : ℤ[X])
    (hC : numB (2*m) = hBPartition (2*m) (allOnes (2*m)).val +
      (1+X)^2 * C) :
    C = rootCore d m := by
  have hne : (1+X : ℤ[X]) ≠ 0 := by
    intro h
    have he := congrArg (fun P : ℤ[X] => P.coeff 0) h
    norm_num [coeff_add] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hne)
  exact add_left_cancel (hC.symm.trans (root_core_identity d m hm))

/-- Actual nonnegative completion partition function for a layer with
arbitrary lower root cutoff. The general ratio function also accommodates
the modulus-reweighted law used in #160. -/
def layerMass (r : ℝ) (next : ℕ → ℝ) (m lo a : ℕ) : ℝ :=
  ∑ j ∈ range (a+1-lo), r^(m-(lo+j)) * next ((lo+j)/2)

def mass (r : ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _ => 1
  | d+1, m, a, w => layerMass (r w) (fun b => mass r d (m/2) b (2*w)) m 0 a

theorem mass_nonneg (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (d m a w : ℕ) : 0 ≤ mass r d m a w := by
  induction d generalizing m a w with
  | zero => simp [mass]
  | succ d ih =>
    rw [mass, layerMass]
    exact sum_nonneg (fun j _ => mul_nonneg (pow_nonneg (hr w) _)
      (ih (m/2) ((0+j)/2) (2*w)))

theorem mass_mono (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (d m w : ℕ) : Monotone (fun a => mass r d m a w) := by
  intro a b hab
  cases d with
  | zero => simp [mass]
  | succ d =>
    simp only [mass, layerMass, Nat.sub_zero, Nat.zero_add]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun j _ _ => mul_nonneg (pow_nonneg (hr w) _)
        (mass_nonneg r hr d (m/2) (j/2) (2*w)))

private lemma sum_shift_le (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (n h : ℕ) :
    (∑ j ∈ range n, f (j+h)) ≤ ∑ j ∈ range (n+h), f j := by
  induction n with
  | zero => simp only [range_zero, sum_empty, Nat.zero_add]; exact sum_nonneg (fun j _ => hf j)
  | succ n ih =>
    rw [sum_range_succ, show n+1+h=n+h+1 by omega, sum_range_succ]
    exact add_le_add_right ih _

/-- Conditional excess tail: shift the root index up by h and keep the
actual continuation weight. The map is injective; monotonicity of the
downstream cutoff gives the needed comparison, even for root lo=1. -/
theorem layer_tail (r : ℝ) (hr : 0 ≤ r) (next : ℕ → ℝ)
    (hn : ∀ j, 0 ≤ next j) (hm : Monotone next)
    (m lo a h : ℕ) (ha : a ≤ m) (hlo : lo ≤ a-h) (hh : h ≤ a) :
    layerMass r next m lo (a-h) ≤ r^h * layerMass r next m lo a := by
  let f : ℕ → ℝ := fun j => r^(m-(lo+j)) * next ((lo+j)/2)
  have hf : ∀ j, 0 ≤ f j := fun j => mul_nonneg (pow_nonneg hr _) (hn _)
  change (∑ j ∈ range (a-h+1-lo), f j) ≤ r^h * ∑ j ∈ range (a+1-lo), f j
  calc
    _ ≤ ∑ j ∈ range (a-h+1-lo), r^h * f (j+h) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have he : m-(lo+j) = h+(m-(lo+(j+h))) := by omega
      have hnext : next ((lo+j)/2) ≤ next ((lo+(j+h))/2) :=
        hm (by omega)
      dsimp [f]
      rw [he, pow_add]
      calc
        _ = r^h * (r^(m-(lo+(j+h))) * next ((lo+j)/2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnext (pow_nonneg hr _)) (pow_nonneg hr _)
    _ = r^h * (∑ j ∈ range (a-h+1-lo), f (j+h)) := by rw [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
      have hs := sum_shift_le f hf (a-h+1-lo) h
      rwa [show a-h+1-lo+h=a+1-lo by omega] at hs

theorem conditional_lag_tail (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (d m lo a h w : ℕ) (ha : a ≤ m) (hlo : lo ≤ a-h) (hh : h ≤ a) :
    layerMass (r w) (fun b => mass r d (m/2) b (2*w)) m lo (a-h) ≤
      (r w)^h * layerMass (r w) (fun b => mass r d (m/2) b (2*w)) m lo a :=
  layer_tail (r w) (hr w) _ (fun b => mass_nonneg r hr d (m/2) b (2*w))
    (mass_mono r hr d (m/2) (2*w)) m lo a h ha hlo hh

/-- Total event weight, with the empty tail handled explicitly rather than
by saturating natural subtraction. -/
def eventMass (r : ℝ) (next : ℕ → ℝ) (m lo a h : ℕ) : ℝ :=
  if h ≤ a ∧ lo ≤ a-h then layerMass r next m lo (a-h) else 0

theorem event_tail (r : ℝ) (hr : 0 ≤ r) (next : ℕ → ℝ)
    (hn : ∀ j, 0 ≤ next j) (hm : Monotone next)
    (m lo a h : ℕ) (ha : a ≤ m) :
    eventMass r next m lo a h ≤ r^h * layerMass r next m lo a := by
  unfold eventMass
  split_ifs with hh
  · exact layer_tail r hr next hn hm m lo a h ha hh.2 hh.1
  · apply mul_nonneg (pow_nonneg hr _)
    exact sum_nonneg (fun j _ => mul_nonneg (pow_nonneg hr _) (hn _))

theorem event_is_lag_excess (m a j h : ℕ) (ha : a ≤ m) (hj : j ≤ a) :
    h ≤ (m-j)-(m-a) ↔ j+h ≤ a := by omega

/-- Normalized tail bound whenever the actual finite completion law has
positive mass. No independence of the choices is assumed. -/
theorem conditional_probability_tail (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (d m lo a h w : ℕ) (ha : a ≤ m)
    (hp : 0 < layerMass (r w) (fun b => mass r d (m/2) b (2*w)) m lo a) :
    eventMass (r w) (fun b => mass r d (m/2) b (2*w)) m lo a h /
      layerMass (r w) (fun b => mass r d (m/2) b (2*w)) m lo a ≤ (r w)^h := by
  apply (div_le_iff₀ hp).mpr
  exact event_tail (r w) (hr w) _
    (fun b => mass_nonneg r hr d (m/2) b (2*w))
    (mass_mono r hr d (m/2) (2*w)) m lo a h ha

/-- The positive real tilt is exact: the local path-dependent factor
is a ratio of actual evaluations, not an approximation. -/
def tiltRatio (z : ℝ) (w : ℕ) : ℝ := (1+z^(2*w))/(1+z^w)^2

def baseMass (z : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | d+1, m, w => (1+z^w)^(2*m) * baseMass z d (m/2) (2*w)

def evalR (z : ℝ) : ℤ[X] →+* ℝ :=
  Polynomial.eval₂RingHom (Int.castRingHom ℝ) z

private lemma evalR_X (z : ℝ) : evalR z X = z := by
  change (X : ℤ[X]).eval₂ (Int.castRingHom ℝ) z = z
  exact Polynomial.eval₂_X _ _

theorem tiltRatio_nonneg (z : ℝ) (hz : 0 ≤ z) (w : ℕ) :
    0 ≤ tiltRatio z w := by unfold tiltRatio; positivity

private lemma local_eval (z : ℝ) (hz : 0 ≤ z) (m j w : ℕ) (hj : j ≤ m) :
    (1+z^w)^(2*j) * (1+z^(2*w))^(m-j) =
      (1+z^w)^(2*m) * (tiltRatio z w)^(m-j) := by
  have hp : (1+z^w) ≠ 0 := by positivity
  unfold tiltRatio
  let A : ℝ := 1+z^w
  let B : ℝ := 1+z^(2*w)
  change A^(2*j)*B^(m-j) = A^(2*m)*(B/A^2)^(m-j)
  rw [show 2*m=2*j+2*(m-j) by omega, pow_add A (2*j) (2*(m-j)),
    div_pow, pow_mul A 2 (m-j)]
  have hA : A ≠ 0 := hp
  have hD : (A^2)^(m-j) ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 hA)
  field_simp [hD, hA] <;> ring

/-- Exact evaluation of the actual path law, with a positive baseline
independent of the cutoff. Thus the unnormalized mass really is the
source's tilted path partition function. -/
theorem eval_paths (z : ℝ) (hz : 0 ≤ z) (d m a w : ℕ) (ha : a ≤ m) :
    evalR z (paths d m a w) =
      baseMass z d m w * mass (tiltRatio z) d m a w := by
  induction d generalizing m a w with
  | zero => simp [paths, baseMass, mass]
  | succ d ih =>
    simp only [paths, map_sum, map_mul, map_pow, map_add, map_one, evalR_X,
      baseMass, mass, layerMass, Nat.sub_zero, Nat.zero_add]
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m := by have := mem_range.mp hj; omega
    rw [ih (m/2) (j/2) (2*w) (by omega), local_eval z hz m j w hjm]
    ring

theorem eval_source_prefix (z : ℝ) (hz : 0 ≤ z) (d m a w : ℕ)
    (hd : m < 2^d) (ha : a ≤ m) :
    evalR z ((prefixNumerator m a).comp (X^w)) =
      baseMass z d m w * mass (tiltRatio z) d m a w := by
  rw [← paths_eq_prefix d m a w hd ha, eval_paths z hz d m a w ha]

/-- At the root, the removal of two unit factors is a common positive
scalar on the whole retained path law. The cutoff lo=1 removes exactly
the all-ones path. -/
theorem eval_root_core (z : ℝ) (hz : 0 ≤ z) (d m : ℕ) :
    (1+z)^2 * evalR z (rootCore d m) =
      baseMass z (d+1) m 1 *
        layerMass (tiltRatio z 1) (fun b => mass (tiltRatio z) d (m/2) b 2) m 1 m := by
  simp only [rootCore, map_sum, map_mul, map_pow, map_add, map_one, evalR_X,
    baseMass, pow_one, Nat.mul_one, layerMass, Nat.add_sub_cancel]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjm : j+1 ≤ m := by have := mem_range.mp hj; omega
  have he := local_eval z hz m (j+1) 1 hjm
  simp only [pow_one, Nat.mul_one] at he
  rw [eval_paths z hz d (m/2) ((j+1)/2) 2 (by omega)]
  rw [show 1+j=j+1 by omega]
  calc
    _ = ((1+z)^(2*(j+1)) * (1+z^2)^(m-(j+1))) *
          (baseMass z d (m/2) 2 * mass (tiltRatio z) d (m/2) ((j+1)/2) 2) := by
      rw [show 2*(j+1)=2+2*j by omega, pow_add]
      ring
    _ = _ := by rw [he]; ring

/-- Generic factor-weight path sum. For complex reweighting A and B are
norms of the two actual local polynomial factors, not norms of sums. -/
def weightedPaths (A B : ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _ => 1
  | d+1, m, a, w =>
    ∑ j ∈ range (a+1), A w^(2*j) * B w^(m-j) *
      weightedPaths A B d (m/2) (j/2) (2*w)

def weightedBase (A : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | d+1, m, w => A w^(2*m) * weightedBase A d (m/2) (2*w)

def factorRatio (A B : ℕ → ℝ) (w : ℕ) : ℝ := B w / (A w)^2

private lemma generic_factor (A B : ℝ) (hA : A ≠ 0) (m j : ℕ) (hj : j ≤ m) :
    A^(2*j)*B^(m-j) = A^(2*m)*(B/A^2)^(m-j) := by
  rw [show 2*m=2*j+2*(m-j) by omega, pow_add A (2*j) (2*(m-j)),
    div_pow, pow_mul A 2 (m-j)]
  have hd : (A^2)^(m-j) ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 hA)
  field_simp [hd, hA] <;> ring

theorem weighted_paths_factor (A B : ℕ → ℝ) (hA : ∀ w, A w ≠ 0)
    (d m a w : ℕ) (ha : a ≤ m) :
    weightedPaths A B d m a w =
      weightedBase A d m w * mass (factorRatio A B) d m a w := by
  induction d generalizing m a w with
  | zero => simp [weightedPaths, weightedBase, mass]
  | succ d ih =>
    simp only [weightedPaths, weightedBase, mass, layerMass, Nat.zero_add, Nat.sub_zero]
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m := by have := mem_range.mp hj; omega
    rw [ih (m/2) (j/2) (2*w) (by omega), generic_factor (A w) (B w) (hA w) m j hjm]
    unfold factorRatio
    ring

/-- The absolute value of EACH actual complex path factor. Taking norms
after summing paths would be a different (and incorrect) law. -/
theorem complex_layer_norm (t : ℂ) (m j w : ℕ) :
    ‖(1+t^w)^(2*j)*(1+t^(2*w))^(m-j)‖ =
      ‖1+t^w‖^(2*j) * ‖1+t^(2*w)‖^(m-j) := by
  rw [norm_mul, norm_pow, norm_pow]

def complexA (t : ℂ) (w : ℕ) : ℝ := ‖1+t^w‖
def complexB (t : ℂ) (w : ℕ) : ℝ := ‖1+t^(2*w)‖

theorem complex_ratio_nonneg (t : ℂ) (w : ℕ) :
    0 ≤ factorRatio (complexA t) (complexB t) w := by
  unfold factorRatio complexA complexB
  positivity

/-- The exact modulus partition function, with local weights replaced by
the norm of the complex factor, has the same finite completion structure.
For |t|<1 the nonzero hypothesis is automatic at positive dyadic weights. -/
theorem complex_modulus_mass (t : ℂ) (hA : ∀ w, complexA t w ≠ 0)
    (d m a w : ℕ) (ha : a ≤ m) :
    weightedPaths (complexA t) (complexB t) d m a w =
      weightedBase (complexA t) d m w *
        mass (factorRatio (complexA t) (complexB t)) d m a w :=
  weighted_paths_factor _ _ hA d m a w ha

theorem complex_modulus_conditional_tail (t : ℂ)
    (d m lo a h w : ℕ) (ha : a ≤ m)
    (hp : 0 < layerMass (factorRatio (complexA t) (complexB t) w)
      (fun b => mass (factorRatio (complexA t) (complexB t)) d (m/2) b (2*w)) m lo a) :
    eventMass (factorRatio (complexA t) (complexB t) w)
      (fun b => mass (factorRatio (complexA t) (complexB t)) d (m/2) b (2*w)) m lo a h /
    layerMass (factorRatio (complexA t) (complexB t) w)
      (fun b => mass (factorRatio (complexA t) (complexB t)) d (m/2) b (2*w)) m lo a ≤
      (factorRatio (complexA t) (complexB t) w)^h :=
  conditional_probability_tail _ (complex_ratio_nonneg t) d m lo a h w ha hp

end

#print axioms complex_modulus_mass
#print axioms complex_modulus_conditional_tail
#print axioms paths_eq_numB
#print axioms root_core_identity
#print axioms root_core_unique
#print axioms conditional_lag_tail
#print axioms conditional_probability_tail
#print axioms eval_source_prefix
#print axioms eval_root_core

end Swarm.BBFM7.LiteralDyadicPaths
