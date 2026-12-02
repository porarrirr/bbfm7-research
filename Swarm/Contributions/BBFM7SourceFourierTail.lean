import Swarm.Contributions.BBFM7LiteralDyadicPaths
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
Source-level high-frequency suppression for the actual root-deleted
positive core and source. Uses the exact literal path and conditional-tail
theorems of #180; no LC/PC or numerical interval hypothesis.
-/

open Polynomial Finset BinaryResearch
open scoped BigOperators
open Swarm.BBFM7.LiteralDyadicPaths

namespace Swarm.BBFM7.SourceFourierTail

noncomputable section

def evalC (t : ℂ) : ℤ[X] →+* ℂ :=
  Polynomial.eval₂RingHom (Int.castRingHom ℂ) t

private lemma evalC_X (t : ℂ) : evalC t X = t := by
  exact Polynomial.eval₂_X _ _

private lemma evalR_X' (z : ℝ) : evalR z X = z := by
  exact Polynomial.eval₂_X _ _

lemma factor_bound (t : ℂ) (z : ℝ) (ht : ‖t‖ = z) (w : ℕ) :
    ‖1+t^w‖ ≤ 1+z^w := by
  calc
    _ ≤ ‖(1:ℂ)‖ + ‖t^w‖ := norm_add_le _ _
    _ = _ := by rw [norm_one, norm_pow, ht]

/-- Exact source suffix norm comparison at a complex point on the
real-tilted circle, without estimating the modulus of a sum by an
incorrect modulus-weight partition equality. -/
theorem norm_eval_paths_le (t : ℂ) (z : ℝ) (ht : ‖t‖ = z)
    (d m a w : ℕ) :
    ‖evalC t (paths d m a w)‖ ≤ evalR z (paths d m a w) := by
  have hz : 0 ≤ z := ht ▸ norm_nonneg t
  induction d generalizing m a w with
  | zero => simp [paths]
  | succ d ih =>
    simp only [paths, map_sum, map_mul, map_pow, map_add, map_one,
      evalC_X, evalR_X']
    calc
      _ ≤ ∑ j ∈ range (a+1),
          ‖(1+t^w)^(2*j) * (1+t^(2*w))^(m-j) *
            evalC t (paths d (m/2) (j/2) (2*w))‖ :=
        norm_sum_le _ _
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        rw [norm_mul, norm_mul, norm_pow, norm_pow]
        apply mul_le_mul
        · apply mul_le_mul
          · exact pow_le_pow_left₀ (norm_nonneg _) (factor_bound t z ht w) _
          · exact pow_le_pow_left₀ (norm_nonneg _) (factor_bound t z ht (2*w)) _
          · positivity
          · positivity
        · exact ih (m/2) (j/2) (2*w)
        · positivity
        · positivity

/-- Includes the literal source (lo=0,q=0), once-smoothed core
(lo=1,q=1), and core (lo=1,q=2). -/
def family (d m lo q : ℕ) : ℤ[X] :=
  ∑ i ∈ range (m+1-lo),
    (1+X)^(2*(lo+i)-q) * (1+X^2)^(m-(lo+i)) *
      paths d (m/2) ((lo+i)/2) 2

theorem family_source (d m : ℕ) :
    family d m 0 0 = paths (d+1) m m 1 := by
  simp [family, paths]

theorem family_core (d m : ℕ) : family d m 1 2 = rootCore d m := by
  unfold family rootCore
  simp only [Nat.add_sub_cancel]
  apply sum_congr rfl
  intro i hi
  rw [show 2*(1+i)-2=2*i by omega, show 1+i=i+1 by omega]

theorem family_once_core (d m : ℕ) : family d m 1 1 = (1+X)*rootCore d m := by
  unfold family rootCore
  simp only [Nat.add_sub_cancel, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [show 2*(1+i)-1=2*i+1 by omega, show 1+i=i+1 by omega, pow_succ]
  ring

def realTerm (z : ℝ) (d m lo q i : ℕ) : ℝ :=
  (1+z)^(2*(lo+i)-q) * (1+z^2)^(m-(lo+i)) *
    evalR z (paths d (m/2) ((lo+i)/2) 2)

def complexTerm (t : ℂ) (d m lo q i : ℕ) : ℂ :=
  (1+t)^(2*(lo+i)-q) * (1+t^2)^(m-(lo+i)) *
    evalC t (paths d (m/2) ((lo+i)/2) 2)

lemma eval_family_R (z : ℝ) (d m lo q : ℕ) :
    evalR z (family d m lo q) = ∑ i ∈ range (m+1-lo), realTerm z d m lo q i := by
  simp [family, realTerm, evalR_X']

lemma eval_family_C (t : ℂ) (d m lo q : ℕ) :
    evalC t (family d m lo q) = ∑ i ∈ range (m+1-lo), complexTerm t d m lo q i := by
  simp [family, complexTerm, evalC_X]

lemma term_norm_bound (t : ℂ) (z : ℝ) (ht : ‖t‖ = z) (d m lo q i : ℕ)
    (a : ℝ) (ha : 0 ≤ a) (hunit : ‖1+t‖ ≤ a*(1+z)) :
    ‖complexTerm t d m lo q i‖ ≤ a^(2*(lo+i)-q) * realTerm z d m lo q i := by
  have hz : 0 ≤ z := ht ▸ norm_nonneg t
  have hs := norm_eval_paths_le t z ht d (m/2) ((lo+i)/2) 2
  have hs0 := (norm_nonneg _).trans hs
  unfold complexTerm realTerm
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ (a*(1+z))^(2*(lo+i)-q) * (1+z^2)^(m-(lo+i)) *
        evalR z (paths d (m/2) ((lo+i)/2) 2) := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact pow_le_pow_left₀ (norm_nonneg _) hunit _
        · exact pow_le_pow_left₀ (norm_nonneg _) (factor_bound t z ht 2) _
        · positivity
        · positivity
      · exact hs
      · positivity
      · positivity
    _ = _ := by rw [mul_pow]; ring

lemma term_plain (t : ℂ) (z : ℝ) (ht : ‖t‖ = z) (d m lo q i : ℕ) :
    ‖complexTerm t d m lo q i‖ ≤ realTerm z d m lo q i := by
  have h := factor_bound t z ht 1
  simp only [pow_one] at h
  simpa using term_norm_bound t z ht d m lo q i 1 (by norm_num) (by simpa using h)

def rootBase (z : ℝ) (d m q : ℕ) : ℝ :=
  (1+z)^(2*m-q) * baseMass z d (m/2) 2

lemma baseMass_nonneg' (z : ℝ) (hz : 0 ≤ z) (d m w : ℕ) :
    0 ≤ baseMass z d m w := by
  induction d generalizing m w with
  | zero => simp [baseMass]
  | succ d ih =>
    rw [baseMass]
    exact mul_nonneg (by positivity) (ih (m/2) (2*w))

lemma rootBase_nonneg (z : ℝ) (hz : 0 ≤ z) (d m q : ℕ) :
    0 ≤ rootBase z d m q := by
  unfold rootBase
  exact mul_nonneg (by positivity) (baseMass_nonneg' z hz d (m/2) 2)

private lemma root_factor (z : ℝ) (hz : 0 ≤ z) (m j q : ℕ)
    (hj : j ≤ m) (hq : q ≤ 2*j) :
    (1+z)^(2*j-q)*(1+z^2)^(m-j) =
      (1+z)^(2*m-q)*(tiltRatio z 1)^(m-j) := by
  unfold tiltRatio
  simp only [pow_one, Nat.mul_one]
  let A : ℝ := 1+z
  let B : ℝ := 1+z^2
  change A^(2*j-q)*B^(m-j) = A^(2*m-q)*(B/A^2)^(m-j)
  have hA : A ≠ 0 := by dsimp [A]; positivity
  rw [show 2*m-q=(2*j-q)+2*(m-j) by omega, pow_add A,
    div_pow, pow_mul A 2 (m-j)]
  have hD : (A^2)^(m-j) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hA)
  field_simp [hD, hA]

/-- The bad-root cutoff sum has exactly the same positive common scalar
as the total root sum, even after deletion of zero, one, or two bits. -/
theorem real_cut_mass (z : ℝ) (hz : 0 ≤ z) (d m lo q a : ℕ)
    (ha : a ≤ m) (hq : q ≤ 2*lo) :
    (∑ i ∈ range (a+1-lo), realTerm z d m lo q i) =
      rootBase z d m q *
        layerMass (tiltRatio z 1) (fun b => mass (tiltRatio z) d (m/2) b 2) m lo a := by
  unfold layerMass rootBase
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hj : lo+i ≤ m := by have := mem_range.mp hi; omega
  unfold realTerm
  rw [eval_paths z hz d (m/2) ((lo+i)/2) 2 (by omega),
    root_factor z hz m (lo+i) q hj (by omega)]
  ring

theorem root_bad_le (z : ℝ) (hz : 0 ≤ z) (d m lo q h : ℕ)
    (hq : q ≤ 2*lo) (hh : h ≤ m) (hlo : lo ≤ m-h) :
    (∑ i ∈ range (m-h+1-lo), realTerm z d m lo q i) ≤
      (tiltRatio z 1)^h * evalR z (family d m lo q) := by
  rw [eval_family_R, real_cut_mass z hz d m lo q (m-h) (by omega) hq,
    real_cut_mass z hz d m lo q m le_rfl hq]
  have ht := conditional_lag_tail (tiltRatio z) (tiltRatio_nonneg z hz)
    d m lo m h 1 le_rfl hlo hh
  simp only [Nat.mul_one] at ht
  calc
    _ ≤ rootBase z d m q * ((tiltRatio z 1)^h *
          layerMass (tiltRatio z 1) (fun b => mass (tiltRatio z) d (m/2) b 2) m lo m) :=
      mul_le_mul_of_nonneg_left ht (rootBase_nonneg z hz d m q)
    _ = _ := by ring

lemma variance_budget (z : ℝ) (hz : 15/16 ≤ z) (hz1 : z ≤ 1) :
    (6/25 : ℝ)*(1+z)^2 ≤ z := by
  have h := mul_nonneg (show 0 ≤ z by linarith) (sub_nonneg.mpr hz1)
  nlinarith only [h, hz]

lemma ratio_budget (z : ℝ) (hz : 15/16 ≤ z) (hz1 : z ≤ 1) :
    tiltRatio z 1 ≤ 5/8 := by
  have hv := variance_budget z hz hz1
  unfold tiltRatio
  simp only [pow_one, Nat.mul_one]
  apply (div_le_iff₀ (show 0 < (1+z)^2 by positivity)).2
  nlinarith only [hv, sq_nonneg (1+z)]

lemma norm_add_one_sq (t : ℂ) (z : ℝ) (ht : ‖t‖ = z) :
    ‖1+t‖^2 = 1+2*t.re+z^2 := by
  have h := Complex.sq_norm t
  rw [ht, Complex.normSq_apply] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add]
  nlinarith only [h]

/-- Actual complex unit factor suppression for the whole high arc.
The numerical constants here are rational and not certified by
floating-point computation. -/
theorem unit_high_decay (t : ℂ) (z : ℝ) (ht : ‖t‖ = z)
    (hz : 15/16 ≤ z) (hz1 : z ≤ 1) (hre : t.re ≤ (63/65)*z) :
    ‖1+t‖ ≤ Real.exp (-(12:ℝ)/1625)*(1+z) := by
  have hv := variance_budget z hz hz1
  have hx : ‖1+t‖^2 ≤ (1+z)^2 * (1-24/1625) := by
    rw [norm_add_one_sq t z ht]
    nlinarith only [hv, hre]
  have he := Real.add_one_le_exp (-(24:ℝ)/1625)
  have hsq : ‖1+t‖^2 ≤ (Real.exp (-(12:ℝ)/1625)*(1+z))^2 := by
    calc
      _ ≤ (1+z)^2 * (1-24/1625) := hx
      _ ≤ (1+z)^2 * Real.exp (-(24:ℝ)/1625) :=
        mul_le_mul_of_nonneg_left (by linarith only [he]) (by positivity)
      _ = _ := by
        rw [mul_pow, ← Real.exp_nat_mul]
        norm_num
        ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

lemma good_exponent (m j q : ℕ) (hm : 8192 ≤ m)
    (hj : m ≤ 2*j) (hq : q ≤ 2) :
    (Real.exp (-(12:ℝ)/1625))^(2*j-q) ≤ Real.exp (-(m:ℝ)/150) := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hn : m-2 ≤ 2*j-q := by omega
  have hnr : (m:ℝ)-2 ≤ ((2*j-q:ℕ):ℝ) := by
    have he : ((m-2:ℕ):ℝ) = (m:ℝ)-2 := by
      rw [Nat.cast_sub (show 2 ≤ m by omega)]
      norm_num
    rw [← he]
    exact_mod_cast hn
  have hmr : (8192:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  linarith only [hnr, hmr]

lemma bad_exponent (m : ℕ) (hm : 8192 ≤ m) (r : ℝ)
    (hr : 0 ≤ r) (hr1 : r ≤ 5/8) :
    r^(m/2) ≤ Real.exp (-(m:ℝ)/8) := by
  have h : r ≤ Real.exp (-(3:ℝ)/8) := by
    linarith only [hr1, Real.add_one_le_exp (-(3:ℝ)/8)]
  calc
    _ ≤ (Real.exp (-(3:ℝ)/8))^(m/2) := pow_le_pow_left₀ hr h _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hn : m ≤ 3*(m/2) := by omega
      have hnr : (m:ℝ) ≤ 3*((m/2:ℕ):ℝ) := by exact_mod_cast hn
      linarith

/-- Exponential suppression on the high arc for the actual source
and root-deleted polynomials. This is an unconditional inequality in
the literal polynomial evaluations, not a bound conditioned on LC. -/
theorem family_high_arc (d m lo q : ℕ) (hm : 8192 ≤ m)
    (hlo : lo ≤ 1) (hq : q ≤ 2*lo) (t : ℂ) (z : ℝ)
    (ht : ‖t‖ = z) (hz : 15/16 ≤ z) (hz1 : z ≤ 1)
    (hre : t.re ≤ (63/65)*z) :
    ‖evalC t (family d m lo q)‖ ≤
      2*Real.exp (-(m:ℝ)/150)*evalR z (family d m lo q) := by
  have hz0 : 0 ≤ z := by linarith
  let h := m/2
  let n := m+1-lo
  let nb := m-h+1-lo
  let ng := n-nb
  let E := Real.exp (-(m:ℝ)/150)
  let f := realTerm z d m lo q
  let g := fun i => ‖complexTerm t d m lo q i‖
  have hn : n = nb+ng := by dsimp [n, nb, ng, h]; omega
  have hf (i : ℕ) : 0 ≤ f i := (norm_nonneg _).trans (term_plain t z ht d m lo q i)
  have hplain (i : ℕ) : g i ≤ f i := term_plain t z ht d m lo q i
  have hgood (i : ℕ) : g (nb+i) ≤ E*f (nb+i) := by
    have hj : m ≤ 2*(lo+(nb+i)) := by dsimp [nb, h]; omega
    have hq2 : q ≤ 2 := by omega
    exact (term_norm_bound t z ht d m lo q (nb+i) _
      (Real.exp_pos _).le (unit_high_decay t z ht hz hz1 hre)).trans
      (mul_le_mul_of_nonneg_right (good_exponent m (lo+(nb+i)) q hm hj hq2) (hf _))
  have hb : (∑ i ∈ range nb, f i) ≤ E*(∑ i ∈ range n, f i) := by
    have h1 := root_bad_le z hz0 d m lo q h hq (by dsimp [h]; omega)
      (by dsimp [h]; omega)
    rw [eval_family_R] at h1
    have hr := bad_exponent m hm (tiltRatio z 1) (tiltRatio_nonneg z hz0 1)
      (ratio_budget z hz hz1)
    have hrE : (tiltRatio z 1)^h ≤ E := by
      apply hr.trans
      apply Real.exp_le_exp.mpr
      have hm0 : (0:ℝ) ≤ m := by positivity
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hrE
      (sum_nonneg (fun i _ => hf i)))
  have hgSum : (∑ i ∈ range n, g i) ≤
      (∑ i ∈ range nb, f i) + E*(∑ i ∈ range n, f i) := by
    rw [hn, sum_range_add, sum_range_add]
    have hb' : (∑ i ∈ range nb, g i) ≤ ∑ i ∈ range nb, f i :=
      sum_le_sum (fun i _ => hplain i)
    have hg' : (∑ i ∈ range ng, g (nb+i)) ≤ E*(∑ i ∈ range ng, f (nb+i)) := by
      rw [mul_sum]
      exact sum_le_sum (fun i _ => hgood i)
    have hB : 0 ≤ ∑ i ∈ range nb, f i := sum_nonneg (fun i _ => hf i)
    calc
      _ ≤ (∑ i ∈ range nb, f i) + E*(∑ i ∈ range ng, f (nb+i)) :=
        add_le_add hb' hg'
      _ ≤ _ := by
        have hE := mul_nonneg (Real.exp_pos (-(m:ℝ)/150)).le hB
        change 0 ≤ E*(∑ i ∈ range nb, f i) at hE
        linarith only [hE]
  rw [eval_family_C, eval_family_R]
  calc
    _ ≤ ∑ i ∈ range n, g i := norm_sum_le _ _
    _ ≤ (∑ i ∈ range nb, f i)+E*(∑ i ∈ range n, f i) := hgSum
    _ ≤ E*(∑ i ∈ range n, f i)+E*(∑ i ∈ range n, f i) :=
      add_le_add_left hb _
    _ = _ := by dsimp [E]; ring

theorem source_high_arc (d m : ℕ) (hm : 8192 ≤ m) (hd : m < 2^(d+1))
    (t : ℂ) (z : ℝ) (ht : ‖t‖ = z) (hz : 15/16 ≤ z) (hz1 : z ≤ 1)
    (hre : t.re ≤ (63/65)*z) :
    ‖evalC t (numB (2*m))‖ ≤
      2*Real.exp (-(m:ℝ)/150)*evalR z (numB (2*m)) := by
  have h := family_high_arc d m 0 0 hm (by decide) (by decide) t z ht hz hz1 hre
  rwa [family_source, paths_eq_numB (d+1) m hd] at h

theorem core_high_arc (d m : ℕ) (hm : 8192 ≤ m)
    (t : ℂ) (z : ℝ) (ht : ‖t‖ = z) (hz : 15/16 ≤ z) (hz1 : z ≤ 1)
    (hre : t.re ≤ (63/65)*z) :
    ‖evalC t (rootCore d m)‖ ≤
      2*Real.exp (-(m:ℝ)/150)*evalR z (rootCore d m) := by
  have h := family_high_arc d m 1 2 hm (by decide) (by decide) t z ht hz hz1 hre
  rwa [family_core] at h

theorem once_core_high_arc (d m : ℕ) (hm : 8192 ≤ m)
    (t : ℂ) (z : ℝ) (ht : ‖t‖ = z) (hz : 15/16 ≤ z) (hz1 : z ≤ 1)
    (hre : t.re ≤ (63/65)*z) :
    ‖evalC t ((1+X)*rootCore d m)‖ ≤
      2*Real.exp (-(m:ℝ)/150)*evalR z ((1+X)*rootCore d m) := by
  have h := family_high_arc d m 1 1 hm (by decide) (by decide) t z ht hz hz1 hre
  rwa [family_once_core] at h

/-- 1-cos(theta)>=2/65 on the entire high arc. -/
theorem high_arc_cos (theta : ℝ) (hlo : 1/4 ≤ theta) (hhi : theta ≤ Real.pi) :
    Real.cos theta ≤ 63/65 := by
  have hs := Real.sin_ge_sub_cube (show 0 ≤ (1:ℝ)/8 by norm_num)
  have hs' : (383:ℝ)/3072 ≤ Real.sin (1/8) := by
    norm_num at hs ⊢
    linarith
  have hc := Real.cos_two_mul_eq_one_sub (1/8:ℝ)
  have hsq : (383/3072:ℝ)^2 ≤ Real.sin (1/8)^2 :=
    pow_le_pow_left₀ (by norm_num) hs' 2
  have h0 : Real.cos (1/4:ℝ) ≤ 63/65 := by
    norm_num at hc
    nlinarith only [hc, hsq]
  exact (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hhi hlo).trans h0

/-- The row-uniform high-tail volume bound, with a monotonicity proof
using only 1+x<=exp(x). -/
theorem high_volume (m : ℝ) (hm : 8192 ≤ m) :
    m^3 * Real.exp (-m/150) ≤ (8192:ℝ)^3 * Real.exp (-8192/150) := by
  have hm0 : 0 ≤ m := by linarith
  have h : m/8192 ≤ Real.exp ((m-8192)/450) := by
    linarith only [hm, Real.add_one_le_exp ((m-8192)/450)]
  have h3 := pow_le_pow_left₀ (show 0 ≤ m/8192 by positivity) h 3
  rw [← Real.exp_nat_mul] at h3
  have h3' : m^3 ≤ (8192:ℝ)^3 * Real.exp ((m-8192)/150) := by
    rw [div_pow] at h3
    have hh := (div_le_iff₀ (by norm_num : 0 < (8192:ℝ)^3)).mp h3
    have hexp : ((3:ℕ):ℝ)*((m-8192)/450) = (m-8192)/150 := by ring
    rw [hexp] at hh
    simpa [mul_comm] using hh
  calc
    _ ≤ ((8192:ℝ)^3 * Real.exp ((m-8192)/150))*Real.exp (-m/150) :=
      mul_le_mul_of_nonneg_right h3' (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      ring_nf

lemma exp_point_seven_gt_two : (2:ℝ) < Real.exp (7/10) := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ (7:ℝ)/10 by norm_num) 4
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith

theorem high_tail_scalar (m : ℝ) (hm : 8192 ≤ m) :
    (16/3:ℝ)*m^3*Real.exp (-m/150) < 1/10^11 := by
  have hp13 : (2:ℝ)^13 ≤ (Real.exp (7/10))^13 :=
    pow_le_pow_left₀ (by norm_num) exp_point_seven_gt_two.le 13
  rw [← Real.exp_nat_mul] at hp13
  have h8192 : (8192:ℝ) ≤ Real.exp (91/10) := by
    have h1 : (8192:ℝ) = (2:ℝ)^13 := by norm_num
    have h2 : ((13:ℕ):ℝ)*(7/10:ℝ) = 91/10 := by norm_num
    rw [h1, ← h2]
    exact hp13
  have hp6 : (8192:ℝ)^6 ≤ (Real.exp (91/10))^6 :=
    pow_le_pow_left₀ (by norm_num) h8192 6
  rw [← Real.exp_nat_mul] at hp6
  have hE : Real.exp (-(8192:ℝ)/150) < 1/(8192:ℝ)^6 := by
    have he : Real.exp (((6:ℕ):ℝ)*(91/10)) < Real.exp (8192/150) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hb : (8192:ℝ)^6 < Real.exp (8192/150) := lt_of_le_of_lt hp6 he
    rw [show -(8192:ℝ)/150 = -(8192/150) by ring, Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) hb
  have h := high_volume m hm
  have hmul1 : (8192:ℝ)^3 * Real.exp (-(8192:ℝ)/150) < (8192:ℝ)^3 * (1/(8192:ℝ)^6) :=
    mul_lt_mul_of_pos_left hE (by norm_num)
  have hmul2 : (16/3:ℝ)*((8192:ℝ)^3*Real.exp (-(8192:ℝ)/150)) <
      (16/3:ℝ)*((8192:ℝ)^3*(1/(8192:ℝ)^6)) :=
    mul_lt_mul_of_pos_left hmul1 (by norm_num)
  have hnum : (16/3:ℝ)*((8192:ℝ)^3*(1/(8192:ℝ)^6)) < 1/10^11 := by norm_num
  calc
    _ = (16/3:ℝ)*(m^3*Real.exp (-m/150)) := by ring
    _ ≤ (16/3:ℝ)*((8192:ℝ)^3*Real.exp (-(8192:ℝ)/150)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ < (16/3:ℝ)*((8192:ℝ)^3*(1/(8192:ℝ)^6)) := hmul2
    _ < _ := hnum

/-- The exponential complex circle is exactly the tilt and angle
required in the source Fourier inversion, not a free complex parameter. -/
theorem family_high_frequency (d m lo q : ℕ) (hm : 8192 ≤ m)
    (hlo : lo ≤ 1) (hq : q ≤ 2*lo) (lam theta : ℝ)
    (hlam : 0 ≤ lam) (hlam' : lam ≤ 1/16)
    (htheta : 1/4 ≤ theta) (htheta' : theta ≤ Real.pi) :
    ‖evalC (Complex.exp ⟨-lam, theta⟩) (family d m lo q)‖ ≤
      2*Real.exp (-(m:ℝ)/150)*
        evalR (Real.exp (-lam)) (family d m lo q) := by
  let t : ℂ := Complex.exp ⟨-lam, theta⟩
  let z : ℝ := Real.exp (-lam)
  have ht : ‖t‖ = z := by
    dsimp [t, z]
    exact Complex.norm_exp _
  have hz : 15/16 ≤ z := by
    dsimp [z]
    linarith only [hlam', Real.add_one_le_exp (-lam)]
  have hz1 : z ≤ 1 := by
    dsimp [z]
    simpa using Real.exp_le_exp.mpr (show -lam ≤ 0 by linarith)
  have hre : t.re ≤ (63/65)*z := by
    change (Complex.exp ⟨-lam,theta⟩).re ≤ _
    rw [Complex.exp_re]
    change z * Real.cos theta ≤ _
    simpa only [mul_comm] using
      (mul_le_mul_of_nonneg_left (high_arc_cos theta htheta htheta')
        (Real.exp_pos (-lam)).le)
  exact family_high_arc d m lo q hm hlo hq t z ht hz hz1 hre

/-- A two-scale envelope can be transported through every deeper
source suffix. Unlike independent-path approximations, the sum
is bounded term by term for the actual constrained continuation. -/
lemma local_group_le (t : ℂ) (z G : ℝ) (ht : ‖t‖ = z)
    (hG : 0 ≤ G) (m j w : ℕ) (hj : j ≤ m)
    (h1 : ‖1+t^w‖^2 ≤ G*(1+z^w)^2)
    (h2 : ‖1+t^(2*w)‖ ≤ G*(1+z^(2*w))) :
    ‖1+t^w‖^(2*j)*‖1+t^(2*w)‖^(m-j) ≤
      G^m*((1+z^w)^(2*j)*(1+z^(2*w))^(m-j)) := by
  have hz : 0 ≤ z := ht ▸ norm_nonneg t
  rw [pow_mul]
  calc
    _ ≤ (G*(1+z^w)^2)^j*(G*(1+z^(2*w)))^(m-j) := by
      apply mul_le_mul
      · exact pow_le_pow_left₀ (by positivity) h1 _
      · exact pow_le_pow_left₀ (norm_nonneg _) h2 _
      · positivity
      · positivity
    _ = _ := by
      have hGm : G^j*G^(m-j) = G^m := by
        rw [← pow_add, Nat.add_sub_cancel' hj]
      have hA : (G*(1+z^w)^2)^j = G^j*(1+z^w)^(2*j) := by
        rw [mul_pow, ← pow_mul]
      have hB : (G*(1+z^(2*w)))^(m-j) = G^(m-j)*(1+z^(2*w))^(m-j) := by
        rw [mul_pow]
      calc
        (G*(1+z^w)^2)^j*(G*(1+z^(2*w)))^(m-j)
            = (G^j*(1+z^w)^(2*j))*(G^(m-j)*(1+z^(2*w))^(m-j)) := by rw [hA, hB]
        _ = (G^j*G^(m-j))*((1+z^w)^(2*j)*(1+z^(2*w))^(m-j)) := by ring
        _ = G^m*((1+z^w)^(2*j)*(1+z^(2*w))^(m-j)) := by rw [hGm]


/-- Exact one-layer damping bound retaining the actual downstream
conditional continuation; no hypothesis on its coefficients. -/
theorem one_layer_envelope (t : ℂ) (z G : ℝ)
    (ht : ‖t‖ = z) (hG : 0 ≤ G)
    (d m a w : ℕ) (ha : a ≤ m)
    (g1 : ‖1+t^w‖^2 ≤ G*(1+z^w)^2)
    (g2 : ‖1+t^(2*w)‖ ≤ G*(1+z^(2*w))) :
    ‖evalC t (paths (d+1) m a w)‖ ≤
      G^m*evalR z (paths (d+1) m a w) := by
  have hz : 0 ≤ z := ht ▸ norm_nonneg t
  simp only [paths, map_sum, map_mul, map_pow, map_add, map_one,
    evalC_X, evalR_X']
  calc
    _ ≤ ∑ j ∈ range (a+1),
        ‖(1+t^w)^(2*j)*(1+t^(2*w))^(m-j)*
          evalC t (paths d (m/2) (j/2) (2*w))‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hj' : j ≤ m := by have := mem_range.mp hj; omega
      have hs := norm_eval_paths_le t z ht d (m/2) (j/2) (2*w)
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      calc
        _ ≤ (G^m*((1+z^w)^(2*j)*(1+z^(2*w))^(m-j))) *
              evalR z (paths d (m/2) (j/2) (2*w)) :=
          mul_le_mul (local_group_le t z G ht hG m j w hj' g1 g2)
            hs (norm_nonneg _) (by positivity)
        _ = _ := by ring

/-- If a common downstream envelope holds at a selected depth, it
propagates through the preceding actual layer with its positive
weights. It also permits multiplying two consecutive envelopes. -/
theorem envelope_lift (t : ℂ) (z G H : ℝ)
    (ht : ‖t‖ = z) (hG : 0 ≤ G) (_hH : 0 ≤ H)
    (d m a w : ℕ) (ha : a ≤ m)
    (g1 : ‖1+t^w‖^2 ≤ G*(1+z^w)^2)
    (g2 : ‖1+t^(2*w)‖ ≤ G*(1+z^(2*w)))
    (hs : ∀ j ≤ a, ‖evalC t (paths d (m/2) (j/2) (2*w))‖ ≤
      H*evalR z (paths d (m/2) (j/2) (2*w))) :
    ‖evalC t (paths (d+1) m a w)‖ ≤
      (G^m*H)*evalR z (paths (d+1) m a w) := by
  have hz : 0 ≤ z := ht ▸ norm_nonneg t
  simp only [paths, map_sum, map_mul, map_pow, map_add, map_one,
    evalC_X, evalR_X']
  calc
    _ ≤ ∑ j ∈ range (a+1),
        ‖(1+t^w)^(2*j)*(1+t^(2*w))^(m-j)*
          evalC t (paths d (m/2) (j/2) (2*w))‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hja : j ≤ a := by have := mem_range.mp hj; omega
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have hS := norm_eval_paths_le t z ht d (m/2) (j/2) (2*w)
      have hS0 := (norm_nonneg _).trans hS
      calc
        _ ≤ (G^m*((1+z^w)^(2*j)*(1+z^(2*w))^(m-j))) *
              (H*evalR z (paths d (m/2) (j/2) (2*w))) :=
          mul_le_mul (local_group_le t z G ht hG m j w (hja.trans ha) g1 g2)
            (hs j hja) (norm_nonneg _) (by positivity)
        _ = _ := by ring

theorem two_layer_envelope (t : ℂ) (z G H : ℝ)
    (ht : ‖t‖ = z) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (d m a w : ℕ) (ha : a ≤ m)
    (g1 : ‖1+t^w‖^2 ≤ G*(1+z^w)^2)
    (g2 : ‖1+t^(2*w)‖ ≤ G*(1+z^(2*w)))
    (h1 : ‖1+t^(2*w)‖^2 ≤ H*(1+z^(2*w))^2)
    (h2 : ‖1+t^(2*(2*w))‖ ≤ H*(1+z^(2*(2*w)))) :
    ‖evalC t (paths (d+2) m a w)‖ ≤
      (G^m*H^(m/2))*evalR z (paths (d+2) m a w) := by
  exact envelope_lift t z G (H^(m/2)) ht hG (by positivity)
    (d+1) m a w ha g1 g2
    (fun j hj => one_layer_envelope t z H ht hH d (m/2) (j/2) (2*w)
      (by omega) h1 h2)


end

#print axioms family_high_frequency
#print axioms one_layer_envelope
#print axioms envelope_lift
#print axioms two_layer_envelope
#print axioms norm_eval_paths_le
#print axioms root_bad_le
#print axioms source_high_arc
#print axioms core_high_arc
#print axioms once_core_high_arc
#print axioms high_arc_cos
#print axioms high_tail_scalar

end Swarm.BBFM7.SourceFourierTail
