import BBFM.Binary.Results
import Mathlib.Tactic

/-!
# Normalized tilted-uniform curvature loss

The bad-path bound in the three-uniform central transport (#162, section 4).
All convolutions below are finite sums on the zero-extended integer lattice.
No source-row concavity, analytic limit or external arithmetic is assumed.
-/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.TiltedUniformLoss

noncomputable section

def window (n : ℕ) (f : ℤ → ℝ) (k : ℤ) : ℝ :=
  ∑ i ∈ Finset.range n, f (k - (i : ℤ))

def weighted (n : ℕ) (w : ℕ → ℝ) (f : ℤ → ℝ) (k : ℤ) : ℝ :=
  ∑ i ∈ Finset.range n, w i * f (k - (i : ℤ))

def forward (f : ℤ → ℝ) (k : ℤ) : ℝ := f (k + 1) - f k

def second (f : ℤ → ℝ) (k : ℤ) : ℝ := 2 * f k - f (k - 1) - f (k + 1)

lemma window_succ (n : ℕ) (f : ℤ → ℝ) (k : ℤ) :
    window (n + 1) f k = window n f k + f (k - (n : ℤ)) := by
  simp only [window, Finset.sum_range_succ]

lemma weighted_succ (n : ℕ) (w : ℕ → ℝ) (f : ℤ → ℝ) (k : ℤ) :
    weighted (n + 1) w f k = weighted n w f k + w n * f (k - (n : ℤ)) := by
  simp only [weighted, Finset.sum_range_succ]

/-- Exactly one entering and one leaving coefficient; includes n=0. -/
theorem window_step (n : ℕ) (f : ℤ → ℝ) (k : ℤ) :
    window n f (k + 1) - window n f k =
      f (k + 1) - f (k + 1 - (n : ℤ)) := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
      have hidx : k + 1 - ((n + 1 : ℕ) : ℤ) = k - (n : ℤ) := by omega
      change window (n + 1) f (k + 1) - window (n + 1) f k = _
      calc
        _ = (window n f (k + 1) - window n f k) +
            (f (k + 1 - (n : ℤ)) - f (k - (n : ℤ))) := by
              rw [window_succ, window_succ]
              ring
        _ = _ := by rw [ih, hidx]; ring

/-- Exact summation by parts. For a decreasing zero-terminated weight,
all coefficients of the window decomposition are nonnegative. -/
theorem weighted_as_windows (n : ℕ) (w : ℕ → ℝ) (f : ℤ → ℝ) (k : ℤ) :
    weighted n w f k =
      (∑ i ∈ Finset.range n, (w i - w (i + 1)) * window (i + 1) f k) +
      w n * window n f k := by
  induction n with
  | zero => simp [weighted, window]
  | succ n ih =>
      change weighted (n + 1) w f k = _
      rw [weighted_succ, ih, Finset.sum_range_succ]
      rw [window_succ n f k]
      ring

lemma sum_weight_differences (n : ℕ) (w : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, (w i - w (i + 1))) = w 0 - w n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

theorem forward_weighted (n : ℕ) (w : ℕ → ℝ) (f : ℤ → ℝ) (k : ℤ) :
    forward (weighted n w f) k = weighted n w (forward f) k := by
  simp only [forward, weighted]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show k + 1 - (i : ℤ) = k - (i : ℤ) + 1 by ring]
  ring

/-- The full signed first-difference norm is at most twice the peak.
This proof pays both support boundaries, without dropping zero-extension. -/
theorem forward_weighted_bound (n : ℕ) (w : ℕ → ℝ) (f : ℤ → ℝ) (H : ℝ)
    (hwzero : w n = 0) (hwmono : ∀ i < n, w (i + 1) ≤ w i)
    (hf : ∀ k, |f k| ≤ H) (k : ℤ) :
    |forward (weighted n w f) k| ≤ 2 * w 0 * H := by
  have heq : forward (weighted n w f) k =
      ∑ i ∈ Finset.range n, (w i - w (i + 1)) *
        (f (k + 1) - f (k + 1 - ((i + 1 : ℕ) : ℤ))) := by
    calc
      _ = (∑ i ∈ Finset.range n, (w i - w (i + 1)) * window (i + 1) f (k + 1)) -
          (∑ i ∈ Finset.range n, (w i - w (i + 1)) * window (i + 1) f k) := by
            simp only [forward, weighted_as_windows, hwzero, zero_mul, add_zero]
      _ = ∑ i ∈ Finset.range n, (w i - w (i + 1)) *
            (window (i + 1) f (k + 1) - window (i + 1) f k) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro i _
              ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [window_step]
  have hs : (∑ i ∈ Finset.range n, (w i - w (i + 1))) = w 0 := by
    rw [sum_weight_differences, hwzero, sub_zero]
  have hl : ∀ i ∈ Finset.range n, (w i - w (i + 1)) * (-(2 * H)) ≤
      (w i - w (i + 1)) * (f (k + 1) - f (k + 1 - ((i + 1 : ℕ) : ℤ))) := by
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hwmono i (Finset.mem_range.mp hi)))
    have h1 := abs_le.mp (hf (k + 1))
    have h2 := abs_le.mp (hf (k + 1 - ((i + 1 : ℕ) : ℤ)))
    linarith only [h1.1, h2.2]
  have hu : ∀ i ∈ Finset.range n,
      (w i - w (i + 1)) * (f (k + 1) - f (k + 1 - ((i + 1 : ℕ) : ℤ))) ≤
        (w i - w (i + 1)) * (2 * H) := by
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hwmono i (Finset.mem_range.mp hi)))
    have h1 := abs_le.mp (hf (k + 1))
    have h2 := abs_le.mp (hf (k + 1 - ((i + 1 : ℕ) : ℤ)))
    linarith only [h1.2, h2.1]
  have hL := Finset.sum_le_sum hl
  have hU := Finset.sum_le_sum hu
  rw [← Finset.sum_mul, hs] at hL hU
  rw [heq]
  exact abs_le.mpr ⟨by linarith only [hL], by linarith only [hU]⟩

theorem second_weighted_bound (n : ℕ) (w : ℕ → ℝ) (f : ℤ → ℝ) (H : ℝ)
    (hwzero : w n = 0) (hwmono : ∀ i < n, w (i + 1) ≤ w i)
    (hf : ∀ k, |f k| ≤ H) (k : ℤ) :
    |second (weighted n w (weighted n w f)) k| ≤ 4 * (w 0)^2 * H := by
  have h1 : ∀ t, |forward (weighted n w f) t| ≤ 2 * w 0 * H :=
    fun t => forward_weighted_bound n w f H hwzero hwmono hf t
  have h2 := forward_weighted_bound n w (forward (weighted n w f))
    (2 * w 0 * H) hwzero hwmono h1 (k - 1)
  have hc : forward (weighted n w (weighted n w f)) =
      weighted n w (forward (weighted n w f)) :=
    funext (forward_weighted n w (weighted n w f))
  rw [← hc] at h2
  have he : forward (forward (weighted n w (weighted n w f))) (k - 1) =
      -second (weighted n w (weighted n w f)) k := by
    simp only [forward, second, show k - 1 + 1 = k by ring]
    ring
  rw [he, abs_neg] at h2
  calc
    _ ≤ 2 * w 0 * (2 * w 0 * H) := h2
    _ = _ := by ring

def tiltMass (n : ℕ) (z : ℝ) : ℝ := ∑ i ∈ Finset.range n, z ^ i

def tiltWeight (n : ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  if i < n then z ^ i / tiltMass n z else 0

def tiltMask (n : ℕ) (z : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then tiltWeight n z k.toNat else 0

def tripleTilt (n : ℕ) (z : ℝ) : ℤ → ℝ :=
  weighted n (tiltWeight n z) (weighted n (tiltWeight n z) (tiltMask n z))

lemma power_antitone (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {i j : ℕ} (hij : i ≤ j) : z ^ j ≤ z ^ i := by
  have hp : ∀ d : ℕ, z ^ d ≤ 1 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [pow_succ]
        exact (mul_le_mul_of_nonneg_right ih hz).trans (by simpa using hz1)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add]
  calc
    z ^ i * z ^ d ≤ z ^ i * 1 := mul_le_mul_of_nonneg_left (hp d) (pow_nonneg hz _)
    _ = z ^ i := mul_one _

lemma tiltMass_bounds (n : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    (n : ℝ) * z ^ n ≤ tiltMass n z ∧ tiltMass n z ≤ n := by
  constructor
  · calc
      _ = ∑ _i ∈ Finset.range n, z ^ n := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i hi =>
        power_antitone z hz.le hz1 (Nat.le_of_lt (Finset.mem_range.mp hi)))
  · calc
      tiltMass n z ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => by
          simpa using (power_antitone z hz.le hz1 (Nat.zero_le i)))
      _ = n := by simp

lemma tiltMass_pos (n : ℕ) (z : ℝ) (hn : 0 < n) (hz : 0 < z) (hz1 : z ≤ 1) :
    0 < tiltMass n z :=
  (mul_pos (by exact_mod_cast hn) (pow_pos hz _)).trans_le (tiltMass_bounds n z hz hz1).1

lemma tiltWeight_nonneg (n : ℕ) (z : ℝ) (hn : 0 < n) (hz : 0 < z) (hz1 : z ≤ 1)
    (i : ℕ) : 0 ≤ tiltWeight n z i := by
  unfold tiltWeight
  split
  · exact div_nonneg (pow_nonneg hz.le _) (tiltMass_pos n z hn hz hz1).le
  · exact le_rfl

lemma tiltWeight_mono (n : ℕ) (z : ℝ) (hn : 0 < n) (hz : 0 < z) (hz1 : z ≤ 1)
    {i j : ℕ} (hij : i ≤ j) : tiltWeight n z j ≤ tiltWeight n z i := by
  by_cases hj : j < n
  · have hi : i < n := lt_of_le_of_lt hij hj
    simp only [tiltWeight, if_pos hi, if_pos hj]
    exact div_le_div_of_nonneg_right (power_antitone z hz.le hz1 hij)
      (tiltMass_pos n z hn hz hz1).le
  · rw [tiltWeight, if_neg hj]
    exact tiltWeight_nonneg n z hn hz hz1 i

lemma tiltWeight_peak (n : ℕ) (z : ℝ) (hn : 0 < n) (hz : 0 < z) (hz1 : z ≤ 1) :
    tiltWeight n z 0 ≤ 1 / ((n : ℝ) * z ^ n) := by
  have hpos : 0 < (n : ℝ) * z ^ n := mul_pos (by exact_mod_cast hn) (pow_pos hz _)
  simp only [tiltWeight, if_pos hn, pow_zero]
  exact one_div_le_one_div_of_le hpos (tiltMass_bounds n z hz hz1).1

theorem tiltWeight_sum (n : ℕ) (z : ℝ) (hn : 0 < n) (hz : 0 < z) (hz1 : z ≤ 1) :
    (∑ i ∈ Finset.range n, tiltWeight n z i) = 1 := by
  calc
    _ = ∑ i ∈ Finset.range n, z ^ i / tiltMass n z := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [tiltWeight, Finset.mem_range.mp hi]
    _ = 1 := by
      rw [← Finset.sum_div]
      change tiltMass n z / tiltMass n z = 1
      exact div_self (ne_of_gt (tiltMass_pos n z hn hz hz1))

/-- The positive residual of the exact mixture y U + (1-y) R.
Here y=z^n. No approximation of the uniform component is used. -/
theorem pure_residual_nonneg (n : ℕ) (z : ℝ) (hn : 0 < n) (hz : 0 < z) (hz1 : z ≤ 1)
    (i : ℕ) (hi : i < n) :
    0 ≤ tiltWeight n z i - z ^ n / (n : ℝ) := by
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  apply sub_nonneg.mpr
  rw [tiltWeight, if_pos hi]
  calc
    _ ≤ z ^ i / (n : ℝ) := div_le_div_of_nonneg_right
      (power_antitone z hz.le hz1 (Nat.le_of_lt hi)) hnp.le
    _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg hz.le _)
      (tiltMass_pos n z hn hz hz1) (tiltMass_bounds n z hz hz1).2

theorem pure_residual_mass (n : ℕ) (z : ℝ) (hn : 0 < n) (hz : 0 < z) (hz1 : z ≤ 1) :
    (∑ i ∈ Finset.range n, (tiltWeight n z i - z ^ n / (n : ℝ))) = 1 - z ^ n := by
  have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [Finset.sum_sub_distrib, tiltWeight_sum n z hn hz hz1]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp <;> ring

/-- The actual normalized triple tilted-uniform law, on all integer indices.
In particular the width-one case is included. -/
theorem tripleTilt_curvature (n : ℕ) (z : ℝ) (hn : 0 < n) (hz : 0 < z) (hz1 : z ≤ 1)
    (k : ℤ) :
    |second (tripleTilt n z) k| ≤ 4 / (((n : ℝ) * z ^ n)^3) := by
  let w := tiltWeight n z
  have h0 : 0 ≤ w 0 := tiltWeight_nonneg n z hn hz hz1 0
  have hf : ∀ t, |tiltMask n z t| ≤ w 0 := by
    intro t
    unfold tiltMask
    split
    · rw [abs_of_nonneg (tiltWeight_nonneg n z hn hz hz1 _)]
      exact tiltWeight_mono n z hn hz hz1 (Nat.zero_le _)
    · simpa using h0
  have hwzero : w n = 0 := by simp [w, tiltWeight]
  have hwmono : ∀ i < n, w (i + 1) ≤ w i :=
    fun i _ => tiltWeight_mono n z hn hz hz1 (Nat.le_succ i)
  have h := second_weighted_bound n w (tiltMask n z) (w 0) hwzero hwmono hf k
  have hpeak := tiltWeight_peak n z hn hz hz1
  change w 0 ≤ _ at hpeak
  have hpow : (w 0)^3 ≤ (1 / ((n : ℝ) * z ^ n))^3 := by
    exact pow_le_pow_left₀ h0 hpeak 3
  calc
    _ ≤ 4 * (w 0)^2 * w 0 := h
    _ = 4 * (w 0)^3 := by ring
    _ ≤ 4 * (1 / ((n : ℝ) * z ^ n))^3 := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = _ := by rw [div_pow, one_pow, mul_one_div]

/-- Positive finite mixtures preserve the absolute second-difference
bound, including subprobability mixtures of exceptional paths. -/
theorem mixture_curvature {ι : Type*} (s : Finset ι) (w C : ι → ℝ)
    (f : ι → ℤ → ℝ) (k : ℤ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, |second (f i) k| ≤ C i) :
    |second (fun t => ∑ i ∈ s, w i * f i t) k| ≤ ∑ i ∈ s, w i * C i := by
  have he : second (fun t => ∑ i ∈ s, w i * f i t) k =
      ∑ i ∈ s, w i * second (f i) k := by
    unfold second
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hl := Finset.sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (abs_le.mp (hf i hi)).1 (hw i hi))
  have hu := Finset.sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (abs_le.mp (hf i hi)).2 (hw i hi))
  rw [he]
  apply abs_le.mpr
  constructor
  · simpa only [mul_neg, Finset.sum_neg_distrib] using hl
  · exact hu

/-- Convolution with an arbitrary finite probability residual cannot worsen
the three-mask bound. The residual indices are signed and may repeat. -/
theorem tripleTilt_residual {ι : Type*} (s : Finset ι) (v : ι → ℝ) (r : ι → ℤ)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hmass : (∑ i ∈ s, v i) = 1)
    (n : ℕ) (z : ℝ) (hn : 0 < n) (hz : 0 < z) (hz1 : z ≤ 1) (k : ℤ) :
    |second (fun t => ∑ i ∈ s, v i * tripleTilt n z (t - r i)) k| ≤
      4 / (((n : ℝ) * z ^ n)^3) := by
  have h := mixture_curvature s v (fun _ => 4 / (((n : ℝ) * z ^ n)^3))
    (fun i t => tripleTilt n z (t - r i)) k hv (by
      intro i _
      have he : second (fun t => tripleTilt n z (t - r i)) k =
          second (tripleTilt n z) (k - r i) := by
        simp only [second,
          show k - 1 - r i = k - r i - 1 by ring,
          show k + 1 - r i = k - r i + 1 by ring]
      rw [he]
      exact tripleTilt_curvature n z hn hz hz1 (k - r i))
  rwa [← Finset.sum_mul, hmass, one_mul] at h

/-- A bad path whose first deficient scale has width n=W/L is charged
at that scale, not at the full row width. This is the actual dimensionless
payment needed in the geometric tail sum of #162. -/
theorem first_deficiency_payment (W L y z : ℝ) (n : ℕ)
    (hn : 0 < n) (hz : 0 < z) (hy : 0 < y) (hyz : y ≤ z ^ n)
    (hL : 0 ≤ L) (hW : W = L * (n : ℝ))
    (f : ℤ → ℝ) (k : ℤ)
    (hf : |second f k| ≤ 4 / (((n : ℝ) * z ^ n)^3)) :
    W^3 * |second f k| ≤ 4 * L^3 / y^3 := by
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hzp : 0 < z ^ n := pow_pos hz _
  have hWp : 0 ≤ W := by rw [hW]; exact mul_nonneg hL hnp.le
  calc
    _ ≤ W^3 * (4 / (((n : ℝ) * z ^ n)^3)) :=
      mul_le_mul_of_nonneg_left hf (pow_nonneg hWp _)
    _ = 4 * L^3 / (z ^ n)^3 := by
      rw [hW]
      field_simp [ne_of_gt hnp, ne_of_gt hzp] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hy _)
      (pow_le_pow_left₀ hy.le hyz 3)

/-- Sum the first-deficiency payments over the actual finite bad-path law.
The scale ratio L_i=2^u can depend on the path. No independence is used. -/
theorem bad_path_payment {ι : Type*} (s : Finset ι) (w L : ι → ℝ)
    (f : ι → ℤ → ℝ) (W y : ℝ) (k : ℤ)
    (hW : 0 ≤ W) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, W^3 * |second (f i) k| ≤ 4 * (L i)^3 / y^3) :
    W^3 * |second (fun t => ∑ i ∈ s, w i * f i t) k| ≤
      ∑ i ∈ s, w i * (4 * (L i)^3 / y^3) := by
  have h := mixture_curvature s w (fun i => |second (f i) k|) f k hw
    (fun _ _ => le_rfl)
  calc
    _ ≤ W^3 * (∑ i ∈ s, w i * |second (f i) k|) :=
      mul_le_mul_of_nonneg_left h (pow_nonneg hW _)
    _ = ∑ i ∈ s, w i * (W^3 * |second (f i) k|) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (hw i hi))

#print axioms first_deficiency_payment
#print axioms bad_path_payment
#print axioms tripleTilt_curvature
#print axioms pure_residual_nonneg
#print axioms pure_residual_mass
#print axioms tripleTilt_residual

end

end Swarm.BBFM7.TiltedUniformLoss
