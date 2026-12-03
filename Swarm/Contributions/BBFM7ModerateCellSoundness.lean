import Swarm.Contributions.BBFM7ModerateRationalBounds
import Swarm.Contributions.BBFM7SingleGeometricSource
import Swarm.Contributions.BBFM7ModerateSignedBridge

/-! Real-to-rational soundness for cell row enclosures, reference variance,
amplitude/phase costs, deterministic reserve, and the finite-cap single-geometric
moment budget on the literal dependent source distribution. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.ModerateCellSoundness
open SingleGeometricLedger ModerateRationalBounds
open SingleGeometricMoments SingleGeometricBudget SingleGeometricSource
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open ModeratePolar

noncomputable section
set_option maxHeartbeats 2000000

lemma variance_probability (x : ℝ) (hx : 0 ≤ x) :
    variance (probability x) = DeterministicModerateSource.unitV x := by
  unfold variance probability DeterministicModerateSource.unitV
  have h1 : 0 < 1 + x := by positivity
  field_simp [h1.ne']
  ring

lemma rowGood_unpack {r : Row} (h : rowGood r = true) :
    0 ≤ r.p ∧ r.p ≤ r.P ∧ r.P ≤ 1 / 2 ∧
    0 ≤ r.q ∧ r.q ≤ r.R ∧ r.R ≤ 1 / 2 ∧
    0 ≤ r.B ∧ 0 ≤ r.v ∧ 0 ≤ r.u ∧ 0 ≤ r.V ∧ 0 ≤ r.U ∧ 0 ≤ r.rho ∧ r.rho ≤ 1 := by
  simpa [rowGood] using h

/-! ### 1. Uniform high-stride tail bounds for `z ≤ 8/9` and `i ≥ 9` -/

lemma eight_ninths_pow_512 : ((8 / 9 : ℝ)) ^ 512 ≤ (1 : ℝ) / 10 ^ 26 := by
  have h1 : ((8 / 9 : ℝ)) ^ 16 ≤ (16 / 105 : ℝ) := by norm_num
  have h2 : ((16 / 105 : ℝ)) ^ 4 ≤ (1 / 1800 : ℝ) := by norm_num
  have h3 : ((1 / 1800 : ℝ)) ^ 8 ≤ (1 : ℝ) / 10 ^ 26 := by norm_num
  calc
    ((8 / 9 : ℝ)) ^ 512 = (((8 / 9 : ℝ)) ^ 16) ^ 32 := by rw [← pow_mul]
    _ ≤ ((16 / 105 : ℝ)) ^ 32 := pow_le_pow_left₀ (by positivity) h1 32
    _ = (((16 / 105 : ℝ)) ^ 4) ^ 8 := by rw [← pow_mul]
    _ ≤ ((1 / 1800 : ℝ)) ^ 8 := pow_le_pow_left₀ (by positivity) h2 8
    _ ≤ (1 : ℝ) / 10 ^ 26 := h3

lemma high_stride_ratio_step (i : ℕ) (hi : 9 ≤ i) :
    (2 : ℝ) ^ (3 * (i + 1)) * ((8 / 9 : ℝ)) ^ (2 ^ (i + 1)) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (3 * i) * ((8 / 9 : ℝ)) ^ (2 ^ i)) := by
  have hpow : (2 : ℕ) ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ]; ring
  have hge : 512 ≤ (2 : ℕ) ^ i := by
    calc 512 = 2 ^ 9 := by norm_num
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
  have hdec : ((8 / 9 : ℝ)) ^ (2 ^ i) ≤ (1 / 16 : ℝ) := by
    calc
      ((8 / 9 : ℝ)) ^ (2 ^ i) ≤ ((8 / 9 : ℝ)) ^ 512 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num : (8 / 9 : ℝ) ≤ 1) hge
      _ ≤ (1 : ℝ) / 10 ^ 26 := eight_ninths_pow_512
      _ ≤ (1 / 16 : ℝ) := by norm_num
  rw [hpow, pow_add, show 3 * (i + 1) = 3 * i + 3 by ring, pow_add]
  have hpos : 0 ≤ (2 : ℝ) ^ (3 * i) * ((8 / 9 : ℝ)) ^ (2 ^ i) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hdec hpos
  linarith [show (2 : ℝ) ^ (3 * i) * (2 : ℝ) ^ 3 * (((8 / 9 : ℝ)) ^ (2 ^ i) * ((8 / 9 : ℝ)) ^ (2 ^ i)) =
    8 * ((2 : ℝ) ^ (3 * i) * ((8 / 9 : ℝ)) ^ (2 ^ i) * ((8 / 9 : ℝ)) ^ (2 ^ i)) by ring]

lemma high_stride_term_le (k : ℕ) :
    (2 : ℝ) ^ (3 * (9 + k)) * ((8 / 9 : ℝ)) ^ (2 ^ (9 + k)) ≤
      (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ (3 * 9) * ((8 / 9 : ℝ)) ^ (2 ^ 9)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := high_stride_ratio_step (9 + k) (by omega)
    rw [show 9 + (k + 1) = (9 + k) + 1 by omega]
    calc
      (2 : ℝ) ^ (3 * ((9 + k) + 1)) * ((8 / 9 : ℝ)) ^ (2 ^ ((9 + k) + 1))
        ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (3 * (9 + k)) * ((8 / 9 : ℝ)) ^ (2 ^ (9 + k))) := hstep
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ (3 * 9) * ((8 / 9 : ℝ)) ^ (2 ^ 9))) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1 / 2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (3 * 9) * ((8 / 9 : ℝ)) ^ (2 ^ 9)) := by
        rw [← mul_assoc, ← pow_succ']

lemma sum_half_pow_le_two (n : ℕ) : ∑ k ∈ range n, ((1 / 2 : ℝ)) ^ k ≤ 2 := by
  have h : ∑ k ∈ range n, ((1 / 2 : ℝ)) ^ k = 2 * (1 - ((1 / 2 : ℝ)) ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have hnn : 0 ≤ ((1 / 2 : ℝ)) ^ n := by positivity
  linarith

lemma sum_high_stride_cube_le (d : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 8 / 9) :
    ∑ i ∈ range d \ range 9, ((2 : ℝ) ^ i) ^ 3 * z ^ (2 ^ i) ≤ (1 : ℝ) / 10 ^ 16 := by
  by_cases hd : d ≤ 9
  · have hemp : range d \ range 9 = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact Finset.range_mono hd
    rw [hemp, Finset.sum_empty]
    positivity
  · push Not at hd
    have hbij : ∑ i ∈ range d \ range 9, ((2 : ℝ) ^ i) ^ 3 * z ^ (2 ^ i) =
        ∑ k ∈ range (d - 9), ((2 : ℝ) ^ (9 + k)) ^ 3 * z ^ (2 ^ (9 + k)) := by
      apply Finset.sum_nbij (fun i => i - 9)
      · intro i hi
        simp only [mem_sdiff, mem_range] at hi ⊢
        omega
      · intro i1 hi1 i2 hi2 heq
        simp only [mem_coe, mem_sdiff, mem_range] at hi1 hi2
        dsimp only at heq
        omega
      · intro k hk
        refine ⟨9 + k, ?_, by dsimp only; omega⟩
        simp only [mem_coe, mem_sdiff, mem_range] at hk ⊢
        omega
      · intro i hi
        simp only [mem_sdiff, mem_range] at hi
        rw [show 9 + (i - 9) = i by omega]
    rw [hbij]
    calc
      ∑ k ∈ range (d - 9), ((2 : ℝ) ^ (9 + k)) ^ 3 * z ^ (2 ^ (9 + k))
        ≤ ∑ k ∈ range (d - 9), (2 : ℝ) ^ (3 * (9 + k)) * ((8 / 9 : ℝ)) ^ (2 ^ (9 + k)) := by
          apply Finset.sum_le_sum
          intro k _
          rw [← pow_mul, mul_comm (9 + k) 3]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hz1 _) (by positivity)
      _ ≤ ∑ k ∈ range (d - 9), (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ (3 * 9) * ((8 / 9 : ℝ)) ^ (2 ^ 9)) :=
          Finset.sum_le_sum (fun k _ => high_stride_term_le k)
      _ = (∑ k ∈ range (d - 9), ((1 / 2 : ℝ)) ^ k) * ((2 : ℝ) ^ 27 * ((8 / 9 : ℝ)) ^ 512) := by
          rw [← Finset.sum_mul, show 3 * 9 = 27 by norm_num, show (2 : ℕ) ^ 9 = 512 by norm_num]
      _ ≤ 2 * ((2 : ℝ) ^ 27 * ((1 : ℝ) / 10 ^ 26)) := by
          have h1 := sum_half_pow_le_two (d - 9)
          have h2 : (2 : ℝ) ^ 27 * ((8 / 9 : ℝ)) ^ 512 ≤ (2 : ℝ) ^ 27 * ((1 : ℝ) / 10 ^ 26) :=
            mul_le_mul_of_nonneg_left eight_ninths_pow_512 (by positivity)
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ (1 : ℝ) / 10 ^ 16 := by norm_num

lemma sum_high_stride_sqrt_le (d : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 8 / 9) :
    ∑ i ∈ range d \ range 9, Real.sqrt (6 * (2 : ℝ) ^ i * z ^ (2 ^ i)) ≤ (1 : ℝ) / 10 ^ 9 := by
  by_cases hd : d ≤ 9
  · have hemp : range d \ range 9 = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact Finset.range_mono hd
    rw [hemp, Finset.sum_empty]
    positivity
  · push Not at hd
    have hbij : ∑ i ∈ range d \ range 9, Real.sqrt (6 * (2 : ℝ) ^ i * z ^ (2 ^ i)) =
        ∑ k ∈ range (d - 9), Real.sqrt (6 * (2 : ℝ) ^ (9 + k) * z ^ (2 ^ (9 + k))) := by
      apply Finset.sum_nbij (fun i => i - 9)
      · intro i hi; simp only [mem_sdiff, mem_range] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 heq; simp only [mem_coe, mem_sdiff, mem_range] at hi1 hi2; dsimp only at heq; omega
      · intro k hk
        refine ⟨9 + k, ?_, by dsimp only; omega⟩
        simp only [mem_coe, mem_sdiff, mem_range] at hk ⊢; omega
      · intro i hi
        simp only [mem_sdiff, mem_range] at hi
        rw [show 9 + (i - 9) = i by omega]
    rw [hbij]
    have hterm : ∀ k : ℕ,
        Real.sqrt (6 * (2 : ℝ) ^ (9 + k) * z ^ (2 ^ (9 + k))) ≤
          ((1 / 2 : ℝ)) ^ k * ((1 : ℝ) / 10 ^ 10) := by
      intro k
      have h1 : 6 * (2 : ℝ) ^ (9 + k) * z ^ (2 ^ (9 + k)) ≤
          6 * ((2 : ℝ) ^ (9 + k) * ((8 / 9 : ℝ)) ^ (2 ^ (9 + k))) := by
        have hzpow : z ^ (2 ^ (9 + k)) ≤ ((8 / 9 : ℝ)) ^ (2 ^ (9 + k)) :=
          pow_le_pow_left₀ hz hz1 _
        nlinarith [mul_le_mul_of_nonneg_left hzpow (show (0 : ℝ) ≤ (2 : ℝ) ^ (9 + k) by positivity)]
      have hstep4 : ∀ n : ℕ, (2 : ℝ) ^ (9 + n) * ((8 / 9 : ℝ)) ^ (2 ^ (9 + n)) ≤
          ((1 / 4 : ℝ)) ^ n * ((2 : ℝ) ^ 9 * ((8 / 9 : ℝ)) ^ 512) := by
        intro n
        induction n with
        | zero =>
          simp only [add_zero, pow_zero, one_mul]
          rw [show (2 : ℕ) ^ 9 = 512 by norm_num]
        | succ m ihm =>
          have hge : 512 ≤ (2 : ℕ) ^ (9 + m) := by
            calc 512 = 2 ^ 9 := by norm_num
            _ ≤ 2 ^ (9 + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hdec : ((8 / 9 : ℝ)) ^ (2 ^ (9 + m)) ≤ (1 / 8 : ℝ) := by
            calc
              ((8 / 9 : ℝ)) ^ (2 ^ (9 + m)) ≤ ((8 / 9 : ℝ)) ^ 512 :=
                pow_le_pow_of_le_one (by positivity) (by norm_num : (8 / 9 : ℝ) ≤ 1) hge
              _ ≤ (1 : ℝ) / 10 ^ 26 := eight_ninths_pow_512
              _ ≤ (1 / 8 : ℝ) := by norm_num
          have hpow : (2 : ℕ) ^ (9 + (m + 1)) = 2 ^ (9 + m) + 2 ^ (9 + m) := by
            rw [show 9 + (m + 1) = (9 + m) + 1 by omega, pow_succ]; ring
          have hpow2 : (2 : ℝ) ^ (9 + (m + 1)) = (2 : ℝ) ^ (9 + m) * 2 := by
            rw [show 9 + (m + 1) = (9 + m) + 1 by omega, pow_succ]
          rw [hpow2, hpow, pow_add ((8 / 9 : ℝ))]
          have hpos : 0 ≤ (2 : ℝ) ^ (9 + m) * ((8 / 9 : ℝ)) ^ (2 ^ (9 + m)) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hdec hpos
          have hnext : (2 : ℝ) ^ (9 + m) * 2 *
              (((8 / 9 : ℝ)) ^ (2 ^ (9 + m)) * ((8 / 9 : ℝ)) ^ (2 ^ (9 + m))) ≤
              (1 / 4 : ℝ) * ((2 : ℝ) ^ (9 + m) * ((8 / 9 : ℝ)) ^ (2 ^ (9 + m))) := by
            linarith [show (2 : ℝ) ^ (9 + m) * 2 *
              (((8 / 9 : ℝ)) ^ (2 ^ (9 + m)) * ((8 / 9 : ℝ)) ^ (2 ^ (9 + m))) =
              2 * ((2 : ℝ) ^ (9 + m) * ((8 / 9 : ℝ)) ^ (2 ^ (9 + m)) *
                ((8 / 9 : ℝ)) ^ (2 ^ (9 + m))) by ring]
          calc
            _ ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ (9 + m) * ((8 / 9 : ℝ)) ^ (2 ^ (9 + m))) := hnext
            _ ≤ (1 / 4 : ℝ) * (((1 / 4 : ℝ)) ^ m * ((2 : ℝ) ^ 9 * ((8 / 9 : ℝ)) ^ 512)) :=
              mul_le_mul_of_nonneg_left ihm (by positivity)
            _ = ((1 / 4 : ℝ)) ^ (m + 1) * ((2 : ℝ) ^ 9 * ((8 / 9 : ℝ)) ^ 512) := by
              rw [← mul_assoc, ← pow_succ']
      have hsq : 6 * (2 : ℝ) ^ (9 + k) * z ^ (2 ^ (9 + k)) ≤
          (((1 / 2 : ℝ)) ^ k * ((1 : ℝ) / 10 ^ 10)) ^ 2 := by
        have hconst : 6 * ((2 : ℝ) ^ 9 * ((8 / 9 : ℝ)) ^ 512) ≤ ((1 : ℝ) / 10 ^ 10) ^ 2 := by
          calc
            6 * ((2 : ℝ) ^ 9 * ((8 / 9 : ℝ)) ^ 512)
              = (6 * (2 : ℝ) ^ 9) * ((8 / 9 : ℝ)) ^ 512 := by rw [mul_assoc]
            _ ≤ (6 * (2 : ℝ) ^ 9) * ((1 : ℝ) / 10 ^ 26) :=
                mul_le_mul_of_nonneg_left eight_ninths_pow_512 (by positivity)
            _ ≤ ((1 : ℝ) / 10 ^ 10) ^ 2 := by norm_num
        calc
          6 * (2 : ℝ) ^ (9 + k) * z ^ (2 ^ (9 + k))
            ≤ 6 * (((1 / 4 : ℝ)) ^ k * ((2 : ℝ) ^ 9 * ((8 / 9 : ℝ)) ^ 512)) :=
              h1.trans (mul_le_mul_of_nonneg_left (hstep4 k) (by norm_num : (0 : ℝ) ≤ 6))
          _ = ((1 / 4 : ℝ)) ^ k * (6 * ((2 : ℝ) ^ 9 * ((8 / 9 : ℝ)) ^ 512)) := by
              rw [← mul_assoc, mul_comm (6 : ℝ), mul_assoc]
          _ ≤ ((1 / 4 : ℝ)) ^ k * ((1 : ℝ) / 10 ^ 10) ^ 2 :=
              mul_le_mul_of_nonneg_left hconst (by positivity)
          _ = (((1 / 2 : ℝ)) ^ k * ((1 : ℝ) / 10 ^ 10)) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      calc
        Real.sqrt (6 * (2 : ℝ) ^ (9 + k) * z ^ (2 ^ (9 + k)))
          ≤ Real.sqrt ((((1 / 2 : ℝ)) ^ k * ((1 : ℝ) / 10 ^ 10)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ((1 / 2 : ℝ)) ^ k * ((1 : ℝ) / 10 ^ 10) := Real.sqrt_sq (by positivity)
    calc
      ∑ k ∈ range (d - 9), Real.sqrt (6 * (2 : ℝ) ^ (9 + k) * z ^ (2 ^ (9 + k)))
        ≤ ∑ k ∈ range (d - 9), ((1 / 2 : ℝ)) ^ k * ((1 : ℝ) / 10 ^ 10) :=
          Finset.sum_le_sum (fun k _ => hterm k)
      _ = (∑ k ∈ range (d - 9), ((1 / 2 : ℝ)) ^ k) * ((1 : ℝ) / 10 ^ 10) := by
          rw [← Finset.sum_mul]
      _ ≤ 2 * ((1 : ℝ) / 10 ^ 10) :=
          mul_le_mul_of_nonneg_right (sum_half_pow_le_two (d - 9)) (by positivity)
      _ ≤ (1 : ℝ) / 10 ^ 9 := by norm_num

/-! ### 2. Cell row enclosures -/

lemma prob_mono_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    probability x ≤ probability y := by
  have hy : 0 ≤ y := hx.trans hxy
  unfold probability
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma variance_mono_half {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    variance x ≤ variance y := by
  unfold variance
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1 - (x + y) by linarith)]

lemma levelTilt_eq_pow (i : ℕ) (z : ℝ) : levelTilt i z = z ^ (2 ^ i) := by
  induction i generalizing z with
  | zero => simp [levelTilt]
  | succ i ih =>
    rw [levelTilt, ih, ← pow_mul, ← pow_succ']

lemma row_getD_eq (lo hi : ℚ) (i : ℕ) (hi9 : i < 9) :
    (rows lo hi).getD i default = row lo hi i := by
  simp [rows, List.getD_eq_getElem?_getD, hi9]

lemma row_enclosure (lo hi : ℚ) (z : ℝ) (i : ℕ)
    (hlo : (0 : ℝ) < (lo : ℝ)) (hlz : (lo : ℝ) ≤ z) (hzh : z ≤ (hi : ℝ)) (hhi : (hi : ℝ) ≤ 1)
    (hgood : rowGood (row lo hi i) = true) :
    let r := row lo hi i
    let t := levelTilt i z
    let pi := probability t
    let qi := probability (t ^ 2)
    (r.w : ℝ) = (2 : ℝ) ^ i ∧
    (r.p : ℝ) ≤ pi ∧ pi ≤ (r.P : ℝ) ∧ pi ≤ (r.pu : ℝ) ∧
    (r.q : ℝ) ≤ qi ∧ qi ≤ (r.R : ℝ) ∧
    (r.v : ℝ) ≤ variance pi ∧ variance pi ≤ (r.V : ℝ) ∧
    (r.u : ℝ) ≤ variance qi ∧ variance qi ≤ (r.U : ℝ) ∧
    meanWeight z i ≤ (r.B : ℝ) ∧
    rho t ≤ (r.rho : ℝ) := by
  dsimp only
  have hg : 0 ≤ (row lo hi i).p ∧ (row lo hi i).p ≤ (row lo hi i).P ∧ (row lo hi i).P ≤ 1 / 2 ∧
      0 ≤ (row lo hi i).q ∧ (row lo hi i).q ≤ (row lo hi i).R ∧ (row lo hi i).R ≤ 1 / 2 ∧
      0 ≤ (row lo hi i).B ∧ 0 ≤ (row lo hi i).v ∧ 0 ≤ (row lo hi i).u ∧
      0 ≤ (row lo hi i).V ∧ 0 ≤ (row lo hi i).U ∧
      0 ≤ (row lo hi i).rho ∧ (row lo hi i).rho ≤ 1 := by
    simpa [rowGood] using hgood
  have hz0 : 0 < z := hlo.trans_le hlz
  have hz1 : z ≤ 1 := hzh.trans hhi
  have ht_eq : levelTilt i z = z ^ (2 ^ i) := levelTilt_eq_pow i z
  have hx_eq : levelTilt i (lo : ℝ) = (lo : ℝ) ^ (2 ^ i) := levelTilt_eq_pow i (lo : ℝ)
  have hy_eq : levelTilt i (hi : ℝ) = (hi : ℝ) ^ (2 ^ i) := levelTilt_eq_pow i (hi : ℝ)
  have hxt : (lo : ℝ) ^ (2 ^ i) ≤ levelTilt i z := by
    rw [ht_eq]; exact pow_le_pow_left₀ hlo.le hlz _
  have hty : levelTilt i z ≤ (hi : ℝ) ^ (2 ^ i) := by
    rw [ht_eq]; exact pow_le_pow_left₀ hz0.le hzh _
  have hx0 : 0 ≤ (lo : ℝ) ^ (2 ^ i) := by positivity
  have ht0 : 0 ≤ levelTilt i z := hx0.trans hxt
  have hy0 : 0 ≤ (hi : ℝ) ^ (2 ^ i) := ht0.trans hty
  have hp_lo : ((row lo hi i).p : ℝ) ≤ probability (levelTilt i z) := by
    have h1 := down_le_real ((lo ^ (2 ^ i)) / (1 + lo ^ (2 ^ i)))
    have h2 : probability ((lo : ℝ) ^ (2 ^ i)) ≤ probability (levelTilt i z) :=
      prob_mono_nonneg hx0 hxt
    unfold row
    dsimp only
    push_cast at h1
    exact h1.trans h2
  have hp_pu : probability (levelTilt i z) ≤ ((row lo hi i).pu : ℝ) := by
    have h2 : probability (levelTilt i z) ≤ probability ((hi : ℝ) ^ (2 ^ i)) :=
      prob_mono_nonneg ht0 hty
    unfold row
    dsimp only
    push_cast
    exact h2
  have hp_hi : probability (levelTilt i z) ≤ ((row lo hi i).P : ℝ) := by
    have h1 := le_up_real ((hi ^ (2 ^ i)) / (1 + hi ^ (2 ^ i)))
    have h2 : probability (levelTilt i z) ≤ ((hi : ℝ) ^ (2 ^ i)) / (1 + (hi : ℝ) ^ (2 ^ i)) :=
      prob_mono_nonneg ht0 hty
    unfold row
    dsimp only
    push_cast at h1
    exact h2.trans h1
  have hq_lo : ((row lo hi i).q : ℝ) ≤ probability ((levelTilt i z) ^ 2) := by
    have h1 := down_le_real ((lo ^ (2 ^ i) * lo ^ (2 ^ i)) / (1 + lo ^ (2 ^ i) * lo ^ (2 ^ i)))
    have h2 : probability (((lo : ℝ) ^ (2 ^ i)) ^ 2) ≤ probability ((levelTilt i z) ^ 2) :=
      prob_mono_nonneg (sq_nonneg _) (pow_le_pow_left₀ hx0 hxt 2)
    unfold row
    dsimp only
    push_cast at h1
    rw [show (lo : ℝ) ^ (2 ^ i) * (lo : ℝ) ^ (2 ^ i) = ((lo : ℝ) ^ (2 ^ i)) ^ 2 by ring] at h1
    exact h1.trans h2
  have hq_hi : probability ((levelTilt i z) ^ 2) ≤ ((row lo hi i).R : ℝ) := by
    have h1 := le_up_real ((hi ^ (2 ^ i) * hi ^ (2 ^ i)) / (1 + hi ^ (2 ^ i) * hi ^ (2 ^ i)))
    have h2 : probability ((levelTilt i z) ^ 2) ≤ probability (((hi : ℝ) ^ (2 ^ i)) ^ 2) :=
      prob_mono_nonneg (sq_nonneg _) (pow_le_pow_left₀ ht0 hty 2)
    unfold row
    dsimp only
    push_cast at h1
    rw [show (hi : ℝ) ^ (2 ^ i) * (hi : ℝ) ^ (2 ^ i) = ((hi : ℝ) ^ (2 ^ i)) ^ 2 by ring] at h1
    exact h2.trans h1
  have hpP_half : ((row lo hi i).P : ℝ) ≤ 1 / 2 := by
    have h : (((row lo hi i).P : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hg.2.2.1
    simpa using h
  have hqR_half : ((row lo hi i).R : ℝ) ≤ 1 / 2 := by
    have h : (((row lo hi i).R : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hg.2.2.2.2.2.1
    simpa using h
  have hv_lo : ((row lo hi i).v : ℝ) ≤ variance (probability (levelTilt i z)) := by
    have h1 : ((row lo hi i).v : ℝ) ≤ variance ((row lo hi i).p : ℝ) := by
      have h := down_le_real ((row lo hi i).p * (1 - (row lo hi i).p))
      unfold row at h ⊢
      dsimp only at h ⊢
      push_cast at h
      exact h
    exact h1.trans (variance_mono_half hp_lo (hp_hi.trans hpP_half))
  have hv_hi : variance (probability (levelTilt i z)) ≤ ((row lo hi i).V : ℝ) := by
    have h1 : variance ((row lo hi i).P : ℝ) ≤ ((row lo hi i).V : ℝ) := by
      have h := le_up_real ((row lo hi i).P * (1 - (row lo hi i).P))
      unfold row at h ⊢
      dsimp only at h ⊢
      push_cast at h
      exact h
    exact (variance_mono_half hp_hi hpP_half).trans h1
  have hu_lo : ((row lo hi i).u : ℝ) ≤ variance (probability ((levelTilt i z) ^ 2)) := by
    have h1 : ((row lo hi i).u : ℝ) ≤ variance ((row lo hi i).q : ℝ) := by
      have h := down_le_real ((row lo hi i).q * (1 - (row lo hi i).q))
      unfold row at h ⊢
      dsimp only at h ⊢
      push_cast at h
      exact h
    exact h1.trans (variance_mono_half hq_lo (hq_hi.trans hqR_half))
  have hu_hi : variance (probability ((levelTilt i z) ^ 2)) ≤ ((row lo hi i).U : ℝ) := by
    have h1 : variance ((row lo hi i).R : ℝ) ≤ ((row lo hi i).U : ℝ) := by
      have h := le_up_real ((row lo hi i).R * (1 - (row lo hi i).R))
      unfold row at h ⊢
      dsimp only at h ⊢
      push_cast at h
      exact h
    exact (variance_mono_half hq_hi hqR_half).trans h1
  have hB : meanWeight z i ≤ ((row lo hi i).B : ℝ) := by
    have hcw := meanWeight_le_cell (lo : ℝ) z (hi : ℝ) i hlo hlz hzh hhi
    have hmin : cellWeight (lo : ℝ) (hi : ℝ) i ≤
        2 * ((2 : ℝ) ^ i) * min (((row lo hi i).P : ℝ) - ((row lo hi i).q : ℝ))
          (((hi : ℝ) ^ (2 ^ i) * (1 - (lo : ℝ) ^ (2 ^ i))) /
            ((1 + (lo : ℝ) ^ (2 ^ i)) * (1 + (lo : ℝ) ^ (2 ^ i) * (lo : ℝ) ^ (2 ^ i)))) := by
      unfold cellWeight
      rw [hx_eq, hy_eq]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply min_le_min
      · have hP : probability ((hi : ℝ) ^ (2 ^ i)) ≤ ((row lo hi i).P : ℝ) := by
          have h1 := le_up_real ((hi ^ (2 ^ i)) / (1 + hi ^ (2 ^ i)))
          unfold row; dsimp only; push_cast at h1; exact h1
        have hq : ((row lo hi i).q : ℝ) ≤ probability (((lo : ℝ) ^ (2 ^ i)) ^ 2) := by
          have h1 := down_le_real ((lo ^ (2 ^ i) * lo ^ (2 ^ i)) / (1 + lo ^ (2 ^ i) * lo ^ (2 ^ i)))
          unfold row; dsimp only; push_cast at h1
          rw [show (lo : ℝ) ^ (2 ^ i) * (lo : ℝ) ^ (2 ^ i) = ((lo : ℝ) ^ (2 ^ i)) ^ 2 by ring] at h1
          exact h1
        linarith
      · rw [sq]
    have hup : 2 * ((2 : ℝ) ^ i) * min (((row lo hi i).P : ℝ) - ((row lo hi i).q : ℝ))
          (((hi : ℝ) ^ (2 ^ i) * (1 - (lo : ℝ) ^ (2 ^ i))) /
            ((1 + (lo : ℝ) ^ (2 ^ i)) * (1 + (lo : ℝ) ^ (2 ^ i) * (lo : ℝ) ^ (2 ^ i)))) ≤
        ((row lo hi i).B : ℝ) := by
      have h := le_up_real (2 * (((row lo hi i).w : ℚ)) *
        min ((row lo hi i).P - (row lo hi i).q)
          ((hi ^ (2 ^ i)) * (1 - lo ^ (2 ^ i)) / ((1 + lo ^ (2 ^ i)) * (1 + lo ^ (2 ^ i) * lo ^ (2 ^ i)))))
      simp only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_min, Rat.cast_sub,
        Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_pow] at h
      have hw' : (((row lo hi i).w : ℕ) : ℝ) = (2 : ℝ) ^ i := by simp [row]
      rw [hw'] at h
      exact h
    exact hcw.trans (hmin.trans hup)
  have hrho : rho (levelTilt i z) ≤ ((row lo hi i).rho : ℝ) := by
    have h1 : rho (levelTilt i z) = 1 - 2 * variance (probability (levelTilt i z)) := by
      unfold rho variance probability
      have hpos : 0 < 1 + levelTilt i z := by positivity
      field_simp [hpos.ne']
      ring
    have h2 : 1 - 2 * ((row lo hi i).v : ℝ) ≤ ((row lo hi i).rho : ℝ) := by
      have h := le_up_real (1 - 2 * (row lo hi i).v)
      unfold row at h ⊢
      dsimp only at h ⊢
      push_cast at h
      exact h
    linarith
  exact ⟨by simp [row], hp_lo, hp_hi, hp_pu, hq_lo, hq_hi, hv_lo, hv_hi, hu_lo, hu_hi, hB, hrho⟩

/-! ### 3. Variance, referenceAmp, referenceCost, costList, reserve, and poleCost soundness -/

lemma levelRow_mul_le (i m : ℕ) : ((levelRow i m : ℕ) : ℝ) * (2 : ℝ) ^ i ≤ (m : ℝ) := by
  exact_mod_cast AllTiltDisplacement.level_capacity i m

lemma refVariance_bounds (lo hi : ℚ) (M m d : ℕ) (z : ℝ)
    (hM : 2048 ≤ M) (hm : M ≤ m) (hd : 9 ≤ d + 1)
    (hlo : (0 : ℝ) < (lo : ℝ)) (hlz : (lo : ℝ) ≤ z) (hzh : z ≤ (hi : ℝ)) (hhi : (hi : ℝ) ≤ 8 / 9)
    (hgood : (rows lo hi).all rowGood = true) :
    let rs := rows lo hi
    let vl := down (sumQ (rs.map (fun r => 2 * (r.w : ℚ) * r.v * (1 - (r.w : ℚ) / M))))
    let vu := up (sumQ (rs.map (fun r => 2 * (r.w : ℚ) * r.V)) + pad)
    (m : ℝ) * (vl : ℝ) ≤ refVariance (d + 1) m z ∧
    refVariance (d + 1) m z ≤ (m : ℝ) * (vu : ℝ) := by
  dsimp only
  have hgood_i : ∀ i < 9, rowGood (row lo hi i) = true := by
    intro i hi9
    have hmem : row lo hi i ∈ rows lo hi := List.mem_map.mpr ⟨i, List.mem_range.mpr hi9, rfl⟩
    exact List.all_eq_true.mp hgood _ hmem
  have hz0 : 0 < z := hlo.trans_le hlz
  have hz1 : z ≤ 8 / 9 := hzh.trans hhi
  have hhi1 : (hi : ℝ) ≤ 1 := hhi.trans (by norm_num)
  constructor
  · -- Lower bound: m * vl ≤ refVariance
    have hdown := down_le_real (sumQ ((rows lo hi).map (fun r => 2 * (r.w : ℚ) * r.v * (1 - (r.w : ℚ) / M))))
    have hsum_q : (sumQ ((rows lo hi).map (fun r => 2 * (r.w : ℚ) * r.v * (1 - (r.w : ℚ) / M))) : ℝ) =
        ∑ i ∈ range 9, 2 * (2 : ℝ) ^ i * ((row lo hi i).v : ℝ) * (1 - (2 : ℝ) ^ i / (M : ℝ)) := by
      unfold rows
      rw [List.map_map, sumQ_map_range_real]
      apply Finset.sum_congr rfl
      intro i _
      simp [Function.comp_apply, row]
    calc
      (m : ℝ) * (down (sumQ ((rows lo hi).map (fun r => 2 * (r.w : ℚ) * r.v * (1 - (r.w : ℚ) / M)))) : ℝ)
        ≤ (m : ℝ) * ∑ i ∈ range 9, 2 * (2 : ℝ) ^ i * ((row lo hi i).v : ℝ) * (1 - (2 : ℝ) ^ i / (M : ℝ)) := by
          rw [← hsum_q]; exact mul_le_mul_of_nonneg_left hdown (Nat.cast_nonneg m)
      _ = ∑ i ∈ range 9, 2 * ((m : ℝ) * (1 - (2 : ℝ) ^ i / (M : ℝ))) * (2 : ℝ) ^ i * ((row lo hi i).v : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ ∑ i ∈ range 9, 2 * (((levelRow i m : ℕ) : ℝ) * (2 : ℝ) ^ i) * (2 : ℝ) ^ i *
            variance (probability (levelTilt i z)) := by
          apply Finset.sum_le_sum
          intro i hi9
          have hi9' := mem_range.mp hi9
          have henc := row_enclosure lo hi z i hlo hlz hzh hhi1 (hgood_i i hi9')
          have hcap := DeterministicModerateSource.cap_mul_lower m M i hM hm
          rw [← levelRow_div] at hcap
          unfold DeterministicModerateSource.strideR at hcap
          have hv0 : 0 ≤ ((row lo hi i).v : ℝ) := by
            have hg : 0 ≤ (row lo hi i).v := (rowGood_unpack (hgood_i i hi9')).2.2.2.2.2.2.2.1
            exact_mod_cast hg
          have h1M : 0 ≤ 1 - (2 : ℝ) ^ i / (M : ℝ) := by
            have h2i : (2 : ℝ) ^ i ≤ 256 := by
              calc (2 : ℝ) ^ i ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) (by omega)
              _ = 256 := by norm_num
            have hM' : (2048 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
            rw [sub_nonneg, div_le_one (by linarith)]
            linarith
          have hprod := mul_le_mul hcap henc.2.2.2.2.2.2.1 hv0 (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ i by positivity)
          linarith
      _ = ∑ i ∈ range 9, 2 * (levelRow i m : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
            variance (probability (levelTilt i z)) := by
          apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ refVariance (d + 1) m z := by
          unfold refVariance
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd)
          intro i _ _
          have hp := probability_bounds (levelTilt i z) (by rw [levelTilt_eq_pow]; positivity)
          have hv : 0 ≤ variance (probability (levelTilt i z)) := by
            unfold variance; exact mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
          positivity
  · -- Upper bound: refVariance ≤ m * vu
    have hup := le_up_real (sumQ ((rows lo hi).map (fun r => 2 * (r.w : ℚ) * r.V)) + pad)
    have hsum_q : (sumQ ((rows lo hi).map (fun r => 2 * (r.w : ℚ) * r.V)) : ℝ) =
        ∑ i ∈ range 9, 2 * (2 : ℝ) ^ i * ((row lo hi i).V : ℝ) := by
      unfold rows
      rw [List.map_map, sumQ_map_range_real]
      apply Finset.sum_congr rfl
      intro i _
      simp [Function.comp_apply, row]
    have hsplit : refVariance (d + 1) m z =
        (∑ i ∈ range 9, 2 * (levelRow i m : ℝ) * ((2 : ℝ) ^ i) ^ 2 * variance (probability (levelTilt i z))) +
        (∑ i ∈ range (d + 1) \ range 9,
          2 * (levelRow i m : ℝ) * ((2 : ℝ) ^ i) ^ 2 * variance (probability (levelTilt i z))) := by
      unfold refVariance
      rw [← Finset.sum_sdiff (Finset.range_mono hd), add_comm]
    have hhead : ∑ i ∈ range 9, 2 * (levelRow i m : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
          variance (probability (levelTilt i z)) ≤
        (m : ℝ) * ∑ i ∈ range 9, 2 * (2 : ℝ) ^ i * ((row lo hi i).V : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi9
      have hi9' := mem_range.mp hi9
      have henc := row_enclosure lo hi z i hlo hlz hzh hhi1 (hgood_i i hi9')
      have hcap := levelRow_mul_le i m
      have hp := probability_bounds (levelTilt i z) (by rw [levelTilt_eq_pow]; positivity)
      have hv0 : 0 ≤ variance (probability (levelTilt i z)) := by
        unfold variance; exact mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
      have h1 := mul_le_mul hcap henc.2.2.2.2.2.2.2.1 hv0 (Nat.cast_nonneg m)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ i by positivity)
      linarith
    have htail : ∑ i ∈ range (d + 1) \ range 9,
          2 * (levelRow i m : ℝ) * ((2 : ℝ) ^ i) ^ 2 * variance (probability (levelTilt i z)) ≤
        (m : ℝ) * (pad : ℝ) := by
      have hle : ∑ i ∈ range (d + 1) \ range 9,
            2 * (levelRow i m : ℝ) * ((2 : ℝ) ^ i) ^ 2 * variance (probability (levelTilt i z)) ≤
          2 * (m : ℝ) * ∑ i ∈ range (d + 1) \ range 9, ((2 : ℝ) ^ i) ^ 3 * z ^ (2 ^ i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have hcap := levelRow_mul_le i m
        have ht0 : 0 ≤ levelTilt i z := by rw [levelTilt_eq_pow]; positivity
        have hv : variance (probability (levelTilt i z)) ≤ z ^ (2 ^ i) := by
          rw [variance_probability _ ht0, levelTilt_eq_pow]
          exact DeterministicModerateSource.unitV_le (by positivity)
        have hpow : (2 : ℝ) ^ i ≤ ((2 : ℝ) ^ i) ^ 3 := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
          nlinarith [sq_nonneg ((2 : ℝ) ^ i)]
        have hp := probability_bounds (levelTilt i z) ht0
        have hv0 : 0 ≤ variance (probability (levelTilt i z)) := by
          unfold variance; exact mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
        have hstep1 := mul_le_mul hcap hv hv0 (Nat.cast_nonneg m)
        have hstep2 : 2 * (levelRow i m : ℝ) * ((2 : ℝ) ^ i) ^ 2 *
            variance (probability (levelTilt i z)) ≤
            2 * (m : ℝ) * (2 : ℝ) ^ i * z ^ (2 ^ i) := by
          have := mul_le_mul_of_nonneg_left hstep1 (show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ i by positivity)
          linarith
        have hstep3 : 2 * (m : ℝ) * (2 : ℝ) ^ i * z ^ (2 ^ i) ≤
            2 * (m : ℝ) * (((2 : ℝ) ^ i) ^ 3 * z ^ (2 ^ i)) := by
          have := mul_le_mul_of_nonneg_right hpow (show (0 : ℝ) ≤ z ^ (2 ^ i) by positivity)
          have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 * (m : ℝ) by positivity)
          linarith
        exact hstep2.trans hstep3
      have hcube := sum_high_stride_cube_le (d + 1) z hz0.le hz1
      calc
        _ ≤ 2 * (m : ℝ) * ((1 : ℝ) / 10 ^ 16) :=
          hle.trans (mul_le_mul_of_nonneg_left hcube (by positivity))
        _ ≤ (m : ℝ) * (pad : ℝ) := by
          have hpad : (2 : ℝ) * ((1 : ℝ) / 10 ^ 16) ≤ (pad : ℝ) := by norm_num [pad]
          have := mul_le_mul_of_nonneg_left hpad (Nat.cast_nonneg m)
          linarith
    rw [hsplit]
    calc
      _ ≤ (m : ℝ) * (∑ i ∈ range 9, 2 * (2 : ℝ) ^ i * ((row lo hi i).V : ℝ)) + (m : ℝ) * (pad : ℝ) :=
        add_le_add hhead htail
      _ = (m : ℝ) * ((sumQ ((rows lo hi).map (fun r => 2 * (r.w : ℚ) * r.V)) : ℝ) + (pad : ℝ)) := by
        rw [hsum_q]; ring
      _ ≤ (m : ℝ) * (up (sumQ ((rows lo hi).map (fun r => 2 * (r.w : ℚ) * r.V)) + pad) : ℝ) := by
        push_cast at hup
        exact mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg m)

lemma refNorm_eq_referenceAmp (d m : ℕ) (z theta : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 8 / 9) :
    DenominatorDeletion.refNorm d m z (centeredPoint z theta) =
      referenceAmp d m z 1 theta := by
  unfold DenominatorDeletion.refNorm referenceAmp
  exact ModerateSignedBridge.char_norm_eq_pathAmp d m z theta (fun _ => 0) hz hz1
    (fun i _ => Nat.zero_le _)

lemma denominator_ge_den1 (lo hi a : ℚ) (z theta : ℝ) (i : ℕ)
    (hlo : (0 : ℝ) < (lo : ℝ)) (hlz : (lo : ℝ) ≤ z) (hzh : z ≤ (hi : ℝ)) (hhi : (hi : ℝ) ≤ 1)
    (hgood : rowGood (row lo hi i) = true) (ht : 0 ≤ theta) (hta : theta ≤ (a : ℝ)) :
    (den1 a (row lo hi i) : ℝ) ≤
      denominator (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) := by
  have henc := row_enclosure lo hi z i hlo hlz hzh hhi hgood
  have hz0 : 0 ≤ z := hlo.le.trans hlz
  have hv0 : 0 ≤ variance (probability (levelTilt i z)) := by
    have hp := probability_bounds (levelTilt i z) (by rw [levelTilt_eq_pow]; positivity)
    unfold variance; exact mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have hsq : ((2 : ℝ) ^ i * theta) ^ 2 ≤ ((2 : ℝ) ^ i * (a : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hta (by positivity)) 2
  have hmin : min (4 : ℝ) (((2 : ℝ) ^ i * theta) ^ 2) ≤ min (4 : ℝ) (((2 : ℝ) ^ i * (a : ℝ)) ^ 2) :=
    min_le_min le_rfl hsq
  have hprod : variance (probability (levelTilt i z)) * min (4 : ℝ) (((2 : ℝ) ^ i * theta) ^ 2) ≤
      ((row lo hi i).V : ℝ) * min (4 : ℝ) (((2 : ℝ) ^ i * (a : ℝ)) ^ 2) :=
    mul_le_mul henc.2.2.2.2.2.2.2.1 hmin (le_min (by norm_num) (sq_nonneg _))
      (hv0.trans henc.2.2.2.2.2.2.2.1)
  unfold den1 denominator
  push_cast
  rw [henc.1]
  linarith

lemma denominator_ge_den2 (lo hi a : ℚ) (z theta : ℝ) (i : ℕ)
    (hlo : (0 : ℝ) < (lo : ℝ)) (hlz : (lo : ℝ) ≤ z) (hzh : z ≤ (hi : ℝ)) (hhi : (hi : ℝ) ≤ 1)
    (hgood : rowGood (row lo hi i) = true) (ht : 0 ≤ theta) (hta : theta ≤ (a : ℝ)) :
    (den2 a (row lo hi i) : ℝ) ≤
      denominator (probability ((levelTilt i z) ^ 2)) (2 * (2 : ℝ) ^ i * theta) := by
  have henc := row_enclosure lo hi z i hlo hlz hzh hhi hgood
  have hu0 : 0 ≤ variance (probability ((levelTilt i z) ^ 2)) := by
    have hp := probability_bounds ((levelTilt i z) ^ 2) (sq_nonneg _)
    unfold variance; exact mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have hsq : (2 * (2 : ℝ) ^ i * theta) ^ 2 ≤ (2 * (2 : ℝ) ^ i * (a : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hta (by positivity)) 2
  have hmin : min (4 : ℝ) ((2 * (2 : ℝ) ^ i * theta) ^ 2) ≤
      min (4 : ℝ) ((2 * (2 : ℝ) ^ i * (a : ℝ)) ^ 2) :=
    min_le_min le_rfl hsq
  have hprod : variance (probability ((levelTilt i z) ^ 2)) *
        min (4 : ℝ) ((2 * (2 : ℝ) ^ i * theta) ^ 2) ≤
      ((row lo hi i).U : ℝ) * min (4 : ℝ) ((2 * (2 : ℝ) ^ i * (a : ℝ)) ^ 2) :=
    mul_le_mul henc.2.2.2.2.2.2.2.2.2.1 hmin (le_min (by norm_num) (sq_nonneg _))
      (hu0.trans henc.2.2.2.2.2.2.2.2.2.1)
  unfold den2 denominator
  push_cast
  rw [henc.1]
  linarith

lemma denominator_ge_inv289 (p T : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 8 / 17) :
    (1 / 289 : ℝ) ≤ denominator p T := by
  have hvc := variance_cap p hp hp1
  have hmin : min (4 : ℝ) (T ^ 2) ≤ 4 := min_le_left _ _
  have hmul : variance p * min (4 : ℝ) (T ^ 2) ≤ (72 / 289 : ℝ) * 4 :=
    mul_le_mul hvc.2 hmin (le_min (by norm_num) (sq_nonneg _)) (by norm_num)
  unfold denominator
  linarith

lemma modulusCostList_layers_zero (d m : ℕ) (z w theta : ℝ) :
    modulusCostList (pathBits (layers d m z w (fun _ => 0))) theta =
      ∑ i ∈ range d, 2 * (levelRow i m : ℝ) *
        amplitudeCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * w * theta) := by
  induction d generalizing m z w with
  | zero => simp [modulusCostList, layers, pathBits, bitSum]
  | succ d ih =>
    unfold modulusCostList
    rw [layers, pathBits, bitSum_append, bitSum_layer]
    simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero, Finset.sum_range_succ']
    change ((2 * m : ℕ) : ℝ) * amplitudeCost (probability z) (w * theta) +
      modulusCostList (pathBits (layers d (m / 2) (z ^ 2) (2 * w) (fun _ => 0))) theta = _
    rw [ih (m / 2) (z ^ 2) (2 * w)]
    simp only [levelRow, levelTilt, pow_zero, one_mul, Nat.cast_mul, Nat.cast_ofNat]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show (2 : ℝ) ^ i * (2 * w) * theta = (2 : ℝ) ^ (i + 1) * w * theta by rw [pow_succ]; ring]

lemma referenceCost_le_Qref (lo hi a : ℚ) (m d : ℕ) (z theta : ℝ)
    (hd : 9 ≤ d + 1)
    (hlo : (0 : ℝ) < (lo : ℝ)) (hlz : (lo : ℝ) ≤ z) (hzh : z ≤ (hi : ℝ)) (hhi : (hi : ℝ) ≤ 8 / 9)
    (ht : 0 ≤ theta) (hta : theta ≤ (a : ℝ))
    (hgood : (rows lo hi).all rowGood = true)
    (hden : (rows lo hi).all (fun r => decide (0 < den1 a r ∧ 0 < den2 a r)) = true) :
    let Qref := pad + sumQ ((rows lo hi).map (fun r => up ((r.w : ℚ) ^ 3 * r.V ^ 2 / den1 a r)))
    referenceCost (d + 1) m z theta ≤ (m : ℝ) * (Qref : ℝ) * theta ^ 4 := by
  dsimp only
  have hgood_i : ∀ i < 9, rowGood (row lo hi i) = true := fun i hi9 =>
    List.all_eq_true.mp hgood _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi9, rfl⟩)
  have hden_i : ∀ i < 9, (0 : ℚ) < den1 a (row lo hi i) := fun i hi9 =>
    (of_decide_eq_true (List.all_eq_true.mp hden _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi9, rfl⟩))).1
  have hz0 : 0 < z := hlo.trans_le hlz
  have hz1 : z ≤ 8 / 9 := hzh.trans hhi
  have hhi1 : (hi : ℝ) ≤ 1 := hhi.trans (by norm_num)
  have hformula : referenceCost (d + 1) m z theta =
      ∑ i ∈ range (d + 1), 2 * (levelRow i m : ℝ) *
        amplitudeCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) := by
    unfold referenceCost actualBits
    simpa using modulusCostList_layers_zero (d + 1) m z 1 theta
  rw [hformula, ← Finset.sum_sdiff (Finset.range_mono hd), add_comm]
  have hsum_q : (sumQ ((rows lo hi).map (fun r => up ((r.w : ℚ) ^ 3 * r.V ^ 2 / den1 a r))) : ℝ) =
      ∑ i ∈ range 9, (up (((row lo hi i).w : ℚ) ^ 3 * (row lo hi i).V ^ 2 / den1 a (row lo hi i)) : ℝ) := by
    unfold rows
    rw [List.map_map, sumQ_map_range_real]
    rfl
  have hhead : ∑ i ∈ range 9, 2 * (levelRow i m : ℝ) *
        amplitudeCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) ≤
      (m : ℝ) * (∑ i ∈ range 9,
        (up (((row lo hi i).w : ℚ) ^ 3 * (row lo hi i).V ^ 2 / den1 a (row lo hi i)) : ℝ)) * theta ^ 4 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi9
    have hi9' := mem_range.mp hi9
    have henc := row_enclosure lo hi z i hlo hlz hzh hhi1 (hgood_i i hi9')
    have hcap := levelRow_mul_le i m
    have hdpos : (0 : ℝ) < (den1 a (row lo hi i) : ℝ) := by exact_mod_cast hden_i i hi9'
    have hden_le := denominator_ge_den1 lo hi a z theta i hlo hlz hzh hhi1 (hgood_i i hi9') ht hta
    have hp := probability_bounds (levelTilt i z) (by rw [levelTilt_eq_pow]; positivity)
    have hv0 : 0 ≤ variance (probability (levelTilt i z)) := by
      unfold variance; exact mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    have hup := le_up_real (((row lo hi i).w : ℚ) ^ 3 * (row lo hi i).V ^ 2 / den1 a (row lo hi i))
    push_cast at hup
    rw [henc.1] at hup
    unfold amplitudeCost
    have hterm : 2 * (levelRow i m : ℝ) *
        (variance (probability (levelTilt i z)) ^ 2 * ((2 : ℝ) ^ i * theta) ^ 4 /
          (2 * denominator (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta))) =
        ((levelRow i m : ℝ) * (2 : ℝ) ^ i) *
          (((2 : ℝ) ^ i) ^ 3 * variance (probability (levelTilt i z)) ^ 2 /
            denominator (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta)) * theta ^ 4 := by
      have hdpos' : 0 < denominator (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) :=
        hdpos.trans_le hden_le
      field_simp [hdpos'.ne']
    rw [hterm]
    have hdpos' : 0 < denominator (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) := hdpos.trans_le hden_le
    have hfrac : ((2 : ℝ) ^ i) ^ 3 * variance (probability (levelTilt i z)) ^ 2 /
          denominator (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) ≤
        ((2 : ℝ) ^ i) ^ 3 * ((row lo hi i).V : ℝ) ^ 2 / (den1 a (row lo hi i) : ℝ) := by
      apply div_le_div₀ (by positivity)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 henc.2.2.2.2.2.2.2.1 2) (by positivity)
      · exact hdpos
      · exact hden_le
    have hcomb := mul_le_mul hcap (hfrac.trans hup) (div_nonneg (by positivity) (hdpos.trans_le hden_le).le) (Nat.cast_nonneg m)
    exact mul_le_mul_of_nonneg_right hcomb (by positivity)
  have htail : ∑ i ∈ range (d + 1) \ range 9, 2 * (levelRow i m : ℝ) *
        amplitudeCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) ≤
      (m : ℝ) * (pad : ℝ) * theta ^ 4 := by
    have hle : ∑ i ∈ range (d + 1) \ range 9, 2 * (levelRow i m : ℝ) *
          amplitudeCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) ≤
        289 * (m : ℝ) * theta ^ 4 * ∑ i ∈ range (d + 1) \ range 9, ((2 : ℝ) ^ i) ^ 3 * z ^ (2 ^ i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hcap := levelRow_mul_le i m
      have ht_le : levelTilt i z ≤ 8 / 9 := by
        rw [levelTilt_eq_pow]
        exact (pow_le_pow_of_le_one hz0.le (hz1.trans (by norm_num)) (Nat.one_le_two_pow)).trans (by simpa using hz1)
      have ht0 : 0 ≤ levelTilt i z := by rw [levelTilt_eq_pow]; positivity
      have hpc := probability_cap (levelTilt i z) ht0 ht_le
      have hden289 := denominator_ge_inv289 _ ((2 : ℝ) ^ i * theta) hpc.1 hpc.2
      have hv_le : variance (probability (levelTilt i z)) ≤ z ^ (2 ^ i) := by
        rw [variance_probability _ ht0, levelTilt_eq_pow]
        exact DeterministicModerateSource.unitV_le (by positivity)
      have hv_le1 : variance (probability (levelTilt i z)) ≤ 1 :=
        (variance_cap _ hpc.1 hpc.2).2.trans (by norm_num)
      have hv0 : 0 ≤ variance (probability (levelTilt i z)) := (variance_cap _ hpc.1 hpc.2).1
      have hvsq : variance (probability (levelTilt i z)) ^ 2 ≤ z ^ (2 ^ i) := by
        calc variance (probability (levelTilt i z)) ^ 2
          = variance (probability (levelTilt i z)) * variance (probability (levelTilt i z)) := sq _
        _ ≤ 1 * z ^ (2 ^ i) := mul_le_mul hv_le1 hv_le hv0 (by norm_num)
        _ = z ^ (2 ^ i) := one_mul _
      unfold amplitudeCost
      have hdpos' : 0 < denominator (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) :=
        lt_of_lt_of_le (by norm_num) hden289
      have hterm : 2 * (levelRow i m : ℝ) *
          (variance (probability (levelTilt i z)) ^ 2 * ((2 : ℝ) ^ i * theta) ^ 4 /
            (2 * denominator (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta))) =
          ((levelRow i m : ℝ) * (2 : ℝ) ^ i) *
            (((2 : ℝ) ^ i) ^ 3 * variance (probability (levelTilt i z)) ^ 2 /
              denominator (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta)) * theta ^ 4 := by
        field_simp [hdpos'.ne']
      rw [hterm]
      have hfrac : ((2 : ℝ) ^ i) ^ 3 * variance (probability (levelTilt i z)) ^ 2 /
            denominator (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) ≤
          289 * (((2 : ℝ) ^ i) ^ 3 * z ^ (2 ^ i)) := by
        rw [div_le_iff₀ hdpos']
        have := mul_le_mul_of_nonneg_left hden289 (show (0 : ℝ) ≤ 289 * (((2 : ℝ) ^ i) ^ 3 * z ^ (2 ^ i)) by positivity)
        have h1 := mul_le_mul_of_nonneg_left hvsq (show (0 : ℝ) ≤ ((2 : ℝ) ^ i) ^ 3 by positivity)
        linarith
      have hcomb := mul_le_mul hcap hfrac (by positivity) (Nat.cast_nonneg m)
      have hmul := mul_le_mul_of_nonneg_right hcomb (by positivity : (0 : ℝ) ≤ theta ^ 4)
      linarith
    have hcube := sum_high_stride_cube_le (d + 1) z hz0.le hz1
    calc
      _ ≤ 289 * (m : ℝ) * theta ^ 4 * ((1 : ℝ) / 10 ^ 16) :=
        hle.trans (mul_le_mul_of_nonneg_left hcube (by positivity))
      _ ≤ (m : ℝ) * (pad : ℝ) * theta ^ 4 := by
        have hp : (289 : ℝ) * ((1 : ℝ) / 10 ^ 16) ≤ (pad : ℝ) := by norm_num [pad]
        have := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ (m : ℝ) * theta ^ 4 by positivity)
        linarith
  have htot := add_le_add hhead htail
  have hcast : (m : ℝ) * ((pad + sumQ ((rows lo hi).map (fun r =>
      up ((r.w : ℚ) ^ 3 * r.V ^ 2 / den1 a r))) : ℚ) : ℝ) * theta ^ 4 =
      (m : ℝ) * (∑ i ∈ range 9, (up (((row lo hi i).w : ℚ) ^ 3 * (row lo hi i).V ^ 2 / den1 a (row lo hi i)) : ℝ)) * theta ^ 4 +
      (m : ℝ) * (pad : ℝ) * theta ^ 4 := by
    rw [Rat.cast_add, hsum_q]; ring
  rw [hcast]
  exact htot

lemma costList_layers_eq (d m : ℕ) (z w theta : ℝ) (l : ℕ → ℕ) :
    costList (pathBits (layers d m z w l)) theta =
      ∑ i ∈ range d,
        (((2 * (levelRow i m - l i) : ℕ) : ℝ) *
            phaseCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * w * theta) +
          (l i : ℝ) *
            phaseCost (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * w * theta))) := by
  induction d generalizing m z w l with
  | zero => simp [costList, layers, pathBits, bitSum]
  | succ d ih =>
    unfold costList
    rw [layers, pathBits, bitSum_append, bitSum_layer]
    simp only [Nat.sub_zero, Finset.sum_range_succ']
    change ((2 * (m - l 0) : ℕ) : ℝ) * phaseCost (probability z) (w * theta) +
      (l 0 : ℝ) * phaseCost (probability (z ^ 2)) (2 * w * theta) +
      costList (pathBits (layers d (m / 2) (z ^ 2) (2 * w) (fun i => l (i + 1)))) theta = _
    rw [ih (m / 2) (z ^ 2) (2 * w) (fun i => l (i + 1))]
    simp only [levelRow, levelTilt, pow_zero, one_mul]
    rw [show 2 * w * theta = 2 * (w * theta) by ring, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show (2 : ℝ) ^ i * (2 * w) * theta = (2 : ℝ) ^ (i + 1) * w * theta by rw [pow_succ]; ring]

lemma costList_le_J (lo hi a : ℚ) (m d : ℕ) (z theta : ℝ) (l : ℕ → ℕ)
    (hd : 9 ≤ d + 1)
    (hlo : (0 : ℝ) < (lo : ℝ)) (hlz : (lo : ℝ) ≤ z) (hzh : z ≤ (hi : ℝ)) (hhi : (hi : ℝ) ≤ 8 / 9)
    (ht : 0 ≤ theta) (hta : theta ≤ (a : ℝ)) (hcap : CapOK (d + 1) m l)
    (hgood : (rows lo hi).all rowGood = true)
    (hden : (rows lo hi).all (fun r => decide (0 < den1 a r ∧ 0 < den2 a r)) = true) :
    let J := pad + sumQ ((rows lo hi).map (fun r =>
      up ((r.w : ℚ) ^ 2 * max (2 * r.V * (1 - 2 * r.p) / den1 a r)
        (8 * r.U * (1 - 2 * r.q) / den2 a r))))
    costList (actualBits (d + 1) m z l) theta ≤ (m : ℝ) * (J : ℝ) * theta ^ 3 / 6 := by
  dsimp only
  have hgood_i : ∀ i < 9, rowGood (row lo hi i) = true := fun i hi9 =>
    List.all_eq_true.mp hgood _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi9, rfl⟩)
  have hden_i : ∀ i < 9, (0 : ℚ) < den1 a (row lo hi i) ∧ (0 : ℚ) < den2 a (row lo hi i) := fun i hi9 =>
    of_decide_eq_true (List.all_eq_true.mp hden _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi9, rfl⟩))
  have hz0 : 0 < z := hlo.trans_le hlz
  have hz1 : z ≤ 8 / 9 := hzh.trans hhi
  have hhi1 : (hi : ℝ) ≤ 1 := hhi.trans (by norm_num)
  have hformula : costList (actualBits (d + 1) m z l) theta =
      ∑ i ∈ range (d + 1),
        (((2 * (levelRow i m - l i) : ℕ) : ℝ) *
            phaseCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) +
          (l i : ℝ) *
            phaseCost (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta))) := by
    unfold actualBits
    simpa using costList_layers_eq (d + 1) m z 1 theta l
  rw [hformula, ← Finset.sum_sdiff (Finset.range_mono hd), add_comm]
  -- Pointwise convex combination bound at each level i
  have hlevel : ∀ i < d + 1,
      ((2 * (levelRow i m - l i) : ℕ) : ℝ) *
          phaseCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) +
        (l i : ℝ) *
          phaseCost (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta)) ≤
      (levelRow i m : ℝ) * max
        (2 * phaseCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta))
        (phaseCost (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta))) := by
    intro i hi
    have hli : l i ≤ levelRow i m := by
      have := hcap i hi
      rwa [← levelRow_div] at this
    have hsub : ((levelRow i m - l i : ℕ) : ℝ) = (levelRow i m : ℝ) - (l i : ℝ) :=
      Nat.cast_sub hli
    push_cast
    rw [hsub]
    have h1 := mul_le_mul_of_nonneg_left (le_max_left
      (2 * phaseCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta))
      (phaseCost (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta))))
      (show (0 : ℝ) ≤ (levelRow i m : ℝ) - (l i : ℝ) by linarith [show (l i : ℝ) ≤ (levelRow i m : ℝ) by exact_mod_cast hli])
    have h2 := mul_le_mul_of_nonneg_left (le_max_right
      (2 * phaseCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta))
      (phaseCost (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta))))
      (Nat.cast_nonneg (l i))
    linarith
  have hsum_q : (sumQ ((rows lo hi).map (fun r =>
      up ((r.w : ℚ) ^ 2 * max (2 * r.V * (1 - 2 * r.p) / den1 a r)
        (8 * r.U * (1 - 2 * r.q) / den2 a r)))) : ℝ) =
      ∑ i ∈ range 9, (up (((row lo hi i).w : ℚ) ^ 2 *
        max (2 * (row lo hi i).V * (1 - 2 * (row lo hi i).p) / den1 a (row lo hi i))
            (8 * (row lo hi i).U * (1 - 2 * (row lo hi i).q) / den2 a (row lo hi i))) : ℝ) := by
    unfold rows
    rw [List.map_map, sumQ_map_range_real]
    rfl
  have hhead : ∑ i ∈ range 9,
        (((2 * (levelRow i m - l i) : ℕ) : ℝ) *
            phaseCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) +
          (l i : ℝ) *
            phaseCost (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta))) ≤
      (m : ℝ) * (∑ i ∈ range 9, (up (((row lo hi i).w : ℚ) ^ 2 *
        max (2 * (row lo hi i).V * (1 - 2 * (row lo hi i).p) / den1 a (row lo hi i))
            (8 * (row lo hi i).U * (1 - 2 * (row lo hi i).q) / den2 a (row lo hi i))) : ℝ)) * theta ^ 3 / 6 := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi9
    have hi9' := mem_range.mp hi9
    have henc := row_enclosure lo hi z i hlo hlz hzh hhi1 (hgood_i i hi9')
    have hd1 : (0 : ℝ) < (den1 a (row lo hi i) : ℝ) := by exact_mod_cast (hden_i i hi9').1
    have hd2 : (0 : ℝ) < (den2 a (row lo hi i) : ℝ) := by exact_mod_cast (hden_i i hi9').2
    have hden1 := denominator_ge_den1 lo hi a z theta i hlo hlz hzh hhi1 (hgood_i i hi9') ht hta
    have hden2 := denominator_ge_den2 lo hi a z theta i hlo hlz hzh hhi1 (hgood_i i hi9') ht hta
    have hP_half : ((row lo hi i).P : ℝ) ≤ 1 / 2 := by
      simpa using Rat.cast_le (K := ℝ).mpr (rowGood_unpack (hgood_i i hi9')).2.2.1
    have hR_half : ((row lo hi i).R : ℝ) ≤ 1 / 2 := by
      simpa using Rat.cast_le (K := ℝ).mpr (rowGood_unpack (hgood_i i hi9')).2.2.2.2.2.1
    have hp1 : 0 ≤ 1 - 2 * probability (levelTilt i z) := by linarith [henc.2.2.1, hP_half]
    have hq1 : 0 ≤ 1 - 2 * probability ((levelTilt i z) ^ 2) := by linarith [henc.2.2.2.2.2.1, hR_half]
    have hv0 : 0 ≤ variance (probability (levelTilt i z)) := by
      have hp := probability_bounds (levelTilt i z) (by rw [levelTilt_eq_pow]; positivity)
      unfold variance; exact mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    have hu0 : 0 ≤ variance (probability ((levelTilt i z) ^ 2)) := by
      have hq := probability_bounds ((levelTilt i z) ^ 2) (by positivity)
      unfold variance; exact mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
    have hb1 : 2 * phaseCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) ≤
        (2 : ℝ) ^ i * (((2 : ℝ) ^ i) ^ 2 *
          (2 * ((row lo hi i).V : ℝ) * (1 - 2 * ((row lo hi i).p : ℝ)) / (den1 a (row lo hi i) : ℝ))) *
          theta ^ 3 / 6 := by
      unfold phaseCost
      have hnum : variance (probability (levelTilt i z)) * (1 - 2 * probability (levelTilt i z)) ≤
          ((row lo hi i).V : ℝ) * (1 - 2 * ((row lo hi i).p : ℝ)) :=
        mul_le_mul henc.2.2.2.2.2.2.2.1 (by linarith [henc.2.1]) hp1 (hv0.trans henc.2.2.2.2.2.2.2.1)
      have hV0_r : 0 ≤ ((row lo hi i).V : ℝ) := by exact_mod_cast (rowGood_unpack (hgood_i i hi9')).2.2.2.2.2.2.2.2.2.1
      have hp_le_r : ((row lo hi i).p : ℝ) ≤ 1 / 2 := by linarith [Rat.cast_le (K := ℝ).mpr (rowGood_unpack (hgood_i i hi9')).2.1, hP_half]
      have hdiv := div_le_div₀ (mul_nonneg hV0_r (by linarith)) hnum hd1 hden1
      have hmul := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ i * theta) ^ 3 / 6 by positivity)
      linarith [show 2 * (variance (probability (levelTilt i z)) * (1 - 2 * probability (levelTilt i z)) *
        ((2 : ℝ) ^ i * theta) ^ 3 / (6 * denominator (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta))) =
        2 * ((2 : ℝ) ^ i * theta) ^ 3 / 6 *
          (variance (probability (levelTilt i z)) * (1 - 2 * probability (levelTilt i z)) /
            denominator (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta)) by ring,
        show 2 * ((2 : ℝ) ^ i * theta) ^ 3 / 6 *
          (((row lo hi i).V : ℝ) * (1 - 2 * ((row lo hi i).p : ℝ)) / (den1 a (row lo hi i) : ℝ)) =
        (2 : ℝ) ^ i * (((2 : ℝ) ^ i) ^ 2 *
          (2 * ((row lo hi i).V : ℝ) * (1 - 2 * ((row lo hi i).p : ℝ)) / (den1 a (row lo hi i) : ℝ))) *
          theta ^ 3 / 6 by ring]
    have hb2 : phaseCost (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta)) ≤
        (2 : ℝ) ^ i * (((2 : ℝ) ^ i) ^ 2 *
          (8 * ((row lo hi i).U : ℝ) * (1 - 2 * ((row lo hi i).q : ℝ)) / (den2 a (row lo hi i) : ℝ))) *
          theta ^ 3 / 6 := by
      unfold phaseCost
      have hnum : variance (probability ((levelTilt i z) ^ 2)) * (1 - 2 * probability ((levelTilt i z) ^ 2)) ≤
          ((row lo hi i).U : ℝ) * (1 - 2 * ((row lo hi i).q : ℝ)) :=
        mul_le_mul henc.2.2.2.2.2.2.2.2.2.1 (by linarith [henc.2.2.2.2.1]) hq1
          (hu0.trans henc.2.2.2.2.2.2.2.2.2.1)
      have hU0_r : 0 ≤ ((row lo hi i).U : ℝ) := by exact_mod_cast (rowGood_unpack (hgood_i i hi9')).2.2.2.2.2.2.2.2.2.2.1
      have hq_le_r : ((row lo hi i).q : ℝ) ≤ 1 / 2 := by linarith [Rat.cast_le (K := ℝ).mpr (rowGood_unpack (hgood_i i hi9')).2.2.2.2.1, hR_half]
      have hdiv := div_le_div₀ (mul_nonneg hU0_r (by linarith)) hnum hd2 (by simpa [mul_assoc] using hden2)
      have hmul := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ (2 * ((2 : ℝ) ^ i * theta)) ^ 3 / 6 by positivity)
      linarith [show variance (probability ((levelTilt i z) ^ 2)) * (1 - 2 * probability ((levelTilt i z) ^ 2)) *
        (2 * ((2 : ℝ) ^ i * theta)) ^ 3 / (6 * denominator (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta))) =
        (2 * ((2 : ℝ) ^ i * theta)) ^ 3 / 6 *
          (variance (probability ((levelTilt i z) ^ 2)) * (1 - 2 * probability ((levelTilt i z) ^ 2)) /
            denominator (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta))) by ring,
        show (2 * ((2 : ℝ) ^ i * theta)) ^ 3 / 6 *
          (((row lo hi i).U : ℝ) * (1 - 2 * ((row lo hi i).q : ℝ)) / (den2 a (row lo hi i) : ℝ)) =
        (2 : ℝ) ^ i * (((2 : ℝ) ^ i) ^ 2 *
          (8 * ((row lo hi i).U : ℝ) * (1 - 2 * ((row lo hi i).q : ℝ)) / (den2 a (row lo hi i) : ℝ))) *
          theta ^ 3 / 6 by ring]
    have hup := le_up_real (((row lo hi i).w : ℚ) ^ 2 *
      max (2 * (row lo hi i).V * (1 - 2 * (row lo hi i).p) / den1 a (row lo hi i))
          (8 * (row lo hi i).U * (1 - 2 * (row lo hi i).q) / den2 a (row lo hi i)))
    push_cast at hup
    rw [henc.1] at hup
    have hmax : max (2 * phaseCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta))
        (phaseCost (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta))) ≤
        (2 : ℝ) ^ i * (up (((row lo hi i).w : ℚ) ^ 2 *
          max (2 * (row lo hi i).V * (1 - 2 * (row lo hi i).p) / den1 a (row lo hi i))
              (8 * (row lo hi i).U * (1 - 2 * (row lo hi i).q) / den2 a (row lo hi i))) : ℝ) *
          theta ^ 3 / 6 := by
      apply max_le
      · refine hb1.trans ?_
        have h1 : ((2 : ℝ) ^ i) ^ 2 * (2 * ((row lo hi i).V : ℝ) * (1 - 2 * ((row lo hi i).p : ℝ)) /
            (den1 a (row lo hi i) : ℝ)) ≤
            (up (((row lo hi i).w : ℚ) ^ 2 *
              max (2 * (row lo hi i).V * (1 - 2 * (row lo hi i).p) / den1 a (row lo hi i))
                  (8 * (row lo hi i).U * (1 - 2 * (row lo hi i).q) / den2 a (row lo hi i))) : ℝ) :=
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hup
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity))
          (by norm_num)
      · refine hb2.trans ?_
        have h1 : ((2 : ℝ) ^ i) ^ 2 * (8 * ((row lo hi i).U : ℝ) * (1 - 2 * ((row lo hi i).q : ℝ)) /
            (den2 a (row lo hi i) : ℝ)) ≤
            (up (((row lo hi i).w : ℚ) ^ 2 *
              max (2 * (row lo hi i).V * (1 - 2 * (row lo hi i).p) / den1 a (row lo hi i))
                  (8 * (row lo hi i).U * (1 - 2 * (row lo hi i).q) / den2 a (row lo hi i))) : ℝ) :=
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hup
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity))
          (by norm_num)
    have hli := hlevel i (lt_of_lt_of_le hi9' hd)
    have hcap := levelRow_mul_le i m
    have hmul := mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg (levelRow i m))
    have hup0 : (0 : ℝ) ≤ (up (((row lo hi i).w : ℚ) ^ 2 *
        max (2 * (row lo hi i).V * (1 - 2 * (row lo hi i).p) / den1 a (row lo hi i))
            (8 * (row lo hi i).U * (1 - 2 * (row lo hi i).q) / den2 a (row lo hi i))) : ℝ) := by
      have h1 : 0 ≤ ((2 : ℝ) ^ i) ^ 2 *
          (2 * ((row lo hi i).V : ℝ) * (1 - 2 * ((row lo hi i).p : ℝ)) / (den1 a (row lo hi i) : ℝ)) := by
        have hV0 : 0 ≤ ((row lo hi i).V : ℝ) := by
          exact_mod_cast (rowGood_unpack (hgood_i i hi9')).2.2.2.2.2.2.2.2.2.1
        have hp_le : ((row lo hi i).p : ℝ) ≤ 1 / 2 := by
          linarith [show ((row lo hi i).p : ℝ) ≤ ((row lo hi i).P : ℝ) by
            exact_mod_cast (rowGood_unpack (hgood_i i hi9')).2.1, hP_half]
        have : 0 ≤ 1 - 2 * ((row lo hi i).p : ℝ) := by linarith
        positivity
      exact h1.trans ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hup)
    have hcap_mul := mul_le_mul_of_nonneg_right hcap (show 0 ≤ (up (((row lo hi i).w : ℚ) ^ 2 *
      max (2 * (row lo hi i).V * (1 - 2 * (row lo hi i).p) / den1 a (row lo hi i))
          (8 * (row lo hi i).U * (1 - 2 * (row lo hi i).q) / den2 a (row lo hi i))) : ℝ) * theta ^ 3 / 6 by positivity)
    linarith [hli, hmul, hcap_mul]
  have htail : ∑ i ∈ range (d + 1) \ range 9,
        (((2 * (levelRow i m - l i) : ℕ) : ℝ) *
            phaseCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) +
          (l i : ℝ) *
            phaseCost (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta))) ≤
      (m : ℝ) * (pad : ℝ) * theta ^ 3 / 6 := by
    have hle : ∑ i ∈ range (d + 1) \ range 9,
          (((2 * (levelRow i m - l i) : ℕ) : ℝ) *
              phaseCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) +
            (l i : ℝ) *
              phaseCost (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta))) ≤
        289 * 8 * (m : ℝ) * theta ^ 3 / 6 *
          ∑ i ∈ range (d + 1) \ range 9, ((2 : ℝ) ^ i) ^ 3 * z ^ (2 ^ i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i < d + 1 := mem_range.mp (mem_sdiff.mp hi).1
      have hcap := levelRow_mul_le i m
      have ht0 : 0 ≤ levelTilt i z := by rw [levelTilt_eq_pow]; positivity
      have ht_le : levelTilt i z ≤ 8 / 9 := by
        rw [levelTilt_eq_pow]
        exact (pow_le_pow_of_le_one hz0.le (hz1.trans (by norm_num)) (Nat.one_le_two_pow)).trans (by simpa using hz1)
      have hpc1 := probability_cap (levelTilt i z) ht0 ht_le
      have hpc2 := probability_cap ((levelTilt i z) ^ 2) (sq_nonneg _) (child_tilt _ ht0 ht_le)
      have hden1 := denominator_ge_inv289 _ ((2 : ℝ) ^ i * theta) hpc1.1 hpc1.2
      have hden2 := denominator_ge_inv289 _ (2 * ((2 : ℝ) ^ i * theta)) hpc2.1 hpc2.2
      have hv1 : variance (probability (levelTilt i z)) ≤ z ^ (2 ^ i) := by
        rw [variance_probability _ ht0, levelTilt_eq_pow]
        exact DeterministicModerateSource.unitV_le (by positivity)
      have hv2 : variance (probability ((levelTilt i z) ^ 2)) ≤ z ^ (2 ^ i) := by
        rw [variance_probability _ (sq_nonneg _), levelTilt_eq_pow]
        exact (DeterministicModerateSource.unitV_le (by positivity)).trans
          (by nlinarith [pow_le_one₀ hz0.le (hz1.trans (by norm_num)) (n := 2 ^ i),
            show (0 : ℝ) ≤ z ^ (2 ^ i) by positivity])
      have hpc1_le : 1 - 2 * probability (levelTilt i z) ≤ 1 := by linarith [hpc1.1]
      have hpc2_le : 1 - 2 * probability ((levelTilt i z) ^ 2) ≤ 1 := by linarith [hpc2.1]
      have hpc1_0 : 0 ≤ 1 - 2 * probability (levelTilt i z) := by linarith [hpc1.2]
      have hpc2_0 : 0 ≤ 1 - 2 * probability ((levelTilt i z) ^ 2) := by linarith [hpc2.2]
      have hv1_0 : 0 ≤ variance (probability (levelTilt i z)) := (variance_cap _ hpc1.1 hpc1.2).1
      have hv2_0 : 0 ≤ variance (probability ((levelTilt i z) ^ 2)) := (variance_cap _ hpc2.1 hpc2.2).1
      have hd1pos : 0 < denominator (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) :=
        lt_of_lt_of_le (by norm_num) hden1
      have hd2pos : 0 < denominator (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta)) :=
        lt_of_lt_of_le (by norm_num) hden2
      have hb1 : 2 * phaseCost (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) ≤
          (2 : ℝ) ^ i * (289 * 8 * (((2 : ℝ) ^ i) ^ 3 * z ^ (2 ^ i))) * theta ^ 3 / 6 := by
        unfold phaseCost
        have hnum : variance (probability (levelTilt i z)) * (1 - 2 * probability (levelTilt i z)) ≤ z ^ (2 ^ i) := by
          calc _ ≤ z ^ (2 ^ i) * 1 := mul_le_mul hv1 hpc1_le hpc1_0 (by positivity)
          _ = z ^ (2 ^ i) := mul_one _
        have hdiv : variance (probability (levelTilt i z)) * (1 - 2 * probability (levelTilt i z)) /
            denominator (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta) ≤ 289 * z ^ (2 ^ i) := by
          rw [div_le_iff₀ hd1pos]
          have := mul_le_mul_of_nonneg_left hden1 (show (0 : ℝ) ≤ 289 * z ^ (2 ^ i) by positivity)
          linarith
        have hpow : ((2 : ℝ) ^ i) ^ 3 ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ i) ^ 3 := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
          nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ i) ^ 3 by positivity]
        have h1 := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ i * theta) ^ 3 / 6 by positivity)
        have h2 : 2 * ((2 : ℝ) ^ i * theta) ^ 3 / 6 * (289 * z ^ (2 ^ i)) ≤
            (2 : ℝ) ^ i * (289 * 8 * (((2 : ℝ) ^ i) ^ 3 * z ^ (2 ^ i))) * theta ^ 3 / 6 := by
          have := mul_le_mul_of_nonneg_right hpow (show (0 : ℝ) ≤ 289 * z ^ (2 ^ i) * theta ^ 3 / 6 by positivity)
          linarith [show 2 * ((2 : ℝ) ^ i * theta) ^ 3 / 6 * (289 * z ^ (2 ^ i)) =
            2 * (((2 : ℝ) ^ i) ^ 3 * (289 * z ^ (2 ^ i) * theta ^ 3 / 6)) by ring,
            show (2 : ℝ) ^ i * (289 * 8 * (((2 : ℝ) ^ i) ^ 3 * z ^ (2 ^ i))) * theta ^ 3 / 6 =
            8 * ((2 : ℝ) ^ i * ((2 : ℝ) ^ i) ^ 3 * (289 * z ^ (2 ^ i) * theta ^ 3 / 6)) by ring,
            show (0 : ℝ) ≤ ((2 : ℝ) ^ i) ^ 3 * (289 * z ^ (2 ^ i) * theta ^ 3 / 6) by positivity]
        linarith [h1, h2, show 2 * (variance (probability (levelTilt i z)) * (1 - 2 * probability (levelTilt i z)) *
          ((2 : ℝ) ^ i * theta) ^ 3 / (6 * denominator (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta))) =
          2 * ((2 : ℝ) ^ i * theta) ^ 3 / 6 *
            (variance (probability (levelTilt i z)) * (1 - 2 * probability (levelTilt i z)) /
              denominator (probability (levelTilt i z)) ((2 : ℝ) ^ i * theta)) by ring]
      have hb2 : phaseCost (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta)) ≤
          (2 : ℝ) ^ i * (289 * 8 * (((2 : ℝ) ^ i) ^ 3 * z ^ (2 ^ i))) * theta ^ 3 / 6 := by
        unfold phaseCost
        have hnum : variance (probability ((levelTilt i z) ^ 2)) * (1 - 2 * probability ((levelTilt i z) ^ 2)) ≤ z ^ (2 ^ i) := by
          calc _ ≤ z ^ (2 ^ i) * 1 := mul_le_mul hv2 hpc2_le hpc2_0 (by positivity)
          _ = z ^ (2 ^ i) := mul_one _
        have hdiv : variance (probability ((levelTilt i z) ^ 2)) * (1 - 2 * probability ((levelTilt i z) ^ 2)) /
            denominator (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta)) ≤ 289 * z ^ (2 ^ i) := by
          rw [div_le_iff₀ hd2pos]
          have := mul_le_mul_of_nonneg_left hden2 (show (0 : ℝ) ≤ 289 * z ^ (2 ^ i) by positivity)
          linarith
        have hpow : ((2 : ℝ) ^ i) ^ 3 ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ i) ^ 3 := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
          nlinarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ i) ^ 3 by positivity]
        have h1 := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ (2 * ((2 : ℝ) ^ i * theta)) ^ 3 / 6 by positivity)
        have h2 : (2 * ((2 : ℝ) ^ i * theta)) ^ 3 / 6 * (289 * z ^ (2 ^ i)) ≤
            (2 : ℝ) ^ i * (289 * 8 * (((2 : ℝ) ^ i) ^ 3 * z ^ (2 ^ i))) * theta ^ 3 / 6 := by
          have := mul_le_mul_of_nonneg_right hpow (show (0 : ℝ) ≤ 8 * 289 * z ^ (2 ^ i) * theta ^ 3 / 6 by positivity)
          linarith [show (2 * ((2 : ℝ) ^ i * theta)) ^ 3 / 6 * (289 * z ^ (2 ^ i)) =
            ((2 : ℝ) ^ i) ^ 3 * (8 * 289 * z ^ (2 ^ i) * theta ^ 3 / 6) by ring,
            show (2 : ℝ) ^ i * (289 * 8 * (((2 : ℝ) ^ i) ^ 3 * z ^ (2 ^ i))) * theta ^ 3 / 6 =
            (2 : ℝ) ^ i * ((2 : ℝ) ^ i) ^ 3 * (8 * 289 * z ^ (2 ^ i) * theta ^ 3 / 6) by ring]
        linarith [h1, h2, show variance (probability ((levelTilt i z) ^ 2)) * (1 - 2 * probability ((levelTilt i z) ^ 2)) *
          (2 * ((2 : ℝ) ^ i * theta)) ^ 3 / (6 * denominator (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta))) =
          (2 * ((2 : ℝ) ^ i * theta)) ^ 3 / 6 *
            (variance (probability ((levelTilt i z) ^ 2)) * (1 - 2 * probability ((levelTilt i z) ^ 2)) /
              denominator (probability ((levelTilt i z) ^ 2)) (2 * ((2 : ℝ) ^ i * theta))) by ring]
      have hli := hlevel i hi'
      have hmax := max_le hb1 hb2
      have hmul := mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg (levelRow i m))
      have hcap_mul := mul_le_mul_of_nonneg_right hcap
        (show (0 : ℝ) ≤ (289 * 8 * (((2 : ℝ) ^ i) ^ 3 * z ^ (2 ^ i))) * theta ^ 3 / 6 by positivity)
      linarith
    have hcube := sum_high_stride_cube_le (d + 1) z hz0.le hz1
    calc
      _ ≤ 289 * 8 * (m : ℝ) * theta ^ 3 / 6 * ((1 : ℝ) / 10 ^ 16) :=
        hle.trans (mul_le_mul_of_nonneg_left hcube (by positivity))
      _ ≤ (m : ℝ) * (pad : ℝ) * theta ^ 3 / 6 := by
        have hp : (289 * 8 : ℝ) * ((1 : ℝ) / 10 ^ 16) ≤ (pad : ℝ) := by norm_num [pad]
        have := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ (m : ℝ) * theta ^ 3 / 6 by positivity)
        linarith
  have htot := add_le_add hhead htail
  have hcast : (m : ℝ) * ((pad + sumQ ((rows lo hi).map (fun r =>
      up ((r.w : ℚ) ^ 2 * max (2 * r.V * (1 - 2 * r.p) / den1 a r)
        (8 * r.U * (1 - 2 * r.q) / den2 a r)))) : ℚ) : ℝ) * theta ^ 3 / 6 =
      (m : ℝ) * (∑ i ∈ range 9, (up (((row lo hi i).w : ℚ) ^ 2 *
        max (2 * (row lo hi i).V * (1 - 2 * (row lo hi i).p) / den1 a (row lo hi i))
            (8 * (row lo hi i).U * (1 - 2 * (row lo hi i).q) / den2 a (row lo hi i))) : ℝ)) * theta ^ 3 / 6 +
      (m : ℝ) * (pad : ℝ) * theta ^ 3 / 6 := by
    rw [Rat.cast_add, hsum_q]; ring
  rw [hcast]
  exact htot

lemma rawReserve_le_reserve (lo hi a : ℚ) (M : ℕ)
    (hM : 2048 ≤ M) (hlo : (0 : ℝ) < (lo : ℝ)) (hlo1 : (lo : ℝ) ≤ (hi : ℝ)) (hhi : (hi : ℝ) ≤ 1)
    (hgood : (rows lo hi).all rowGood = true) :
    (rawReserve M a (rows lo hi) : ℝ) ≤
      DeterministicModerateSource.reserve M (lo : ℝ) (a : ℝ) := by
  have hgood_i : ∀ i < 9, rowGood (row lo hi i) = true := fun i hi9 =>
    List.all_eq_true.mp hgood _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi9, rfl⟩)
  unfold rawReserve rows DeterministicModerateSource.reserve
  rw [List.map_map, sumQ_map_range_real]
  apply Finset.sum_le_sum
  intro i hi9
  have hi9' := mem_range.mp hi9
  have henc := row_enclosure lo hi (lo : ℝ) i hlo le_rfl hlo1 hhi (hgood_i i hi9')
  simp only [Function.comp_apply]
  unfold DeterministicModerateSource.localReserve DeterministicModerateSource.strideR
  dsimp only
  have hw : ((row lo hi i).w : ℝ) = (2 : ℝ) ^ i := henc.1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1M : 0 ≤ 1 - (2 : ℝ) ^ i / (M : ℝ) := by
    have h2i : (2 : ℝ) ^ i ≤ 256 := by
      calc (2 : ℝ) ^ i ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 256 := by norm_num
    have hM' : (2048 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    rw [sub_nonneg, div_le_one hMpos]; linarith
  split_ifs with h1 h2 h2
  · -- both ≤ 2
    push_cast
    rw [hw, max_eq_right h1M]
    have hv : ((row lo hi i).v : ℝ) ≤ DeterministicModerateSource.unitV ((lo : ℝ) ^ (2 ^ i)) := by
      have h := henc.2.2.2.2.2.2.1
      rw [levelTilt_eq_pow, variance_probability _ (by positivity)] at h
      exact h
    have hu : ((row lo hi i).u : ℝ) ≤ DeterministicModerateSource.unitV (((lo : ℝ) ^ (2 ^ i)) ^ 2) := by
      have h := henc.2.2.2.2.2.2.2.2.1
      rw [levelTilt_eq_pow, variance_probability _ (by positivity)] at h
      exact h
    have hmin : min (2 * ((row lo hi i).v : ℝ) * (1 - ((a : ℝ) * (2 : ℝ) ^ i / 2) ^ 2 / 6) ^ 2)
          (4 * ((row lo hi i).u : ℝ) * (1 - ((a : ℝ) * (2 : ℝ) ^ i) ^ 2 / 6) ^ 2) ≤
        min (2 * DeterministicModerateSource.unitV ((lo : ℝ) ^ (2 ^ i)) *
            (1 - ((a : ℝ) * (2 : ℝ) ^ i / 2) ^ 2 / 6) ^ 2)
          (4 * DeterministicModerateSource.unitV (((lo : ℝ) ^ (2 ^ i)) ^ 2) *
            (1 - ((a : ℝ) * (2 : ℝ) ^ i) ^ 2 / 6) ^ 2) := by
      apply min_le_min
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hmin (show (0 : ℝ) ≤ (2 : ℝ) ^ i / 2 * (1 - (2 : ℝ) ^ i / (M : ℝ)) by positivity)
    linarith
  · -- h1 holds, h2 fails: impossible since a * w = w * a
    exfalso
    apply h2
    have h1R : (a : ℝ) * ((row lo hi i).w : ℝ) ≤ 2 := by exact_mod_cast h1
    rw [hw] at h1R
    linarith
  · -- h1 fails, h2 holds: 0 ≤ localReserve
    push_cast
    have hv0 : 0 ≤ DeterministicModerateSource.unitV ((lo : ℝ) ^ (2 ^ i)) :=
      DeterministicModerateSource.unitV_nonneg (by positivity)
    have hu0 : 0 ≤ DeterministicModerateSource.unitV (((lo : ℝ) ^ (2 ^ i)) ^ 2) :=
      DeterministicModerateSource.unitV_nonneg (by positivity)
    exact mul_nonneg (by positivity) (le_min (by positivity) (by positivity))
  · simp

lemma poleCost_le_M_mul_E (hi : ℚ) (M : ℕ) (z : ℝ)
    (hM : 0 < M) (hz : 0 ≤ z) (hzh : z ≤ (hi : ℝ)) (hhi : (hi : ℝ) < 1) :
    DenominatorDeletion.poleCost z ≤
      (M : ℝ) * (up (2 * hi ^ 2 / ((M : ℚ) * (1 - hi ^ 2) ^ 2)) : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hhi0 : 0 ≤ (hi : ℝ) := hz.trans hzh
  have h1z : 0 < 1 - z ^ 2 := by nlinarith
  have h1h : 0 < 1 - (hi : ℝ) ^ 2 := by nlinarith
  have hzsq : z ^ 2 ≤ (hi : ℝ) ^ 2 := pow_le_pow_left₀ hz hzh 2
  have hden : (1 - (hi : ℝ) ^ 2) ^ 2 ≤ (1 - z ^ 2) ^ 2 :=
    pow_le_pow_left₀ h1h.le (by linarith) 2
  have h1 : DenominatorDeletion.poleCost z ≤ 2 * (hi : ℝ) ^ 2 / (1 - (hi : ℝ) ^ 2) ^ 2 := by
    unfold DenominatorDeletion.poleCost
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) hden
  have hup := le_up_real (2 * hi ^ 2 / ((M : ℚ) * (1 - hi ^ 2) ^ 2))
  push_cast at hup
  have h2 : 2 * (hi : ℝ) ^ 2 / (1 - (hi : ℝ) ^ 2) ^ 2 =
      (M : ℝ) * (2 * (hi : ℝ) ^ 2 / ((M : ℝ) * (1 - (hi : ℝ) ^ 2) ^ 2)) := by
    field_simp [hMpos.ne', h1h.ne']
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hup hMpos.le)

/-! ### 4. Moment budget identities and `momentBox` soundness -/

lemma slope_eq_sum (h : ℕ) (C : ℕ → ℝ) :
    SingleGeometricMoments.slope h C = ∑ j ∈ range h, C j / (2 : ℝ) ^ j := by
  induction h generalizing C with
  | zero => simp [SingleGeometricMoments.slope]
  | succ h ih =>
    rw [SingleGeometricMoments.slope, ih, Finset.sum_range_succ', Finset.sum_div]
    simp only [pow_zero, div_one, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ', div_div, mul_comm]

lemma meanBudget_eq_sum (h : ℕ) (C M : ℕ → ℝ) :
    meanBudget h C M =
      (∑ i ∈ range h, C i * (1 - 1 / (2 : ℝ) ^ i)) +
      (∑ i ∈ range h, SingleGeometricMoments.slope (h - i) (fun j => C (i + j)) * M i) := by
  induction h generalizing C M with
  | zero => simp [meanBudget]
  | succ h ih =>
    rw [meanBudget, ih]
    -- Show ∑_{i < h} C(i+1)*(1 - 1/2^i) + slope h (shift C)/2 = ∑_{i < h+1} C i * (1 - 1/2^i)
    have hinit : (∑ i ∈ range h, C (i + 1) * (1 - 1 / (2 : ℝ) ^ i)) +
        SingleGeometricMoments.slope h (fun i => C (i + 1)) / 2 =
        ∑ i ∈ range (h + 1), C i * (1 - 1 / (2 : ℝ) ^ i) := by
      rw [slope_eq_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_range_succ']
      simp only [pow_zero, div_one, sub_self, mul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ']
      ring
    have hmain : (∑ i ∈ range h, SingleGeometricMoments.slope (h - i) (fun j => C (i + 1 + j)) * M (i + 1)) +
        SingleGeometricMoments.slope (h + 1) C * M 0 =
        ∑ i ∈ range (h + 1), SingleGeometricMoments.slope (h + 1 - i) (fun j => C (i + j)) * M i := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, zero_add]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show h + 1 - (i + 1) = h - i by omega]
    have hmain' : ∑ i ∈ range h, SingleGeometricMoments.slope (h - i) (fun j => C (i + j + 1)) * M (i + 1) =
        ∑ i ∈ range h, SingleGeometricMoments.slope (h - i) (fun j => C (i + 1 + j)) * M (i + 1) := by
      apply Finset.sum_congr rfl; intro i _; congr 2; funext j; congr 1; omega
    linarith

lemma varBudget_eq_sum (h : ℕ) (C V : ℕ → ℝ) :
    varBudget h C V =
      ∑ i ∈ range h, (SingleGeometricMoments.slope (h - i) (fun j => C (i + j))) ^ 2 * V i := by
  induction h generalizing C V with
  | zero => simp [varBudget]
  | succ h ih =>
    rw [varBudget, ih, Finset.sum_range_succ']
    simp only [Nat.sub_zero, zero_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show h + 1 - (i + 1) = h - i by omega]
    congr 3; funext j; congr 1; omega

lemma momentBox_sound (r : ℚ) (cap : Option ℕ) (mb : MomentBox) (K : ℕ)
    (hbox : momentBox r cap = some mb)
    (hK : ∀ C, cap = some C → K ≤ C) :
    0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1 ∧
    capMean (fun j => (r : ℝ) ^ j) K ≤ (mb.meanHi : ℝ) ∧
    capVar (fun j => (r : ℝ) ^ j) K ≤ (mb.varHi : ℝ) ∧
    0 ≤ (mb.varHi : ℝ) := by
  unfold momentBox at hbox
  by_cases hr : 0 ≤ r ∧ r ≤ 1
  · simp only [hr, and_self, ↓reduceIte] at hbox
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
    have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr.2
    cases cap with
    | none =>
      dsimp only at hbox
      by_cases hlt : r < 1
      · simp only [hlt, ↓reduceIte] at hbox
        injection hbox with hmb
        subst hmb
        have hltR : (r : ℝ) < 1 := by exact_mod_cast hlt
        have hm := geomMean_le_ratio (r : ℝ) K hr0 hltR
        have hv := geomVar_le_ratio (r : ℝ) K hr0 hltR
        have hupm := le_up_real (r / (1 - r))
        have hupv := le_up_real (r / (1 - r) ^ 2)
        push_cast at hupm hupv
        refine ⟨hr0, hr1, hm.trans hupm, hv.trans hupv, ?_⟩
        exact (div_nonneg hr0 (sq_nonneg _)).trans hupv
      · simp only [hlt, ↓reduceIte] at hbox; simp at hbox
    | some C =>
      dsimp only at hbox
      have hK : K ≤ C := hK C rfl
      have hKC : (K : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr hK
      by_cases heq : r = 1
      · simp only [heq, ↓reduceIte] at hbox
        injection hbox with hmb
        subst hmb
        subst heq
        have hm := geomMean_le_cap (1 : ℝ) K (by norm_num) (by norm_num)
        have hv : capVar (fun j => (1 : ℝ) ^ j) K = 0 := (geom_one K).2
        have hv' : capVar (fun j => ((1 : ℚ) : ℝ) ^ j) K = 0 := by simpa using hv
        refine ⟨hr0, hr1, by simpa using hm.trans hKC, by rw [hv']; norm_num, by norm_num⟩
      · simp only [heq, ↓reduceIte] at hbox
        injection hbox with hmb
        subst hmb
        have hltR : (r : ℝ) < 1 := lt_of_le_of_ne hr1 (by exact_mod_cast heq)
        have hm1 := (geomMean_le_cap (r : ℝ) K hr0 hr1).trans hKC
        have hm2 := geomMean_le_ratio (r : ℝ) K hr0 hltR
        have hv1 : capVar (fun j => (r : ℝ) ^ j) K ≤ (C : ℝ) ^ 2 / 4 :=
          (geomVar_le_cap (r : ℝ) K hr0 hr1).trans
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hKC 2) (by norm_num))
        have hv2 := geomVar_le_ratio (r : ℝ) K hr0 hltR
        have hupm := le_up_real (min (C : ℚ) (r / (1 - r)))
        have hupv := le_up_real (min ((C : ℚ) ^ 2 / 4) (r / (1 - r) ^ 2))
        push_cast at hupm hupv
        refine ⟨hr0, hr1, (le_min hm1 hm2).trans hupm, (le_min hv1 hv2).trans hupv, ?_⟩
        exact (le_min (by positivity) (div_nonneg hr0 (sq_nonneg _))).trans hupv
  · simp only [hr, ↓reduceIte] at hbox; simp at hbox

lemma foldl_momentAt_eq (rs : List Row) (ms : List (Option MomentBox))
    (h : ℕ) (init : ℚ) (mv : ℚ × ℚ)
    (hfold : (List.range h).foldl (fun acc i => do
      let (mu, vr) ← acc
      let mb ← ms.getD i none
      let c := sumQ ((List.range (h - i)).map (fun j => (rs.getD (i + j) default).B / (2 : ℚ) ^ j))
      pure (mu + c * mb.meanHi, vr + c * c * mb.varHi)) (some (init, (0 : ℚ))) = some mv) :
    (∀ i < h, ∃ mb, ms.getD i none = some mb) ∧
    (mv.1 : ℝ) = (init : ℝ) + ∑ i ∈ range h,
      SingleGeometricMoments.slope (h - i) (fun j => ((rs.getD (i + j) default).B : ℝ)) *
        (((ms.getD i none).getD default).meanHi : ℝ) ∧
    (mv.2 : ℝ) = ∑ i ∈ range h,
      (SingleGeometricMoments.slope (h - i) (fun j => ((rs.getD (i + j) default).B : ℝ))) ^ 2 *
        (((ms.getD i none).getD default).varHi : ℝ) := by
  have hgen : ∀ n ≤ h, ∀ mv' : ℚ × ℚ,
      (List.range n).foldl (fun acc i => do
        let (mu, vr) ← acc
        let mb ← ms.getD i none
        let c := sumQ ((List.range (h - i)).map (fun j => (rs.getD (i + j) default).B / (2 : ℚ) ^ j))
        pure (mu + c * mb.meanHi, vr + c * c * mb.varHi)) (some (init, (0 : ℚ))) = some mv' →
      (∀ i < n, ∃ mb, ms.getD i none = some mb) ∧
      (mv'.1 : ℝ) = (init : ℝ) + ∑ i ∈ range n,
        SingleGeometricMoments.slope (h - i) (fun j => ((rs.getD (i + j) default).B : ℝ)) *
          (((ms.getD i none).getD default).meanHi : ℝ) ∧
      (mv'.2 : ℝ) = ∑ i ∈ range n,
        (SingleGeometricMoments.slope (h - i) (fun j => ((rs.getD (i + j) default).B : ℝ))) ^ 2 *
          (((ms.getD i none).getD default).varHi : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro _ mv' h0
      simp only [List.range_zero, List.foldl_nil, Option.some.injEq] at h0
      subst h0
      exact ⟨fun i hi => by omega, by simp, by simp⟩
    | succ n ih =>
      intro hn mv' hstep
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hstep
      set prev := (List.range n).foldl (fun acc i => do
        let (mu, vr) ← acc
        let mb ← ms.getD i none
        let c := sumQ ((List.range (h - i)).map (fun j => (rs.getD (i + j) default).B / (2 : ℚ) ^ j))
        pure (mu + c * mb.meanHi, vr + c * c * mb.varHi)) (some (init, (0 : ℚ)))
      cases hprev : prev with
      | none =>
        rw [hprev] at hstep
        simp at hstep
      | some p =>
        rw [hprev] at hstep
        cases hmb : ms.getD n none with
        | none =>
          change (ms.getD n none).bind _ = some mv' at hstep
          rw [hmb] at hstep
          simp at hstep
        | some mb =>
          change (ms.getD n none).bind _ = some mv' at hstep
          rw [hmb] at hstep
          simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hstep
          subst hstep
          obtain ⟨hall, hmu, hvr⟩ := ih (by omega) p hprev
          have hc_eq : (sumQ ((List.range (h - n)).map
              (fun j => (rs.getD (n + j) default).B / (2 : ℚ) ^ j)) : ℝ) =
              SingleGeometricMoments.slope (h - n) (fun j => ((rs.getD (n + j) default).B : ℝ)) := by
            rw [sumQ_map_range_real, slope_eq_sum]
            apply Finset.sum_congr rfl
            intro j _
            push_cast
            rfl
          refine ⟨fun i hi => ?_, ?_, ?_⟩
          · by_cases hin : i < n
            · exact hall i hin
            · have : i = n := by omega
              subst this; exact ⟨mb, hmb⟩
          · rw [Finset.sum_range_succ, ← add_assoc, ← hmu]
            simp only [hmb, Option.getD_some, Rat.cast_add, Rat.cast_mul, hc_eq]
          · rw [Finset.sum_range_succ, ← hvr]
            simp only [hmb, Option.getD_some, Rat.cast_add, Rat.cast_mul, hc_eq, sq]
  exact hgen h le_rfl mv hfold

/-! ### 5. Suffix and `tailPayment` soundness -/

lemma tailPayment_sound (lo hi : ℚ) (M m : ℕ) (U : Option ℕ) (z : ℝ) (i : ℕ)
    (hM : 0 < M) (hm : M ≤ m) (hU : match U with | none => True | some n => m ≤ n)
    (hlo : (0 : ℝ) < (lo : ℝ)) (hlz : (lo : ℝ) ≤ z) (hzh : z ≤ (hi : ℝ)) (hhi : (hi : ℝ) ≤ 1)
    (hgood : rowGood (row lo hi i) = true) :
    let tp := tailPayment M U (row lo hi i)
    meanWeight z i * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) ≤
      Real.sqrt (m : ℝ) * (tp.1 : ℝ) ∧
    meanWeight z i * pathExpect i m m 0 z (fun l => (l : ℝ)) ≤
      Real.sqrt (m : ℝ) * (tp.2 : ℝ) := by
  dsimp only
  have henc := row_enclosure lo hi z i hlo hlz hzh hhi hgood
  have hz0 : 0 < z := hlo.trans_le hlz
  have hz1 : z ≤ 1 := hzh.trans hhi
  have hm0 : 0 < m := lt_of_lt_of_le hM hm
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMm : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hw_pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  let r := row lo hi i
  let pi := probability (levelTilt i z)
  have hpi_pos : 0 < pi := by
    have ht : 0 < levelTilt i z := by rw [levelTilt_eq_pow]; positivity
    unfold pi probability; positivity
  have hscaled := AllTiltDisplacement.actual_scaled_lag_moments i m 0 z hz0 hz1
  -- Note SmallTilt.prob = probability
  have hprob_eq : SmallTilt.prob (levelTilt i z) = pi := rfl
  rw [hprob_eq] at hscaled
  -- Pull pi out of pathExpect
  have hE1 : pi * pathExpect i m m 0 z (fun l => (l : ℝ)) ≤ 3 / 2 := by
    have hlin := path_linear i m m 0 le_rfl z hz0.le
      (fun l => (l : ℝ)) (fun _ => 0) pi 0 0
    simp only [zero_mul, add_zero] at hlin
    linarith [hscaled.1]
  have hE2 : pi ^ 2 * pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2) ≤ 3 := by
    have hlin := path_linear i m m 0 le_rfl z hz0.le
      (fun l => (l : ℝ) ^ 2) (fun _ => 0) (pi ^ 2) 0 0
    simp only [zero_mul, add_zero] at hlin
    have heq : (fun l : ℕ => (pi * (l : ℝ)) ^ 2) = (fun l : ℕ => pi ^ 2 * (l : ℝ) ^ 2) := by
      funext l; ring
    rw [heq] at hscaled
    linarith [hscaled.2]
  have hE2_nonneg : 0 ≤ pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2) := by
    have h := path_mono i m m 0 le_rfl z hz0.le
      (fun _ => (0 : ℝ)) (fun l => (l : ℝ) ^ 2) (fun l _ => sq_nonneg _)
    rw [AllTiltDisplacement.path_const' i m 0 z hz0.le] at h
    exact h
  have hE1_nonneg : 0 ≤ pathExpect i m m 0 z (fun l => (l : ℝ)) := by
    have h := path_mono i m m 0 le_rfl z hz0.le
      (fun _ => (0 : ℝ)) (fun l => (l : ℝ)) (fun l _ => Nat.cast_nonneg _)
    rw [AllTiltDisplacement.path_const' i m 0 z hz0.le] at h
    exact h
  -- Root bound: E[(pi * l)^2] ≤ (3/2) * pi * m / 2^i
  have hE2_root : pi ^ 2 * pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2) ≤
      (3 / 2 : ℝ) * pi * (m : ℝ) / (2 : ℝ) ^ i := by
    have hmono : pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2) ≤
        ((m : ℝ) / (2 : ℝ) ^ i) * pathExpect i m m 0 z (fun l => (l : ℝ)) := by
      have h1 := path_mono i m m 0 le_rfl z hz0.le
        (fun l => (l : ℝ) ^ 2) (fun l => ((m : ℝ) / (2 : ℝ) ^ i) * (l : ℝ)) (fun l hl => by
          have hlR : (l : ℝ) ≤ (levelRow i m : ℝ) := Nat.cast_le.mpr hl
          have hcap : (levelRow i m : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ i :=
            (le_div_iff₀ hw_pos).mpr (levelRow_mul_le i m)
          have hlM : (l : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ i := hlR.trans hcap
          nlinarith [Nat.cast_nonneg (α := ℝ) l])
      have hlin := path_linear i m m 0 le_rfl z hz0.le
        (fun l => (l : ℝ)) (fun _ => 0) ((m : ℝ) / (2 : ℝ) ^ i) 0 0
      simp only [zero_mul, add_zero] at hlin
      linarith
    have hmul := mul_le_mul_of_nonneg_left hmono (sq_nonneg pi)
    have h2 := mul_le_mul_of_nonneg_left hE1 (show (0 : ℝ) ≤ pi * ((m : ℝ) / (2 : ℝ) ^ i) by positivity)
    linarith [show pi ^ 2 * ((m : ℝ) / (2 : ℝ) ^ i * pathExpect i m m 0 z (fun l => (l : ℝ))) =
      pi * ((m : ℝ) / (2 : ℝ) ^ i) * (pi * pathExpect i m m 0 z (fun l => (l : ℝ))) by ring,
      show pi * ((m : ℝ) / (2 : ℝ) ^ i) * (3 / 2 : ℝ) = (3 / 2 : ℝ) * pi * (m : ℝ) / (2 : ℝ) ^ i by ring]
  -- Also Cauchy-Schwarz: E[l] ≤ √(E[l^2])
  have hCS : pathExpect i m m 0 z (fun l => (l : ℝ)) ≤
      Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) := by
    let μ := pathExpect i m m 0 z (fun l => (l : ℝ))
    have hnn : 0 ≤ pathExpect i m m 0 z (fun l => ((l : ℝ) - μ) ^ 2) := by
      have h := path_mono i m m 0 le_rfl z hz0.le
        (fun _ => (0 : ℝ)) (fun l => ((l : ℝ) - μ) ^ 2) (fun l _ => sq_nonneg _)
      rw [AllTiltDisplacement.path_const' i m 0 z hz0.le] at h
      exact h
    have hexp : (fun l : ℕ => ((l : ℝ) - μ) ^ 2) =
        (fun l : ℕ => 1 * (l : ℝ) ^ 2 + (-2 * μ) * (l : ℝ) + μ ^ 2) := by
      funext l; ring
    rw [hexp, path_linear i m m 0 le_rfl z hz0.le] at hnn
    have hsq : μ ^ 2 ≤ pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2) := by
      dsimp [μ] at hnn ⊢; linarith
    rw [← Real.sqrt_sq hE1_nonneg]
    exact Real.sqrt_le_sqrt hsq
  -- Weight / pi ≤ c
  let cQ : ℚ := if r.p = 0 then 2 * (r.w : ℚ) else min (2 * (r.w : ℚ)) (r.B / r.p)
  have hc_bound : meanWeight z i / pi ≤ (cQ : ℝ) := by
    have h1 : meanWeight z i / pi ≤ 2 * (2 : ℝ) ^ i := by
      rw [div_le_iff₀ hpi_pos]
      unfold meanWeight
      have hq0 : 0 ≤ probability ((levelTilt i z) ^ 2) :=
        (probability_bounds _ (sq_nonneg _)).1
      nlinarith
    dsimp [cQ]
    split_ifs with hp0
    · push_cast; rw [henc.1]; exact h1
    · push_cast; rw [henc.1]
      apply le_min h1
      have hrp_pos : (0 : ℝ) < (r.p : ℝ) := by
        have hnn : (0 : ℚ) ≤ r.p := (rowGood_unpack hgood).1
        exact_mod_cast lt_of_le_of_ne hnn (Ne.symm hp0)
      have hB0 : 0 ≤ (r.B : ℝ) := by
        exact_mod_cast (rowGood_unpack hgood).2.2.2.2.2.2.1
      exact (div_le_div₀ hB0 henc.2.2.2.2.2.2.2.2.2.2.1 hrp_pos henc.2.1)
  have hc0 : (0 : ℝ) ≤ (cQ : ℝ) :=
    (div_nonneg (meanWeight_nonneg z i hz0 hz1) hpi_pos.le).trans hc_bound
  -- Root factor
  let rootQ : ℚ := su ((3 / 2 : ℚ) * r.pu / (r.w : ℚ))
  have hroot_bound : pi * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) ≤
      Real.sqrt (m : ℝ) * (rootQ : ℝ) := by
    have hsq : (pi * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2))) ^ 2 ≤
        (Real.sqrt (m : ℝ) * (rootQ : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hE2_nonneg, Real.sq_sqrt hmR.le]
      have hpu : (3 / 2 : ℝ) * pi * (m : ℝ) / (2 : ℝ) ^ i ≤
          (m : ℝ) * ((3 / 2 : ℝ) * (r.pu : ℝ) / (2 : ℝ) ^ i) := by
        have h1 : pi ≤ (r.pu : ℝ) := henc.2.2.2.1
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ) / (2 : ℝ) ^ i by positivity)
        linarith [show (3 / 2 : ℝ) * pi * (m : ℝ) / (2 : ℝ) ^ i = (3 / 2 : ℝ) * (m : ℝ) / (2 : ℝ) ^ i * pi by ring,
          show (m : ℝ) * ((3 / 2 : ℝ) * (r.pu : ℝ) / (2 : ℝ) ^ i) = (3 / 2 : ℝ) * (m : ℝ) / (2 : ℝ) ^ i * (r.pu : ℝ) by ring]
      have hsu := le_su_sq ((3 / 2 : ℚ) * r.pu / (r.w : ℚ)) (by
        have hpu0 : (0 : ℚ) ≤ r.pu :=
          Rat.cast_nonneg.mp (hpi_pos.le.trans henc.2.2.2.1)
        have hw0 : (0 : ℚ) ≤ (r.w : ℚ) := Nat.cast_nonneg _
        positivity)
      push_cast at hsu
      rw [henc.1] at hsu
      exact hE2_root.trans (hpu.trans (mul_le_mul_of_nonneg_left hsu hmR.le))
    have hnn1 : 0 ≤ pi * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (m : ℝ) * (rootQ : ℝ) := mul_nonneg hsm.le (su_nonneg _)
    nlinarith [sq_nonneg (pi * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) - Real.sqrt (m : ℝ) * (rootQ : ℝ))]
  -- b bound (L2)
  have hb_bound : meanWeight z i * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) ≤
      Real.sqrt (m : ℝ) * (up (cQ * min (su (3 / (M : ℚ))) rootQ) : ℝ) := by
    have h3 : pi * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) ≤
        Real.sqrt (m : ℝ) * (su (3 / (M : ℚ)) : ℝ) := by
      have hsq : (pi * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2))) ^ 2 ≤
          (Real.sqrt (m : ℝ) * (su (3 / (M : ℚ)) : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hE2_nonneg, Real.sq_sqrt hmR.le]
        have hsu := le_su_sq (3 / (M : ℚ)) (by positivity)
        push_cast at hsu
        have h3M : (3 : ℝ) ≤ (m : ℝ) * (3 / (M : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hMR]; linarith
        exact hE2.trans (h3M.trans (mul_le_mul_of_nonneg_left hsu hmR.le))
      have hnn1 : 0 ≤ pi * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) := by positivity
      have hnn2 : 0 ≤ Real.sqrt (m : ℝ) * (su (3 / (M : ℚ)) : ℝ) := mul_nonneg hsm.le (su_nonneg _)
      nlinarith [sq_nonneg (pi * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) - Real.sqrt (m : ℝ) * (su (3 / (M : ℚ)) : ℝ))]
    have hmin : pi * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) ≤
        Real.sqrt (m : ℝ) * min (su (3 / (M : ℚ)) : ℝ) (rootQ : ℝ) := by
      rw [mul_min_of_nonneg _ _ hsm.le]
      exact le_min h3 hroot_bound
    have hup := le_up_real (cQ * min (su (3 / (M : ℚ))) rootQ)
    push_cast at hup
    calc
      meanWeight z i * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2))
        = (meanWeight z i / pi) * (pi * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2))) := by
          field_simp [hpi_pos.ne']
      _ ≤ (cQ : ℝ) * (Real.sqrt (m : ℝ) * min (su (3 / (M : ℚ)) : ℝ) (rootQ : ℝ)) :=
          mul_le_mul hc_bound hmin (by positivity) hc0
      _ = Real.sqrt (m : ℝ) * ((cQ : ℝ) * min (su (3 / (M : ℚ)) : ℝ) (rootQ : ℝ)) := by ring
      _ ≤ Real.sqrt (m : ℝ) * (up (cQ * min (su (3 / (M : ℚ))) rootQ) : ℝ) :=
          mul_le_mul_of_nonneg_left hup hsm.le
  -- a bound (L1)
  have ha_bound : meanWeight z i * pathExpect i m m 0 z (fun l => (l : ℝ)) ≤
      Real.sqrt (m : ℝ) * (up (cQ * min ((3 / 2 : ℚ) / sl M) rootQ) : ℝ) := by
    have hroot1 : pi * pathExpect i m m 0 z (fun l => (l : ℝ)) ≤ Real.sqrt (m : ℝ) * (rootQ : ℝ) :=
      (mul_le_mul_of_nonneg_left hCS hpi_pos.le).trans hroot_bound
    have h32 : pi * pathExpect i m m 0 z (fun l => (l : ℝ)) ≤
        Real.sqrt (m : ℝ) * ((3 / 2 : ℝ) / (sl M : ℝ)) := by
      by_cases hsl : (sl M : ℝ) = 0
      · -- impossible since M ≥ 1 and grid = 10^20
        have hM1 : 1 ≤ M := hM
        have hsl_pos : (0 : ℝ) < (sl M : ℝ) := by
          unfold sl
          have hnum : ((M : ℚ).num.toNat) = M := by simp
          have hden : (M : ℚ).den = 1 := by simp
          rw [hnum, hden, Nat.div_one]
          have hge : 1 ≤ Nat.sqrt (M * grid * grid) := by
            rw [Nat.le_sqrt]
            have : 1 ≤ M * grid * grid := by
              have hg : 1 ≤ grid := by norm_num [grid]
              exact Nat.one_le_iff_ne_zero.mpr (by positivity)
            simpa using this
          have : (0 : ℝ) < (Nat.sqrt (M * grid * grid) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hgR : (0 : ℝ) < (grid : ℝ) := by norm_num [grid]
          push_cast
          exact div_pos this hgR
        linarith
      · have hsl_pos : (0 : ℝ) < (sl M : ℝ) := lt_of_le_of_ne (sl_nonneg M) (Ne.symm hsl)
        have hsl_le : (sl M : ℝ) ≤ Real.sqrt (m : ℝ) :=
          (sl_le_sqrt (M : ℚ) (Nat.cast_nonneg M)).trans (Real.sqrt_le_sqrt hMm)
        have h1 : (3 / 2 : ℝ) ≤ Real.sqrt (m : ℝ) * ((3 / 2 : ℝ) / (sl M : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hsl_pos]; linarith
        exact hE1.trans h1
    have hmin : pi * pathExpect i m m 0 z (fun l => (l : ℝ)) ≤
        Real.sqrt (m : ℝ) * min ((3 / 2 : ℝ) / (sl M : ℝ)) (rootQ : ℝ) := by
      rw [mul_min_of_nonneg _ _ hsm.le]
      exact le_min h32 hroot1
    have hup := le_up_real (cQ * min ((3 / 2 : ℚ) / sl M) rootQ)
    push_cast at hup
    calc
      meanWeight z i * pathExpect i m m 0 z (fun l => (l : ℝ))
        = (meanWeight z i / pi) * (pi * pathExpect i m m 0 z (fun l => (l : ℝ))) := by
          field_simp [hpi_pos.ne']
      _ ≤ (cQ : ℝ) * (Real.sqrt (m : ℝ) * min ((3 / 2 : ℝ) / (sl M : ℝ)) (rootQ : ℝ)) :=
          mul_le_mul hc_bound hmin (by positivity) hc0
      _ = Real.sqrt (m : ℝ) * ((cQ : ℝ) * min ((3 / 2 : ℝ) / (sl M : ℝ)) (rootQ : ℝ)) := by ring
      _ ≤ Real.sqrt (m : ℝ) * (up (cQ * min ((3 / 2 : ℚ) / sl M) rootQ) : ℝ) :=
          mul_le_mul_of_nonneg_left hup hsm.le
  -- Now handle U = none vs U = some n
  unfold tailPayment
  dsimp only
  cases U with
  | none => exact ⟨hb_bound, ha_bound⟩
  | some n =>
    dsimp only at hU ⊢
    have hmn : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hU
    have hcap2 : meanWeight z i * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) ≤
        Real.sqrt (m : ℝ) * (up (r.B * su n / (r.w : ℚ)) : ℝ) := by
      have hl2 : pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2) ≤ ((m : ℝ) / (2 : ℝ) ^ i) ^ 2 := by
        have h := path_mono i m m 0 le_rfl z hz0.le
          (fun l => (l : ℝ) ^ 2) (fun _ => ((m : ℝ) / (2 : ℝ) ^ i) ^ 2) (fun l hl => by
            have hlR : (l : ℝ) ≤ (levelRow i m : ℝ) := Nat.cast_le.mpr hl
            have hcap : (levelRow i m : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ i :=
              (le_div_iff₀ hw_pos).mpr (levelRow_mul_le i m)
            exact pow_le_pow_left₀ (Nat.cast_nonneg l) (hlR.trans hcap) 2)
        rw [AllTiltDisplacement.path_const' i m 0 z hz0.le] at h
        exact h
      have hrt : Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) ≤ (m : ℝ) / (2 : ℝ) ^ i := by
        calc _ ≤ Real.sqrt (((m : ℝ) / (2 : ℝ) ^ i) ^ 2) := Real.sqrt_le_sqrt hl2
        _ = (m : ℝ) / (2 : ℝ) ^ i := Real.sqrt_sq (by positivity)
      have hsu : Real.sqrt (m : ℝ) ≤ (su n : ℝ) :=
        (Real.sqrt_le_sqrt hmn).trans (sqrt_le_su (n : ℚ) (Nat.cast_nonneg n))
      have hB0 : 0 ≤ (r.B : ℝ) := by
        exact_mod_cast (rowGood_unpack hgood).2.2.2.2.2.2.1
      have hup := le_up_real (r.B * su n / (r.w : ℚ))
      push_cast at hup
      rw [henc.1] at hup
      calc
        meanWeight z i * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2))
          ≤ (r.B : ℝ) * ((m : ℝ) / (2 : ℝ) ^ i) :=
            mul_le_mul henc.2.2.2.2.2.2.2.2.2.2.1 hrt (Real.sqrt_nonneg _) hB0
        _ = Real.sqrt (m : ℝ) * ((r.B : ℝ) * Real.sqrt (m : ℝ) / (2 : ℝ) ^ i) := by
            have hsq := Real.sq_sqrt hmR.le
            rw [sq] at hsq
            field_simp [hw_pos.ne']
            nlinarith
        _ ≤ Real.sqrt (m : ℝ) * ((r.B : ℝ) * (su n : ℝ) / (2 : ℝ) ^ i) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsu hB0) hw_pos.le) hsm.le
        _ ≤ Real.sqrt (m : ℝ) * (up (r.B * su n / (r.w : ℚ)) : ℝ) :=
            mul_le_mul_of_nonneg_left hup hsm.le
    have hcap1 : meanWeight z i * pathExpect i m m 0 z (fun l => (l : ℝ)) ≤
        Real.sqrt (m : ℝ) * (up (r.B * su n / (r.w : ℚ)) : ℝ) :=
      (mul_le_mul_of_nonneg_left hCS (meanWeight_nonneg z i hz0 hz1)).trans hcap2
    push_cast
    rw [mul_min_of_nonneg _ _ hsm.le, mul_min_of_nonneg _ _ hsm.le]
    exact ⟨le_min hb_bound hcap2, le_min ha_bound hcap1⟩

lemma suffix_tail_sound (lo hi : ℚ) (M m d h : ℕ) (U : Option ℕ) (z : ℝ)
    (hM : 0 < M) (hm : M ≤ m) (hd : 9 ≤ d + 1) (hh : h ≤ 9)
    (hU : match U with | none => True | some n => m ≤ n)
    (hlo : (0 : ℝ) < (lo : ℝ)) (hlz : (lo : ℝ) ≤ z) (hzh : z ≤ (hi : ℝ)) (hhi : (hi : ℝ) ≤ 8 / 9)
    (hgood : (rows lo hi).all rowGood = true) :
    let tail := ((rows lo hi).drop h).foldl (fun acc r =>
      let p := tailPayment M U r
      (acc.1 + p.1, acc.2 + p.2)) ((1 / 10 ^ 9 : ℚ), (1 / 10 ^ 9 : ℚ))
    Real.sqrt (jointExpect (d + 1) m m 0 z (fun l => (suffixLoss (d + 1) h z l) ^ 2)) ≤
      Real.sqrt (m : ℝ) * (tail.1 : ℝ) ∧
    jointExpect (d + 1) m m 0 z (suffixLoss (d + 1) h z) ≤
      Real.sqrt (m : ℝ) * (tail.2 : ℝ) := by
  dsimp only
  have hz0 : 0 < z := hlo.trans_le hlz
  have hz1 : z ≤ 8 / 9 := hzh.trans hhi
  have hhi1 : (hi : ℝ) ≤ 1 := hhi.trans (by norm_num)
  have hm0 : 0 < m := lt_of_lt_of_le hM hm
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hgood_i : ∀ i < 9, rowGood (row lo hi i) = true := fun i hi9 =>
    List.all_eq_true.mp hgood _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi9, rfl⟩)
  -- Express foldl over (rows lo hi).drop h as sum over i ∈ range 9 \ range h
  have hfold_pair : ∀ (xs : List Row) (a b : ℚ),
      xs.foldl (fun acc r => let p := tailPayment M U r; (acc.1 + p.1, acc.2 + p.2)) (a, b) =
        (a + (xs.map (fun r => (tailPayment M U r).1)).sum,
         b + (xs.map (fun r => (tailPayment M U r).2)).sum) := by
    intro xs
    induction xs with
    | nil => intro a b; simp
    | cons x xs ih =>
      intro a b
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ext <;> ring
  rw [hfold_pair]
  have hdrop : (rows lo hi).drop h = (List.range (9 - h)).map (fun k => row lo hi (h + k)) := by
    apply List.ext_getElem
    · simp [rows]
    · intro k hk1 hk2
      simp [rows, List.getElem_drop]
  have hsum_drop_real : ∀ (f : Row → ℚ),
      ((((rows lo hi).drop h).map f).sum : ℝ) = ∑ i ∈ range 9 \ range h, (f (row lo hi i) : ℝ) := by
    intro f
    rw [hdrop, List.map_map, ← sumQ_eq_sum, sumQ_map_range_real]
    symm
    apply Finset.sum_nbij (fun i => i - h)
    · intro i hi; simp only [mem_sdiff, mem_range] at hi ⊢; omega
    · intro i1 hi1 i2 hi2 heq; simp only [mem_coe, mem_sdiff, mem_range] at hi1 hi2; dsimp only at heq; omega
    · intro k hk
      refine ⟨h + k, ?_, by dsimp only; omega⟩
      simp only [mem_coe, mem_sdiff, mem_range] at hk ⊢; omega
    · intro i hi
      simp only [mem_sdiff, mem_range] at hi
      simp only [Function.comp_apply, show h + (i - h) = i by omega]
  -- High-stride tail (i ≥ 9) for L2 and L1
  have hhigh_L2 : ∑ i ∈ range (d + 1) \ range 9,
      meanWeight z i * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) ≤
      Real.sqrt (m : ℝ) * ((1 / 10 ^ 9 : ℚ) : ℝ) := by
    have hpt : ∀ i ∈ range (d + 1) \ range 9,
        meanWeight z i * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) ≤
        Real.sqrt (m : ℝ) * Real.sqrt (6 * (2 : ℝ) ^ i * z ^ (2 ^ i)) := by
      intro i _
      let pi := probability (levelTilt i z)
      have hpi_pos : 0 < pi := by
        have ht : 0 < levelTilt i z := by rw [levelTilt_eq_pow]; positivity
        unfold pi probability; positivity
      have hscaled := AllTiltDisplacement.actual_scaled_lag_moments i m 0 z hz0 (hz1.trans (by norm_num))
      have hE1 : pi * pathExpect i m m 0 z (fun l => (l : ℝ)) ≤ 3 / 2 := by
        have hprob_eq : SmallTilt.prob (levelTilt i z) = pi := rfl
        rw [hprob_eq] at hscaled
        have hlin := path_linear i m m 0 le_rfl z hz0.le
          (fun l => (l : ℝ)) (fun _ => 0) pi 0 0
        simp only [zero_mul, add_zero] at hlin
        linarith [hscaled.1]
      have hE2_nonneg : 0 ≤ pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2) := by
        have h := path_mono i m m 0 le_rfl z hz0.le
          (fun _ => (0 : ℝ)) (fun l => (l : ℝ) ^ 2) (fun l _ => sq_nonneg _)
        rw [AllTiltDisplacement.path_const' i m 0 z hz0.le] at h
        exact h
      have hmono : pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2) ≤
          ((m : ℝ) / (2 : ℝ) ^ i) * pathExpect i m m 0 z (fun l => (l : ℝ)) := by
        have h1 := path_mono i m m 0 le_rfl z hz0.le
          (fun l => (l : ℝ) ^ 2) (fun l => ((m : ℝ) / (2 : ℝ) ^ i) * (l : ℝ)) (fun l hl => by
            have hlR : (l : ℝ) ≤ (levelRow i m : ℝ) := Nat.cast_le.mpr hl
            have hcap : (levelRow i m : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ i :=
              (le_div_iff₀ (by positivity)).mpr (levelRow_mul_le i m)
            have hlM : (l : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ i := hlR.trans hcap
            nlinarith [Nat.cast_nonneg (α := ℝ) l])
        have hlin := path_linear i m m 0 le_rfl z hz0.le
          (fun l => (l : ℝ)) (fun _ => 0) ((m : ℝ) / (2 : ℝ) ^ i) 0 0
        simp only [zero_mul, add_zero] at hlin
        linarith
      have hE2_root : pi ^ 2 * pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2) ≤
          (3 / 2 : ℝ) * pi * (m : ℝ) / (2 : ℝ) ^ i := by
        have hmul := mul_le_mul_of_nonneg_left hmono (sq_nonneg pi)
        have h2 := mul_le_mul_of_nonneg_left hE1 (show (0 : ℝ) ≤ pi * ((m : ℝ) / (2 : ℝ) ^ i) by positivity)
        linarith [show pi ^ 2 * ((m : ℝ) / (2 : ℝ) ^ i * pathExpect i m m 0 z (fun l => (l : ℝ))) =
          pi * ((m : ℝ) / (2 : ℝ) ^ i) * (pi * pathExpect i m m 0 z (fun l => (l : ℝ))) by ring,
          show pi * ((m : ℝ) / (2 : ℝ) ^ i) * (3 / 2 : ℝ) = (3 / 2 : ℝ) * pi * (m : ℝ) / (2 : ℝ) ^ i by ring]
      have hmw : meanWeight z i ≤ 2 * (2 : ℝ) ^ i * pi := by
        unfold meanWeight
        have hq0 : 0 ≤ probability ((levelTilt i z) ^ 2) := (probability_bounds _ (sq_nonneg _)).1
        change 2 * (2 : ℝ) ^ i * (pi - probability ((levelTilt i z) ^ 2)) ≤ 2 * (2 : ℝ) ^ i * pi
        nlinarith [show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ i by positivity]
      have hpi_le : pi ≤ z ^ (2 ^ i) := by
        rw [← levelTilt_eq_pow]
        exact AllTiltDisplacement.prob_le_tilt _ (by rw [levelTilt_eq_pow]; positivity)
      have hsq : (meanWeight z i * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2))) ^ 2 ≤
          (Real.sqrt (m : ℝ) * Real.sqrt (6 * (2 : ℝ) ^ i * z ^ (2 ^ i))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hE2_nonneg, Real.sq_sqrt hmR.le, Real.sq_sqrt (by positivity)]
        calc
          meanWeight z i ^ 2 * pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)
            ≤ (2 * (2 : ℝ) ^ i * pi) ^ 2 * pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (meanWeight_nonneg z i hz0 (hz1.trans (by norm_num))) hmw 2) hE2_nonneg
          _ = 4 * ((2 : ℝ) ^ i) ^ 2 * (pi ^ 2 * pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) := by ring
          _ ≤ 4 * ((2 : ℝ) ^ i) ^ 2 * ((3 / 2 : ℝ) * pi * (m : ℝ) / (2 : ℝ) ^ i) :=
              mul_le_mul_of_nonneg_left hE2_root (by positivity)
          _ = (m : ℝ) * (6 * (2 : ℝ) ^ i * pi) := by field_simp; ring
          _ ≤ (m : ℝ) * (6 * (2 : ℝ) ^ i * z ^ (2 ^ i)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpi_le (by positivity)) hmR.le
      have hnn1 : 0 ≤ meanWeight z i * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) :=
        mul_nonneg (meanWeight_nonneg z i hz0 (hz1.trans (by norm_num))) (Real.sqrt_nonneg _)
      have hnn2 : 0 ≤ Real.sqrt (m : ℝ) * Real.sqrt (6 * (2 : ℝ) ^ i * z ^ (2 ^ i)) := by positivity
      nlinarith [sq_nonneg (meanWeight z i * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) -
        Real.sqrt (m : ℝ) * Real.sqrt (6 * (2 : ℝ) ^ i * z ^ (2 ^ i)))]
    calc
      ∑ i ∈ range (d + 1) \ range 9, meanWeight z i * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2))
        ≤ ∑ i ∈ range (d + 1) \ range 9, Real.sqrt (m : ℝ) * Real.sqrt (6 * (2 : ℝ) ^ i * z ^ (2 ^ i)) :=
          Finset.sum_le_sum hpt
      _ = Real.sqrt (m : ℝ) * ∑ i ∈ range (d + 1) \ range 9, Real.sqrt (6 * (2 : ℝ) ^ i * z ^ (2 ^ i)) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.sqrt (m : ℝ) * ((1 / 10 ^ 9 : ℚ) : ℝ) := by
          push_cast
          exact mul_le_mul_of_nonneg_left (sum_high_stride_sqrt_le (d + 1) z hz0.le hz1) hsm.le
  have hsplit_set : range (d + 1) \ range h = (range 9 \ range h) ∪ (range (d + 1) \ range 9) := by
    ext i
    simp only [mem_sdiff, mem_union, mem_range]
    omega
  have hdisj : Disjoint (range 9 \ range h) (range (d + 1) \ range 9) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [mem_sdiff, mem_range] at hi1 hi2
    omega
  constructor
  · -- L2
    have hL2 := actual_suffix_L2 (d + 1) h m z hz0 (hz1.trans (by norm_num))
    rw [hsplit_set, Finset.sum_union hdisj] at hL2
    have hmid : ∑ i ∈ range 9 \ range h,
        meanWeight z i * Real.sqrt (pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2)) ≤
        Real.sqrt (m : ℝ) * ∑ i ∈ range 9 \ range h, ((tailPayment M U (row lo hi i)).1 : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi_mem
      have hi9 : i < 9 := mem_range.mp (mem_sdiff.mp hi_mem).1
      exact (tailPayment_sound lo hi M m U z i hM hm hU hlo hlz hzh hhi1 (hgood_i i hi9)).1
    rw [Rat.cast_add, hsum_drop_real (fun r => (tailPayment M U r).1)]
    linarith [hL2, hmid, hhigh_L2]
  · -- L1
    have hL1 := actual_suffix_first (d + 1) h m z hz0.le
    rw [hsplit_set, Finset.sum_union hdisj] at hL1
    have hmid : ∑ i ∈ range 9 \ range h,
        meanWeight z i * pathExpect i m m 0 z (fun l => (l : ℝ)) ≤
        Real.sqrt (m : ℝ) * ∑ i ∈ range 9 \ range h, ((tailPayment M U (row lo hi i)).2 : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi_mem
      have hi9 : i < 9 := mem_range.mp (mem_sdiff.mp hi_mem).1
      exact (tailPayment_sound lo hi M m U z i hM hm hU hlo hlz hzh hhi1 (hgood_i i hi9)).2
    have hhigh_L1 : ∑ i ∈ range (d + 1) \ range 9,
        meanWeight z i * pathExpect i m m 0 z (fun l => (l : ℝ)) ≤
        Real.sqrt (m : ℝ) * ((1 / 10 ^ 9 : ℚ) : ℝ) := by
      refine (Finset.sum_le_sum (fun i _ => ?_)).trans hhigh_L2
      apply mul_le_mul_of_nonneg_left _ (meanWeight_nonneg z i hz0 (hz1.trans (by norm_num)))
      let μ := pathExpect i m m 0 z (fun l => (l : ℝ))
      have hE1_nonneg : 0 ≤ μ := by
        have h := path_mono i m m 0 le_rfl z hz0.le
          (fun _ => (0 : ℝ)) (fun l => (l : ℝ)) (fun l _ => Nat.cast_nonneg _)
        rw [AllTiltDisplacement.path_const' i m 0 z hz0.le] at h
        exact h
      have hnn : 0 ≤ pathExpect i m m 0 z (fun l => ((l : ℝ) - μ) ^ 2) := by
        have h := path_mono i m m 0 le_rfl z hz0.le
          (fun _ => (0 : ℝ)) (fun l => ((l : ℝ) - μ) ^ 2) (fun l _ => sq_nonneg _)
        rw [AllTiltDisplacement.path_const' i m 0 z hz0.le] at h
        exact h
      have hexp : (fun l : ℕ => ((l : ℝ) - μ) ^ 2) =
          (fun l : ℕ => 1 * (l : ℝ) ^ 2 + (-2 * μ) * (l : ℝ) + μ ^ 2) := by
        funext l; ring
      rw [hexp, path_linear i m m 0 le_rfl z hz0.le] at hnn
      have hsq : μ ^ 2 ≤ pathExpect i m m 0 z (fun l => (l : ℝ) ^ 2) := by
        dsimp [μ] at hnn ⊢; linarith
      change μ ≤ _
      rw [← Real.sqrt_sq hE1_nonneg]
      exact Real.sqrt_le_sqrt hsq
    rw [Rat.cast_add, hsum_drop_real (fun r => (tailPayment M U r).2)]
    linarith [hL1, hmid, hhigh_L1]

/-! ### 6. Full `momentAt` and `momentBudget` soundness -/

lemma sl_M_pos (M : ℕ) (hM : 0 < M) : (0 : ℝ) < (sl (M : ℚ) : ℝ) := by
  unfold sl
  have hnum : ((M : ℚ).num.toNat) = M := by simp
  have hden : (M : ℚ).den = 1 := by simp
  rw [hnum, hden, Nat.div_one]
  have hge : 1 ≤ Nat.sqrt (M * grid * grid) := by
    rw [Nat.le_sqrt]
    have hg : 1 ≤ grid := by norm_num [grid]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpos : (0 : ℝ) < (Nat.sqrt (M * grid * grid) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgR : (0 : ℝ) < (grid : ℝ) := by norm_num [grid]
  push_cast
  exact div_pos hpos hgR

lemma su_pos (x : ℚ) : (0 : ℝ) < (su x : ℝ) := by
  unfold su
  have h1 := sl_nonneg x
  have h2 : (0 : ℝ) < (1 / (grid : ℚ) : ℝ) := by norm_num [grid]
  push_cast at h2 ⊢
  linarith

lemma momentAt_sound (lo hi : ℚ) (M m d h : ℕ) (U : Option ℕ) (z S : ℝ) (qp : ℚ × ℚ)
    (hM : 0 < M) (hm : M ≤ m) (hd : 9 ≤ d + 1) (_hh : 1 ≤ h) (hh9 : h ≤ 9)
    (hU : match U with | none => True | some n => m ≤ n)
    (hlo : (0 : ℝ) < (lo : ℝ)) (hlz : (lo : ℝ) ≤ z) (hzh : z ≤ (hi : ℝ)) (hhi : (hi : ℝ) ≤ 8 / 9)
    (hS : (4 / (1 - lo) : ℚ) ≤ S)
    (hgood : (rows lo hi).all rowGood = true)
    (hmat : momentAt (rows lo hi) (comparisonMoments (rows lo hi) U) (4 / (1 - lo)) M U h = some qp) :
    jointExpect (d + 1) m m 0 z (fun l => adverse S (meanLoss (d + 1) z l)) ≤ (m : ℝ) * (qp.1 : ℝ) ∧
    jointExpect (d + 1) m m 0 z (fun l => max 0 (meanLoss (d + 1) z l - S)) ≤
      Real.sqrt (m : ℝ) * (qp.2 : ℝ) := by
  have hz0 : 0 < z := hlo.trans_le hlz
  have hz1 : z ≤ 8 / 9 := hzh.trans hhi
  have hhi1 : (hi : ℝ) ≤ 1 := hhi.trans (by norm_num)
  have hm0 : 0 < m := lt_of_lt_of_le hM hm
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hMm : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hsl_pos := sl_M_pos M hM
  have hsl_le : (sl (M : ℚ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
    (sl_le_sqrt (M : ℚ) (Nat.cast_nonneg M)).trans (Real.sqrt_le_sqrt hMm)
  have hgood_i : ∀ i < 9, rowGood (row lo hi i) = true := fun i hi9 =>
    List.all_eq_true.mp hgood _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi9, rfl⟩)
  -- Unpack momentAt
  set rs := rows lo hi
  set ms := comparisonMoments rs U
  set init := sumQ ((List.range h).map (fun i => (rs.getD i default).B * (1 - 1 / (2 : ℚ) ^ i)))
  set ffold := (List.range h).foldl (fun acc i => do
    let (mu, vr) ← acc
    let mb ← ms.getD i none
    let c := sumQ ((List.range (h - i)).map (fun j => (rs.getD (i + j) default).B / (2 : ℚ) ^ j))
    pure (mu + c * mb.meanHi, vr + c * c * mb.varHi)) (some (init, (0 : ℚ)))
  unfold momentAt at hmat
  dsimp only at hmat
  change ffold.bind _ = some qp at hmat
  cases hfold : ffold with
  | none =>
    rw [hfold] at hmat; simp at hmat
  | some mv =>
    rw [hfold] at hmat
    simp only [Option.bind_some] at hmat
    split_ifs at hmat with hcond
    · injection hmat with hqp
      subst hqp
      obtain ⟨hall_mb, hmv1, hmv2⟩ := foldl_momentAt_eq rs ms h init mv hfold
      -- Set up U_nat = U.getD m, so m ≤ U_nat
      let Unat : ℕ := U.getD m
      have hmU : m ≤ Unat := by
        cases U with
        | none => exact le_rfl
        | some n => exact hU
      let R : ℕ → ℝ := fun i => if i < 9 then ((row lo hi i).rho : ℝ) else 1
      let C : ℕ → ℝ := fun i => if i < 9 then ((row lo hi i).B : ℝ) else 0
      let Mf : ℕ → ℝ := fun i => (((ms.getD i none).getD default).meanHi : ℝ)
      let Vf : ℕ → ℝ := fun i => (((ms.getD i none).getD default).varHi : ℝ)
      have hR_bounds : ∀ i, 0 ≤ R i ∧ R i ≤ 1 := by
        intro i
        dsimp [R]
        split_ifs with hi9
        · have hg := rowGood_unpack (hgood_i i hi9)
          exact ⟨by exact_mod_cast hg.2.2.2.2.2.2.2.2.2.2.2.1,
                 by exact_mod_cast hg.2.2.2.2.2.2.2.2.2.2.2.2⟩
        · exact ⟨by norm_num, le_rfl⟩
      have hR_rho : ∀ i, rho (levelTilt i z) ≤ R i := by
        intro i
        dsimp [R]
        split_ifs with hi9
        · exact (row_enclosure lo hi z i hlo hlz hzh hhi1 (hgood_i i hi9)).2.2.2.2.2.2.2.2.2.2.2
        · unfold rho
          have ht0 : 0 ≤ levelTilt i z := by rw [levelTilt_eq_pow]; positivity
          rw [div_le_one (by positivity)]
          nlinarith
      have hC_nonneg : ∀ i, 0 ≤ C i := by
        intro i; dsimp [C]; split_ifs with hi9
        · have hg := hgood_i i hi9
          simp only [rowGood, decide_eq_true_eq] at hg
          exact_mod_cast hg.2.2.2.2.2.2.1
        · exact le_rfl
      have hw : ∀ i < h, meanWeight z i ≤ C i := by
        intro i hi_lt
        have hi9 : i < 9 := lt_of_lt_of_le hi_lt hh9
        simp only [C, hi9, ↓reduceIte]
        exact (row_enclosure lo hi z i hlo hlz hzh hhi1 (hgood_i i hi9)).2.2.2.2.2.2.2.2.2.2.1
      have hM_bound : ∀ i < h, capMean (fun j => R i ^ j) (levelRow i Unat) ≤ Mf i := by
        intro i hi_lt
        have hi9 : i < 9 := lt_of_lt_of_le hi_lt hh9
        obtain ⟨mb, hmb⟩ := hall_mb i hi_lt
        have hms_eq : ms.getD i none = momentBox (row lo hi i).rho (U.map (fun n => n / (row lo hi i).w)) := by
          have hms_len : i < ms.length := by simp [ms, comparisonMoments, rs, rows, hi9]
          rw [List.getD_eq_getElem _ _ hms_len]
          simp only [ms, comparisonMoments, List.getElem_map, List.getElem_range]
          rw [show rs.getD i default = row lo hi i from row_getD_eq lo hi i hi9]
        rw [hms_eq] at hmb
        have hcapK : ∀ C, U.map (fun n => n / (row lo hi i).w) = some C → levelRow i Unat ≤ C := by
          intro C hC
          cases U with
          | none => simp at hC
          | some n =>
            simp only [Option.map_some, Option.some.injEq] at hC
            subst hC
            simp only [Unat, Option.getD_some, levelRow_div, row]
            exact le_rfl
        have hbox := momentBox_sound (row lo hi i).rho _ mb (levelRow i Unat) hmb hcapK
        simp only [R, hi9, ↓reduceIte, Mf]
        rw [hms_eq, hmb, Option.getD_some]
        exact hbox.2.2.1
      have hV_bound : ∀ i < h, capVar (fun j => R i ^ j) (levelRow i Unat) ≤ Vf i := by
        intro i hi_lt
        have hi9 : i < 9 := lt_of_lt_of_le hi_lt hh9
        obtain ⟨mb, hmb⟩ := hall_mb i hi_lt
        have hms_eq : ms.getD i none = momentBox (row lo hi i).rho (U.map (fun n => n / (row lo hi i).w)) := by
          have hms_len : i < ms.length := by simp [ms, comparisonMoments, rs, rows, hi9]
          rw [List.getD_eq_getElem _ _ hms_len]
          simp only [ms, comparisonMoments, List.getElem_map, List.getElem_range]
          rw [show rs.getD i default = row lo hi i from row_getD_eq lo hi i hi9]
        rw [hms_eq] at hmb
        have hcapK : ∀ C, U.map (fun n => n / (row lo hi i).w) = some C → levelRow i Unat ≤ C := by
          intro C hC
          cases U with
          | none => simp at hC
          | some n =>
            simp only [Option.map_some, Option.some.injEq] at hC
            subst hC
            simp only [Unat, Option.getD_some, levelRow_div, row]
            exact le_rfl
        have hbox := momentBox_sound (row lo hi i).rho _ mb (levelRow i Unat) hmb hcapK
        simp only [R, hi9, ↓reduceIte, Vf]
        rw [hms_eq, hmb, Option.getD_some]
        exact hbox.2.2.2.1
      -- Identify meanBudget h C Mf = mv.1 and varBudget h C Vf = mv.2
      have hC_eq : ∀ i < h, ((rs.getD i default).B : ℝ) = C i := by
        intro i hi_lt
        have hi9 : i < 9 := lt_of_lt_of_le hi_lt hh9
        simp only [C, hi9, ↓reduceIte, rs, row_getD_eq lo hi i hi9]
      have hmb_eq : meanBudget h C Mf = (mv.1 : ℝ) := by
        rw [meanBudget_eq_sum, hmv1]
        have hinit_eq : (init : ℝ) = ∑ i ∈ range h, C i * (1 - 1 / (2 : ℝ) ^ i) := by
          unfold init
          rw [sumQ_map_range_real]
          apply Finset.sum_congr rfl
          intro i hi
          push_cast
          rw [hC_eq i (mem_range.mp hi)]
        rw [hinit_eq]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        rw [slope_eq_sum, slope_eq_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hij : i + j < h := by
          have := mem_range.mp hi; have := mem_range.mp hj; omega
        rw [hC_eq (i + j) hij]
      have hvb_eq : varBudget h C Vf = (mv.2 : ℝ) := by
        rw [varBudget_eq_sum, hmv2]
        apply Finset.sum_congr rfl
        intro i hi
        congr 2
        rw [slope_eq_sum, slope_eq_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hij : i + j < h := by
          have := mem_range.mp hi; have := mem_range.mp hj; omega
        rw [hC_eq (i + j) hij]
      let Slo : ℝ := ((4 / (1 - lo) : ℚ) : ℝ)
      have hSlo_nn : 0 ≤ Slo := by
        have hlo1 : (lo : ℝ) < 1 := lt_of_le_of_lt (hlz.trans hzh) (lt_of_le_of_lt hhi (by norm_num))
        dsimp [Slo]; push_cast; positivity
      have hS_nn : 0 ≤ S := hSlo_nn.trans hS
      have htail_snd := suffix_tail_sound lo hi M m d h U z hM hm hd hh9 hU hlo hlz hzh hhi hgood
      set tail := (rs.drop h).foldl (fun acc r =>
        let p := tailPayment M U r; (acc.1 + p.1, acc.2 + p.2)) ((1 / 10 ^ 9 : ℚ), (1 / 10 ^ 9 : ℚ))
      have hmv2_nn : (0 : ℝ) ≤ (mv.2 : ℝ) := by exact_mod_cast hcond.1
      constructor
      · -- adverse / m ≤ q
        have hadv := actual_adverse_phase_payment (d + 1) m z S hz0 (hz1.trans (by norm_num)) hS_nn
        have hmono_S : jointExpect (d + 1) m m 0 z (fun l => (max 0 (meanLoss (d + 1) z l - S)) ^ 2) ≤
            jointExpect (d + 1) m m 0 z (fun l => (max 0 (meanLoss (d + 1) z l - Slo)) ^ 2) := by
          apply joint_mono (d + 1) m m 0 le_rfl z hz0.le
          intro l
          exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_left hS _)) 2
        have hL2_split := actual_full_L2_split (d + 1) h m z Slo (hh9.trans hd) hz0 (hz1.trans (by norm_num))
        have hpref_sq := actual_meanLoss_prefix_sq h (d + 1) m Unat z Slo R C Mf Vf
          (hh9.trans hd) hmU hz0 hR_bounds hR_rho hC_nonneg hw hM_bound hV_bound
        rw [hmb_eq, hvb_eq] at hpref_sq
        have hsu := sqrt_le_su (mv.2 + (max 0 (mv.1 - 4 / (1 - lo))) ^ 2) (by
          have : (0 : ℚ) ≤ mv.2 := hcond.1; positivity)
        have hpref_rt : Real.sqrt (jointExpect (d + 1) m m 0 z (fun l => (max 0 (meanLoss h z l - Slo)) ^ 2)) ≤
            Real.sqrt (m : ℝ) * ((su (mv.2 + (max 0 (mv.1 - 4 / (1 - lo))) ^ 2) : ℝ) / (sl (M : ℚ) : ℝ)) := by
          have h1 : Real.sqrt (jointExpect (d + 1) m m 0 z (fun l => (max 0 (meanLoss h z l - Slo)) ^ 2)) ≤
              (su (mv.2 + (max 0 (mv.1 - 4 / (1 - lo))) ^ 2) : ℝ) := by
            refine (Real.sqrt_le_sqrt hpref_sq).trans ?_
            dsimp [Slo]
            push_cast at hsu ⊢
            exact hsu
          have h2 : (su (mv.2 + (max 0 (mv.1 - 4 / (1 - lo))) ^ 2) : ℝ) ≤
              Real.sqrt (m : ℝ) * ((su (mv.2 + (max 0 (mv.1 - 4 / (1 - lo))) ^ 2) : ℝ) / (sl (M : ℚ) : ℝ)) := by
            rw [mul_div_assoc', le_div_iff₀ hsl_pos, mul_comm (su _ : ℝ) _]
            exact mul_le_mul_of_nonneg_right hsl_le (su_nonneg _)
          exact h1.trans h2
        have hfull_rt : Real.sqrt (jointExpect (d + 1) m m 0 z (fun l => (max 0 (meanLoss (d + 1) z l - Slo)) ^ 2)) ≤
            Real.sqrt (m : ℝ) * ((su (mv.2 + (max 0 (mv.1 - 4 / (1 - lo))) ^ 2) : ℝ) / (sl (M : ℚ) : ℝ) + (tail.1 : ℝ)) := by
          linarith [hL2_split, hpref_rt, htail_snd.1]
        have hfull_nn : 0 ≤ jointExpect (d + 1) m m 0 z (fun l => (max 0 (meanLoss (d + 1) z l - Slo)) ^ 2) := by
          have h := joint_mono (d + 1) m m 0 le_rfl z hz0.le (fun _ => 0) (fun l => (max 0 (meanLoss (d + 1) z l - Slo)) ^ 2) (fun l => sq_nonneg _)
          rw [joint_const (d + 1) m m 0 le_rfl z hz0.le] at h
          exact h
        have hsq : jointExpect (d + 1) m m 0 z (fun l => (max 0 (meanLoss (d + 1) z l - Slo)) ^ 2) ≤
            (m : ℝ) * ((su (mv.2 + (max 0 (mv.1 - 4 / (1 - lo))) ^ 2) : ℝ) / (sl (M : ℚ) : ℝ) + (tail.1 : ℝ)) ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfull_rt 2
          rw [Real.sq_sqrt hfull_nn, mul_pow, Real.sq_sqrt hmR.le] at this
          exact this
        have hup := le_up_real ((su (mv.2 + (max 0 (mv.1 - 4 / (1 - lo))) ^ 2) / sl (M : ℚ) + tail.1) ^ 2)
        push_cast at hup
        exact hadv.trans (hmono_S.trans (hsq.trans (mul_le_mul_of_nonneg_left hup hmR.le)))
      · -- max 0 (D - S) / √m ≤ p
        have hmono_S : jointExpect (d + 1) m m 0 z (fun l => max 0 (meanLoss (d + 1) z l - S)) ≤
            jointExpect (d + 1) m m 0 z (fun l => max 0 (meanLoss (d + 1) z l - Slo)) := by
          apply joint_mono (d + 1) m m 0 le_rfl z hz0.le
          intro l
          exact max_le_max le_rfl (sub_le_sub_left hS _)
        have hL1_split := actual_full_first_split (d + 1) h m z Slo (hh9.trans hd) hz0 (hz1.trans (by norm_num))
        let tQ : ℚ := su (mv.2 + (mv.1 - 4 / (1 - lo)) ^ 2)
        have ht_pos : (0 : ℝ) < (tQ : ℝ) := su_pos _
        have hguard : varBudget h C Vf + (meanBudget h C Mf - Slo) ^ 2 ≤ (tQ : ℝ) ^ 2 := by
          rw [hmb_eq, hvb_eq]
          have h := le_su_sq (mv.2 + (mv.1 - 4 / (1 - lo)) ^ 2) (by
            have : (0 : ℚ) ≤ mv.2 := hcond.1; positivity)
          dsimp [Slo, tQ]
          push_cast at h ⊢
          exact h
        have hpref1 := actual_meanLoss_prefix_first h (d + 1) m Unat z Slo (tQ : ℝ) R C Mf Vf
          (hh9.trans hd) hmU hz0 hR_bounds hR_rho hC_nonneg hw hM_bound hV_bound ht_pos hguard
        rw [hmb_eq] at hpref1
        have hnum_nn : 0 ≤ (tQ : ℝ) + ((mv.1 : ℝ) - Slo) := by
          have hdelta : |(mv.1 : ℝ) - Slo| ≤ (tQ : ℝ) := by
            have hsq : ((mv.1 : ℝ) - Slo) ^ 2 ≤ (tQ : ℝ) ^ 2 := by
              rw [hmb_eq, hvb_eq] at hguard
              linarith
            exact abs_le_of_sq_le_sq hsq ht_pos.le
          linarith [neg_abs_le ((mv.1 : ℝ) - Slo)]
        have hpref1' : jointExpect (d + 1) m m 0 z (fun l => max 0 (meanLoss h z l - Slo)) ≤
            Real.sqrt (m : ℝ) * (((tQ : ℝ) + ((mv.1 : ℝ) - Slo)) / (2 * (sl (M : ℚ) : ℝ))) := by
          have h2 : ((tQ : ℝ) + ((mv.1 : ℝ) - Slo)) / 2 ≤
              Real.sqrt (m : ℝ) * (((tQ : ℝ) + ((mv.1 : ℝ) - Slo)) / (2 * (sl (M : ℚ) : ℝ))) := by
            have heq : Real.sqrt (m : ℝ) * (((tQ : ℝ) + ((mv.1 : ℝ) - Slo)) / (2 * (sl (M : ℚ) : ℝ))) =
                (Real.sqrt (m : ℝ) / (sl (M : ℚ) : ℝ)) * (((tQ : ℝ) + ((mv.1 : ℝ) - Slo)) / 2) := by
              ring
            rw [heq]
            have hge1 : 1 ≤ Real.sqrt (m : ℝ) / (sl (M : ℚ) : ℝ) := (one_le_div hsl_pos).mpr hsl_le
            nlinarith
          linarith [hpref1, h2]
        have hup := le_up_real ((tQ + (mv.1 - 4 / (1 - lo))) / (2 * sl (M : ℚ)) + tail.2)
        push_cast at hup
        calc
          jointExpect (d + 1) m m 0 z (fun l => max 0 (meanLoss (d + 1) z l - S))
            ≤ jointExpect (d + 1) m m 0 z (fun l => max 0 (meanLoss h z l - Slo)) +
              jointExpect (d + 1) m m 0 z (suffixLoss (d + 1) h z) := hmono_S.trans hL1_split
          _ ≤ Real.sqrt (m : ℝ) * (((tQ : ℝ) + ((mv.1 : ℝ) - Slo)) / (2 * (sl (M : ℚ) : ℝ)) + (tail.2 : ℝ)) := by
              linarith [hpref1', htail_snd.2]
          _ ≤ Real.sqrt (m : ℝ) * (up ((tQ + (mv.1 - 4 / (1 - lo))) / (2 * sl (M : ℚ)) + tail.2) : ℝ) :=
              mul_le_mul_of_nonneg_left (by simpa [Slo] using hup) hsm.le

lemma foldl_min_mem (xs : List (ℚ × ℚ)) (x : ℚ × ℚ) :
    ∃ p ∈ x :: xs, (xs.foldl (fun acc p => (min acc.1 p.1, min acc.2 p.2)) x).1 = p.1 ∧
      ∃ q ∈ x :: xs, (xs.foldl (fun acc p => (min acc.1 p.1, min acc.2 p.2)) x).2 = q.2 := by
  induction xs generalizing x with
  | nil => exact ⟨x, List.mem_cons_self, rfl, x, List.mem_cons_self, rfl⟩
  | cons y ys ih =>
    simp only [List.foldl_cons]
    obtain ⟨p, hp, hp1, q, hq, hq2⟩ := ih (min x.1 y.1, min x.2 y.2)
    have h1 : ∃ p' ∈ x :: y :: ys, (ys.foldl (fun acc p => (min acc.1 p.1, min acc.2 p.2)) (min x.1 y.1, min x.2 y.2)).1 = p'.1 := by
      rcases List.mem_cons.mp hp with rfl | hmem
      · rcases min_choice x.1 y.1 with h | h
        · exact ⟨x, List.mem_cons_self, by rw [hp1]; exact h⟩
        · exact ⟨y, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hp1]; exact h⟩
      · exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem), hp1⟩
    have h2 : ∃ q' ∈ x :: y :: ys, (ys.foldl (fun acc p => (min acc.1 p.1, min acc.2 p.2)) (min x.1 y.1, min x.2 y.2)).2 = q'.2 := by
      rcases List.mem_cons.mp hq with rfl | hmem
      · rcases min_choice x.2 y.2 with h | h
        · exact ⟨x, List.mem_cons_self, by rw [hq2]; exact h⟩
        · exact ⟨y, List.mem_cons_of_mem _ List.mem_cons_self, by rw [hq2]; exact h⟩
      · exact ⟨q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem), hq2⟩
    obtain ⟨p', hp', hp'1⟩ := h1
    obtain ⟨q', hq', hq'2⟩ := h2
    exact ⟨p', hp', hp'1, q', hq', hq'2⟩

lemma momentBudget_sound (lo hi : ℚ) (M m d : ℕ) (U : Option ℕ) (z S : ℝ) (qp : ℚ × ℚ)
    (hM : 0 < M) (hm : M ≤ m) (hd : 9 ≤ d + 1)
    (hU : match U with | none => True | some n => m ≤ n)
    (hlo : (0 : ℝ) < (lo : ℝ)) (hlz : (lo : ℝ) ≤ z) (hzh : z ≤ (hi : ℝ)) (hhi : (hi : ℝ) ≤ 8 / 9)
    (hS : (4 / (1 - lo) : ℚ) ≤ S)
    (hgood : (rows lo hi).all rowGood = true)
    (hmb : momentBudget (rows lo hi) lo M U = some qp) :
    jointExpect (d + 1) m m 0 z (fun l => adverse S (meanLoss (d + 1) z l)) ≤ (m : ℝ) * (qp.1 : ℝ) ∧
    jointExpect (d + 1) m m 0 z (fun l => max 0 (meanLoss (d + 1) z l - S)) ≤
      Real.sqrt (m : ℝ) * (qp.2 : ℝ) := by
  set rs := rows lo hi
  set ms := comparisonMoments rs U
  set xs := (List.range rs.length).filterMap (fun i => momentAt rs ms (4 / (1 - lo)) M U (i + 1))
  unfold momentBudget at hmb
  dsimp only at hmb
  change (match xs with | [] => none | x :: ys => some (ys.foldl (fun acc p => (min acc.1 p.1, min acc.2 p.2)) x)) = some qp at hmb
  cases hxs : xs with
  | nil => rw [hxs] at hmb; simp at hmb
  | cons x ys =>
    rw [hxs] at hmb
    injection hmb with hqp
    obtain ⟨p1, hp1_mem, hp1_eq, p2, hp2_mem, hp2_eq⟩ := foldl_min_mem ys x
    rw [← hxs] at hp1_mem hp2_mem
    obtain ⟨i1, hi1_mem, hi1_eq⟩ := List.mem_filterMap.mp hp1_mem
    obtain ⟨i2, hi2_mem, hi2_eq⟩ := List.mem_filterMap.mp hp2_mem
    have hlen : rs.length = 9 := by simp [rs, rows]
    have hi1 : i1 < 9 := by rw [hlen] at hi1_mem; exact List.mem_range.mp hi1_mem
    have hi2 : i2 < 9 := by rw [hlen] at hi2_mem; exact List.mem_range.mp hi2_mem
    have hs1 := momentAt_sound lo hi M m d (i1 + 1) U z S p1 hM hm hd (by omega) (by omega)
      hU hlo hlz hzh hhi hS hgood hi1_eq
    have hs2 := momentAt_sound lo hi M m d (i2 + 1) U z S p2 hM hm hd (by omega) (by omega)
      hU hlo hlz hzh hhi hS hgood hi2_eq
    rw [← hqp, hp1_eq, hp2_eq]
    exact ⟨hs1.1, hs2.2⟩

/-- Expected `pathPayment` upper bound on `[0, a]`. -/
lemma pathPayment_expect_le (lo hi a : ℚ) (M m d : ℕ) (U : Option ℕ) (z S theta : ℝ) (qp : ℚ × ℚ)
    (hM : 0 < M) (hm : M ≤ m) (hd : 9 ≤ d + 1)
    (hU : match U with | none => True | some n => m ≤ n)
    (hlo : (0 : ℝ) < (lo : ℝ)) (hlz : (lo : ℝ) ≤ z) (hzh : z ≤ (hi : ℝ)) (hhi : (hi : ℝ) ≤ 8 / 9)
    (hS : (4 / (1 - lo) : ℚ) ≤ S) (ht : 0 ≤ theta) (hta : theta ≤ (a : ℝ))
    (hgood : (rows lo hi).all rowGood = true)
    (hden : (rows lo hi).all (fun r => decide (0 < den1 a r ∧ 0 < den2 a r)) = true)
    (hmb : momentBudget (rows lo hi) lo M U = some qp) :
    let J := pad + sumQ ((rows lo hi).map (fun r =>
      up ((r.w : ℚ) ^ 2 * max (2 * r.V * (1 - 2 * r.p) / den1 a r)
        (8 * r.U * (1 - 2 * r.q) / den2 a r))))
    jointExpect (d + 1) m m 0 z (pathPayment (d + 1) m z S theta) ≤
      (m : ℝ) * (qp.1 : ℝ) / 2 * theta ^ 2 +
      Real.sqrt (m : ℝ) * (qp.2 : ℝ) * ((m : ℝ) * (J : ℝ) / 6) * theta ^ 4 +
      ((m : ℝ) * (J : ℝ)) ^ 2 / 72 * theta ^ 6 := by
  dsimp only
  have hz0 : 0 < z := hlo.trans_le hlz
  have hz1 : z ≤ 8 / 9 := hzh.trans hhi
  set J := pad + sumQ ((rows lo hi).map (fun r =>
    up ((r.w : ℚ) ^ 2 * max (2 * r.V * (1 - 2 * r.p) / den1 a r)
      (8 * r.U * (1 - 2 * r.q) / den2 a r))))
  set Tmax : ℝ := (m : ℝ) * (J : ℝ) * theta ^ 3 / 6
  have hTmax_nn : 0 ≤ Tmax := by
    have h0 := costList_le_J lo hi a m d z theta (fun _ => 0) hd hlo hlz hzh hhi ht hta
      (fun _ _ => Nat.zero_le _) hgood hden
    have he := errorList_bounds (actualBits (d + 1) m z (fun _ => 0)) theta ht
      (small_actual (d + 1) m z (fun _ => 0) hz0.le hz1)
    have hc0 : 0 ≤ costList (actualBits (d + 1) m z (fun _ => 0)) theta := by linarith [he.1, he.2]
    exact hc0.trans h0
  have hpt : ∀ l, CapOK (d + 1) m l →
      pathPayment (d + 1) m z S theta l ≤
        theta ^ 2 / 2 * adverse S (meanLoss (d + 1) z l) +
        (theta * Tmax) * max 0 (meanLoss (d + 1) z l - S) +
        Tmax ^ 2 / 2 := by
    intro l hl
    have hT := costList_le_J lo hi a m d z theta l hd hlo hlz hzh hhi ht hta hl hgood hden
    have he := errorList_bounds (actualBits (d + 1) m z l) theta ht (small_actual (d + 1) m z l hz0.le hz1)
    have hT0 : 0 ≤ costList (actualBits (d + 1) m z l) theta := by linarith [he.1, he.2]
    unfold pathPayment signedPayment
    have h1 : theta * max 0 (meanLoss (d + 1) z l - S) * costList (actualBits (d + 1) m z l) theta ≤
        (theta * Tmax) * max 0 (meanLoss (d + 1) z l - S) := by
      have hT' : costList (actualBits (d + 1) m z l) theta ≤ Tmax := hT
      have := mul_le_mul_of_nonneg_left hT' (mul_nonneg ht (le_max_left (0 : ℝ) (meanLoss (d + 1) z l - S)))
      linarith
    have h2 : costList (actualBits (d + 1) m z l) theta ^ 2 / 2 ≤ Tmax ^ 2 / 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hT0 hT 2) (by norm_num)
    linarith
  have hmono := joint_mono_cap (d + 1) m m 0 le_rfl z hz0.le _ _ hpt
  rw [AggregateLoss.joint_add (d + 1) m m 0 le_rfl z hz0.le,
    AggregateLoss.joint_add (d + 1) m m 0 le_rfl z hz0.le,
    joint_scale (d + 1) m m 0 le_rfl z hz0.le,
    joint_scale (d + 1) m m 0 le_rfl z hz0.le,
    joint_const (d + 1) m m 0 le_rfl z hz0.le] at hmono
  have hmom := momentBudget_sound lo hi M m d U z S qp hM hm hd hU hlo hlz hzh hhi hS hgood hmb
  have h1 := mul_le_mul_of_nonneg_left hmom.1 (show (0 : ℝ) ≤ theta ^ 2 / 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hmom.2 (mul_nonneg ht hTmax_nn)
  dsimp [Tmax] at h2 hmono ⊢
  linarith [hmono, h1, h2,
    show ((m : ℝ) * (J : ℝ) * theta ^ 3 / 6) ^ 2 / 2 = ((m : ℝ) * (J : ℝ)) ^ 2 / 72 * theta ^ 6 by ring,
    show theta * ((m : ℝ) * (J : ℝ) * theta ^ 3 / 6) * (Real.sqrt (m : ℝ) * (qp.2 : ℝ)) =
      Real.sqrt (m : ℝ) * (qp.2 : ℝ) * ((m : ℝ) * (J : ℝ) / 6) * theta ^ 4 by ring,
    show theta ^ 2 / 2 * ((m : ℝ) * (qp.1 : ℝ)) = (m : ℝ) * (qp.1 : ℝ) / 2 * theta ^ 2 by ring]

end
#print axioms refVariance_bounds
#print axioms referenceCost_le_Qref
#print axioms costList_le_J
#print axioms rawReserve_le_reserve
#print axioms momentBudget_sound
#print axioms pathPayment_expect_le
end Swarm.BBFM7.ModerateCellSoundness
