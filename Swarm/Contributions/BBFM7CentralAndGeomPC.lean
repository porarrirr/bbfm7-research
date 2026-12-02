import BBFM.Binary.GeometricLC
import BBFM.Binary.LogConcavity.UniformPowerPolynomial
import BBFM.Binary.LogConcavity.PowerConcavityReflection
import BBFM.Binary.SourceCentralLCFinite

/-!
# Growing Central Concavity Band, Second-Beside-Center LC, and Arbitrary-Parameter Geometric PC

This module establishes three unconditional/general theorems for `BBFM.RevisedConjecture7`:

1. **Growing Central Concavity Band (`binomial_central_concavity`, `smoothing_central_concavity`,
   `numB_growing_central_concavity`)**: For any even-degree symmetric unimodal polynomial `Q`
   (`HasShape Q (2 * c)`), `(1 + X) ^ (2 * s) * Q` has nonnegative curvature at every offset `t`
   satisfying `2 * (2 * t - 1) ^ 2 ≤ s + 1` (or `t = 0`). Applied to the smoothing summand
   `(1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)`, this gives unconditional concavity for all `m ≥ 2`
   and `2 * (2 * t - 1) ^ 2 ≤ m`.
2. **Complete Second-Beside-Center Log-Concavity (`binaryLogConcavitySecondBesideCenter`)**:
   Resolves Issue #28 for every `n ≥ 6`, proving log-concavity at `center n - 2` and `center n + 2`
   unconditionally (combining even/odd geometric concavity at `m ≥ 50`, smoothing concavity at
   `m ≥ 18`, and kernel-verified certificates for `6 ≤ n ≤ 99`).
3. **Arbitrary-Parameter Geometric Power-Concavity (`geometric_source_powerConcave`)**:
   Resolves Issue #62, proving `PowerConcave p (residual (2 * m)) → PowerConcave (p + 1) (jump m * numB (2 * m))`
   for every `m ≥ 49` and every `p ≥ 1`.
-/

open Polynomial Finset BinaryShape BinaryResearch BinaryCertificate BinaryUniformPower

namespace Swarm.BBFM7CentralAndGeomPC

set_option maxRecDepth 1000000

/-! ### Part 1: Binomial Concavity and Growing Central Concavity Band -/

/-- Zero-extended integer binomial coefficient `C(N, z)`. -/
def binomInt (N : ℕ) (z : ℤ) : ℤ :=
  if 0 ≤ z then (N.choose z.toNat : ℤ) else 0

/-- First difference of `binomInt N`. -/
def binomDiff (N : ℕ) (z : ℤ) : ℤ :=
  binomInt N z - binomInt N (z - 1)

lemma binomInt_neg (N : ℕ) {z : ℤ} (hz : z < 0) : binomInt N z = 0 := by
  simp [binomInt, show ¬ 0 ≤ z by omega]

lemma binomInt_nat (N k : ℕ) : binomInt N (k : ℤ) = (N.choose k : ℤ) := by
  simp [binomInt]

lemma binomInt_gt (N : ℕ) {z : ℤ} (hz : (N : ℤ) < z) : binomInt N z = 0 := by
  have hz0 : 0 ≤ z := by omega
  simp only [binomInt, hz0, ↓reduceIte]
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  rfl

lemma binomInt_nonneg (N : ℕ) (z : ℤ) : 0 ≤ binomInt N z := by
  unfold binomInt
  split_ifs
  · exact Int.natCast_nonneg _
  · exact le_rfl

lemma binomDiff_nonneg_of_le (s : ℕ) (z : ℤ) (hz : z ≤ (s : ℤ)) :
    0 ≤ binomDiff (2 * s) z := by
  unfold binomDiff
  by_cases hz0 : z < 0
  · rw [binomInt_neg _ hz0, binomInt_neg _ (by omega)]; norm_num
  · by_cases hz1 : z = 0
    · subst hz1
      simp [binomInt]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by omega)
      have h1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
      rw [h1, binomInt_nat, binomInt_nat]
      have hstep : (2 * s).choose (k - 1) * (2 * s - (k - 1)) =
          (2 * s).choose k * k := by
        have := Nat.choose_succ_right_eq (2 * s) (k - 1)
        rw [show k - 1 + 1 = k by omega] at this
        linarith
      have hle : (2 * s).choose (k - 1) ≤ (2 * s).choose k := by
        nlinarith [show k ≤ 2 * s - (k - 1) by omega]
      have hle' : ((2 * s).choose (k - 1) : ℤ) ≤ ((2 * s).choose k : ℤ) := by
        exact_mod_cast hle
      omega

lemma binomDiff_nonpos_of_gt (s : ℕ) (z : ℤ) (hz : (s : ℤ) + 1 ≤ z) :
    binomDiff (2 * s) z ≤ 0 := by
  unfold binomDiff
  by_cases hbig : (2 * s : ℤ) < z
  · rw [binomInt_gt _ hbig]
    linarith [binomInt_nonneg (2 * s) (z - 1)]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by omega)
    have h1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    rw [h1, binomInt_nat, binomInt_nat]
    have hstep : (2 * s).choose (k - 1) * (2 * s - (k - 1)) =
        (2 * s).choose k * k := by
      have := Nat.choose_succ_right_eq (2 * s) (k - 1)
      rw [show k - 1 + 1 = k by omega] at this
      linarith
    have hle : (2 * s).choose k ≤ (2 * s).choose (k - 1) := by
      nlinarith [show 2 * s - (k - 1) ≤ k by omega]
    have hle' : ((2 * s).choose k : ℤ) ≤ ((2 * s).choose (k - 1) : ℤ) := by
      exact_mod_cast hle
    omega

/-- Exact binomial concavity criterion: `C(2s, j)` is concave whenever
`2 * (s - j)^2 ≤ s + 1` (for `j ≤ s`). -/
lemma binomInt_concave_step (s : ℕ) (j : ℤ) (hj : j ≤ (s : ℤ))
    (hband : 2 * ((s : ℤ) - j) ^ 2 ≤ (s : ℤ) + 1) :
    binomDiff (2 * s) (j + 1) ≤ binomDiff (2 * s) j := by
  unfold binomDiff
  have hj1 : j + 1 - 1 = j := by ring
  rw [hj1]
  by_cases hneg : j < 0
  · have hzero : j + 1 ≤ 0 := by omega
    rcases eq_or_lt_of_le hzero with heq | hlt
    · have : j = -1 := by omega
      subst this
      have hs0 : 2 * ((s : ℤ) - -1) ^ 2 ≤ (s : ℤ) + 1 := hband
      nlinarith
    · rw [binomInt_neg _ hlt, binomInt_neg _ hneg, binomInt_neg _ (by omega)]
  · by_cases hj0 : j = 0
    · subst hj0
      have hs0 : 2 * (s : ℤ) ^ 2 ≤ (s : ℤ) + 1 := by simpa using hband
      have hsle : (s : ℤ) ≤ 1 := by nlinarith
      have hss : s = 0 ∨ s = 1 := by omega
      rcases hss with rfl | rfl
      · decide
      · decide
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
      have hjm : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
      have hjp : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
      rw [hjm, hjp, binomInt_nat, binomInt_nat, binomInt_nat]
      have hk1 : 1 ≤ k := by omega
      have hks : k ≤ s := by omega
      have hband_nat : 2 * ((s : ℤ) - (k : ℤ)) ^ 2 ≤ (s : ℤ) + 1 := hband
      have hleft : ((2 * s).choose (k - 1) : ℤ) * (2 * (s : ℤ) - (k : ℤ) + 1) =
          ((2 * s).choose k : ℤ) * (k : ℤ) := by
        have hnat : (2 * s).choose (k - 1) * (2 * s - (k - 1)) = (2 * s).choose k * k := by
          have := Nat.choose_succ_right_eq (2 * s) (k - 1)
          rw [show k - 1 + 1 = k by omega] at this
          linarith
        have hcast : (((2 * s).choose (k - 1) * (2 * s - (k - 1)) : ℕ) : ℤ) =
            (((2 * s).choose k * k : ℕ) : ℤ) := by exact_mod_cast hnat
        have hsub : ((2 * s - (k - 1) : ℕ) : ℤ) = 2 * (s : ℤ) - (k : ℤ) + 1 := by omega
        push_cast at hcast
        rw [hsub] at hcast
        exact hcast
      have hright : ((2 * s).choose (k + 1) : ℤ) * ((k : ℤ) + 1) =
          ((2 * s).choose k : ℤ) * (2 * (s : ℤ) - (k : ℤ)) := by
        have hnat : (2 * s).choose (k + 1) * (k + 1) = (2 * s).choose k * (2 * s - k) := by
          have := Nat.choose_succ_right_eq (2 * s) k
          linarith
        have hcast : (((2 * s).choose (k + 1) * (k + 1) : ℕ) : ℤ) =
            (((2 * s).choose k * (2 * s - k) : ℕ) : ℤ) := by exact_mod_cast hnat
        have hsub : ((2 * s - k : ℕ) : ℤ) = 2 * (s : ℤ) - (k : ℤ) := by omega
        push_cast at hcast
        rw [hsub] at hcast
        exact hcast
      have hfac : 0 < ((k : ℤ) + 1) * (2 * (s : ℤ) - (k : ℤ) + 1) := by nlinarith
      have hchk : ((2 * s).choose k : ℤ) *
          (2 * ((k : ℤ) + 1) * (2 * (s : ℤ) - (k : ℤ) + 1) -
            (k : ℤ) * ((k : ℤ) + 1) - (2 * (s : ℤ) - (k : ℤ)) * (2 * (s : ℤ) - (k : ℤ) + 1)) ≥ 0 := by
        have hpos_ch : 0 ≤ ((2 * s).choose k : ℤ) := Int.natCast_nonneg _
        have hpoly : 2 * ((k : ℤ) + 1) * (2 * (s : ℤ) - (k : ℤ) + 1) -
            (k : ℤ) * ((k : ℤ) + 1) - (2 * (s : ℤ) - (k : ℤ)) * (2 * (s : ℤ) - (k : ℤ) + 1) =
            2 * ((s : ℤ) + 1 - 2 * ((s : ℤ) - (k : ℤ)) ^ 2) := by ring
        rw [hpoly]
        nlinarith
      have hmul :
          ((k : ℤ) + 1) * (2 * (s : ℤ) - (k : ℤ) + 1) *
            (2 * ((2 * s).choose k : ℤ) - ((2 * s).choose (k - 1) : ℤ) - ((2 * s).choose (k + 1) : ℤ)) =
          ((2 * s).choose k : ℤ) *
            (2 * ((k : ℤ) + 1) * (2 * (s : ℤ) - (k : ℤ) + 1) -
              (k : ℤ) * ((k : ℤ) + 1) - (2 * (s : ℤ) - (k : ℤ)) * (2 * (s : ℤ) - (k : ℤ) + 1)) := by
        nlinarith [hleft, hright]
      have hge : 0 ≤ 2 * ((2 * s).choose k : ℤ) - ((2 * s).choose (k - 1) : ℤ) - ((2 * s).choose (k + 1) : ℤ) :=
        nonneg_of_mul_nonneg_right (by linarith) hfac
      simpa only [Int.toNat_natCast] using show ((2 * s).choose (k + 1) : ℤ) - ((2 * s).choose k : ℤ) ≤
        ((2 * s).choose k : ℤ) - ((2 * s).choose (k - 1) : ℤ) by linarith

lemma binomDiff_antitone_on_band (s : ℕ) (a b : ℤ) (hab : a ≤ b) (hbs : b ≤ (s : ℤ))
    (hband : 2 * ((s : ℤ) - a) ^ 2 ≤ (s : ℤ) + 1) :
    binomDiff (2 * s) b ≤ binomDiff (2 * s) a := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb_eq : b = a + (n : ℤ) := by omega
  subst hb_eq
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ (s : ℤ) - (a + (n : ℤ)) := by omega
    have h2 : (s : ℤ) - (a + (n : ℤ)) ≤ (s : ℤ) - a := by omega
    have hsq : ((s : ℤ) - (a + (n : ℤ))) ^ 2 ≤ ((s : ℤ) - a) ^ 2 := by nlinarith
    have hstep := binomInt_concave_step s (a + (n : ℤ)) (by omega) (by linarith)
    have ih' := ih (by omega) (by omega) (by omega)
    rw [show a + ((n + 1 : ℕ) : ℤ) = (a + (n : ℤ)) + 1 by omega]
    exact le_trans hstep ih'

/-- Curvature of a centered uniform block convolved with `(1 + X)^(2*s)` is nonnegative
whenever `t = 0` or `2 * (2 * t - 1)^2 ≤ s + 1`. -/
lemma block_binomial_curvature_nonneg (s t r : ℕ)
    (hband : t = 0 ∨ 2 * (2 * (t : ℤ) - 1) ^ 2 ≤ (s : ℤ) + 1) :
    0 ≤ binomDiff (2 * s) ((s : ℤ) - (t : ℤ) - (r : ℤ)) -
        binomDiff (2 * s) ((s : ℤ) - (t : ℤ) + (r : ℤ) + 1) := by
  by_cases hrt : t ≤ r
  · have h1 := binomDiff_nonneg_of_le s ((s : ℤ) - (t : ℤ) - (r : ℤ)) (by omega)
    have h2 := binomDiff_nonpos_of_gt s ((s : ℤ) - (t : ℤ) + (r : ℤ) + 1) (by omega)
    linarith
  · have htpos : 1 ≤ t := by omega
    have hband' : 2 * (2 * (t : ℤ) - 1) ^ 2 ≤ (s : ℤ) + 1 := by
      rcases hband with rfl | hb
      · omega
      · exact hb
    have hle := binomDiff_antitone_on_band s
      ((s : ℤ) - (t : ℤ) - (r : ℤ))
      ((s : ℤ) - (t : ℤ) + (r : ℤ) + 1)
      (by omega) (by omega) (by nlinarith)
    linarith

lemma intCoeff_binomial_mul (N : ℕ) (Q : ℤ[X]) (d : ℕ)
    (hsup : ∀ j, d < j → Q.coeff j = 0) (z : ℤ) :
    intCoeff ((1 + X : ℤ[X]) ^ N * Q) z =
      ∑ j ∈ range (d + 1), Q.coeff j * binomInt N (z - (j : ℤ)) := by
  by_cases hz : 0 ≤ z
  · simp only [intCoeff, hz, ↓reduceIte]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => ((1 + X : ℤ[X]) ^ N).coeff a * Q.coeff b) z.toNat]
    have hswap :
        ∑ k ∈ range (z.toNat + 1), ((1 + X : ℤ[X]) ^ N).coeff k * Q.coeff (z.toNat - k) =
        ∑ j ∈ range (z.toNat + 1), Q.coeff j * ((1 + X : ℤ[X]) ^ N).coeff (z.toNat - j) := by
      rw [← Finset.sum_range_reflect (fun j => Q.coeff j * ((1 + X : ℤ[X]) ^ N).coeff (z.toNat - j)) (z.toNat + 1)]
      apply sum_congr rfl
      intro k hk
      have hkm := mem_range.mp hk
      rw [show z.toNat + 1 - 1 - k = z.toNat - k by omega,
        show z.toNat - (z.toNat - k) = k by omega, mul_comm]
    rw [hswap]
    have heq_term (j : ℕ) (hj : j ≤ z.toNat) :
        Q.coeff j * ((1 + X : ℤ[X]) ^ N).coeff (z.toNat - j) =
          Q.coeff j * binomInt N (z - (j : ℤ)) := by
      rw [coeff_one_add_X_pow]
      have hzj : z - (j : ℤ) = ((z.toNat - j : ℕ) : ℤ) := by omega
      rw [hzj, binomInt_nat]
    have hsplit :
        ∑ j ∈ range (z.toNat + 1), Q.coeff j * ((1 + X : ℤ[X]) ^ N).coeff (z.toNat - j) =
        ∑ j ∈ range (max d z.toNat + 1), Q.coeff j * binomInt N (z - (j : ℤ)) := by
      rw [← sum_subset (range_mono (by omega : z.toNat + 1 ≤ max d z.toNat + 1))]
      · apply sum_congr rfl
        intro j hj
        exact heq_term j (by have := mem_range.mp hj; omega)
      · intro j hj hnot
        have hbig : z.toNat < j := by simp only [mem_range] at hj hnot; omega
        rw [binomInt_neg N (by omega), mul_zero]
    rw [hsplit]
    symm
    apply sum_subset (range_mono (by omega : d + 1 ≤ max d z.toNat + 1))
    intro j hj hnot
    have hbig : d < j := by simp only [mem_range] at hj hnot; omega
    rw [hsup j hbig, zero_mul]
  · simp only [intCoeff, hz, ↓reduceIte]
    symm
    apply sum_eq_zero
    intro j _
    rw [binomInt_neg N (by omega), mul_zero]

/-- Block-increment decomposition of a symmetric unimodal polynomial `Q` of degree `2 * c`. -/
def blockIncrement (Q : ℤ[X]) (c r : ℕ) : ℤ :=
  if r < c then Q.coeff (c - r) - Q.coeff (c - r - 1) else Q.coeff 0

lemma blockIncrement_nonneg (Q : ℤ[X]) (c : ℕ) (hQ : HasShape Q (2 * c)) (r : ℕ) :
    0 ≤ blockIncrement Q c r := by
  unfold blockIncrement
  split_ifs with h
  · have hm := hQ.mono (c - r - 1) (by omega)
    rw [show c - r - 1 + 1 = c - r by omega] at hm
    omega
  · exact hQ.nonneg 0

lemma shape_block_decomp (Q : ℤ[X]) (c : ℕ) (hQ : HasShape Q (2 * c))
    (j : ℕ) (hj : j ≤ 2 * c) :
    Q.coeff j = ∑ r ∈ range (c + 1),
      if c - r ≤ j ∧ j ≤ c + r then blockIncrement Q c r else 0 := by
  have hlow (m : ℕ) (hm : m ≤ c) :
      Q.coeff m = ∑ r ∈ range (c + 1),
        if c - r ≤ m ∧ m ≤ c + r then blockIncrement Q c r else 0 := by
    induction m with
    | zero =>
      rw [sum_eq_single c]
      · simp [blockIncrement]
      · intro r hr hrc
        have hr' := mem_range.mp hr
        split_ifs <;> omega
      · intro hnot
        exact absurd (mem_range.mpr (by omega)) hnot
    | succ m ih =>
      have ih' := ih (by omega)
      have hdiff :
          (∑ r ∈ range (c + 1),
            if c - r ≤ m + 1 ∧ m + 1 ≤ c + r then blockIncrement Q c r else 0) -
          (∑ r ∈ range (c + 1),
            if c - r ≤ m ∧ m ≤ c + r then blockIncrement Q c r else 0) =
          blockIncrement Q c (c - (m + 1)) := by
        rw [← sum_sub_distrib, sum_eq_single (c - (m + 1))]
        · split_ifs <;> omega
        · intro r hr hne
          have hr' := mem_range.mp hr
          split_ifs <;> omega
        · intro hnot
          exact absurd (mem_range.mpr (by omega)) hnot
      have hinc : blockIncrement Q c (c - (m + 1)) = Q.coeff (m + 1) - Q.coeff m := by
        unfold blockIncrement
        have hlt : c - (m + 1) < c := by omega
        simp only [hlt, ↓reduceIte]
        rw [show c - (c - (m + 1)) = m + 1 by omega, show m + 1 - 1 = m by omega]
      linarith
  by_cases hjc : j ≤ c
  · exact hlow j hjc
  · rw [hQ.symm j hj, hlow (2 * c - j) (by omega)]
    apply sum_congr rfl
    intro r hr
    have hr' := mem_range.mp hr
    split_ifs <;> omega

/-- Telescoping curvature identity for a single centered block convolved with `(1 + X)^(2*s)`. -/
lemma block_curvature_sum (s c t r : ℕ) (hrc : r ≤ c) :
    (∑ j ∈ range (2 * c + 1),
      if c - r ≤ j ∧ j ≤ c + r then
        2 * binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - (j : ℤ)) -
          binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - 1 - (j : ℤ)) -
          binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - (j : ℤ))
      else 0) =
    binomDiff (2 * s) ((s : ℤ) - (t : ℤ) - (r : ℤ)) -
      binomDiff (2 * s) ((s : ℤ) - (t : ℤ) + (r : ℤ) + 1) := by
  have hterm (j : ℕ) :
      2 * binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - (j : ℤ)) -
        binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - 1 - (j : ℤ)) -
        binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - (j : ℤ)) =
      binomDiff (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - (j : ℤ)) -
        binomDiff (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - (j : ℤ)) := by
    unfold binomDiff
    have h1 : ((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - (j : ℤ) - 1 =
        ((c + s : ℕ) : ℤ) - (t : ℤ) - (j : ℤ) := by ring
    have h2 : ((c + s : ℕ) : ℤ) - (t : ℤ) - (j : ℤ) - 1 =
        ((c + s : ℕ) : ℤ) - (t : ℤ) - 1 - (j : ℤ) := by ring
    rw [h1, h2]
    ring
  have hfilter :
      (∑ j ∈ range (2 * c + 1),
        if c - r ≤ j ∧ j ≤ c + r then
          2 * binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - (j : ℤ)) -
            binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - 1 - (j : ℤ)) -
            binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - (j : ℤ))
        else 0) =
      ∑ j ∈ Ico (c - r) (c + r + 1),
        (binomDiff (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - (j : ℤ)) -
          binomDiff (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - (j : ℤ))) := by
    rw [← sum_filter]
    have hset : (range (2 * c + 1)).filter (fun j => c - r ≤ j ∧ j ≤ c + r) =
        Ico (c - r) (c + r + 1) := by
      ext j
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [hset]
    apply sum_congr rfl
    intro j _
    exact hterm j
  rw [hfilter]
  have htele : ∀ n : ℕ, ∀ a : ℕ,
      (∑ j ∈ Ico a (a + n + 1),
        (binomDiff (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - (j : ℤ)) -
          binomDiff (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - (j : ℤ)))) =
      binomDiff (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - ((a + n : ℕ) : ℤ)) -
        binomDiff (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - (a : ℤ)) := by
    intro n a
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show a + (n + 1) + 1 = (a + n + 1) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega), ih]
      have heq : ((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - ((a + n + 1 : ℕ) : ℤ) =
          ((c + s : ℕ) : ℤ) - (t : ℤ) - ((a + n : ℕ) : ℤ) := by omega
      rw [heq, show a + (n + 1) = a + n + 1 by omega]
      ring
  have hlen : c + r + 1 = (c - r) + (2 * r) + 1 := by omega
  rw [hlen, htele (2 * r) (c - r)]
  have he1 : ((c + s : ℕ) : ℤ) - (t : ℤ) - (((c - r) + 2 * r : ℕ) : ℤ) =
      (s : ℤ) - (t : ℤ) - (r : ℤ) := by omega
  have he2 : ((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - ((c - r : ℕ) : ℤ) =
      (s : ℤ) - (t : ℤ) + (r : ℤ) + 1 := by omega
  rw [he1, he2]

/-- General growing central concavity band: for any even-degree symmetric unimodal
polynomial `Q` (`HasShape Q (2 * c)`), `(1 + X) ^ (2 * s) * Q` has nonnegative
curvature at `c + s - t` whenever `t = 0` or `2 * (2 * t - 1) ^ 2 ≤ s + 1`. -/
theorem binomial_central_concavity (Q : ℤ[X]) (c s t : ℕ)
    (hQ : HasShape Q (2 * c))
    (hband : t = 0 ∨ 2 * (2 * (t : ℤ) - 1) ^ 2 ≤ (s : ℤ) + 1) :
    0 ≤ curvature ((1 + X : ℤ[X]) ^ (2 * s) * Q) (((c + s : ℕ) : ℤ) - (t : ℤ)) := by
  unfold curvature
  rw [intCoeff_binomial_mul (2 * s) Q (2 * c) hQ.support,
    intCoeff_binomial_mul (2 * s) Q (2 * c) hQ.support,
    intCoeff_binomial_mul (2 * s) Q (2 * c) hQ.support]
  have hcombine :
      2 * (∑ j ∈ range (2 * c + 1), Q.coeff j * binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - (j : ℤ))) -
        (∑ j ∈ range (2 * c + 1), Q.coeff j * binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - 1 - (j : ℤ))) -
        (∑ j ∈ range (2 * c + 1), Q.coeff j * binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - (j : ℤ))) =
      ∑ j ∈ range (2 * c + 1), Q.coeff j *
        (2 * binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - (j : ℤ)) -
          binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - 1 - (j : ℤ)) -
          binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - (j : ℤ))) := by
    rw [Finset.mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [hcombine]
  have hdecomp :
      (∑ j ∈ range (2 * c + 1), Q.coeff j *
        (2 * binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - (j : ℤ)) -
          binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - 1 - (j : ℤ)) -
          binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - (j : ℤ)))) =
      ∑ r ∈ range (c + 1), blockIncrement Q c r *
        (binomDiff (2 * s) ((s : ℤ) - (t : ℤ) - (r : ℤ)) -
          binomDiff (2 * s) ((s : ℤ) - (t : ℤ) + (r : ℤ) + 1)) := by
    calc
      _ = ∑ j ∈ range (2 * c + 1),
            (∑ r ∈ range (c + 1),
              if c - r ≤ j ∧ j ≤ c + r then blockIncrement Q c r else 0) *
            (2 * binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - (j : ℤ)) -
              binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - 1 - (j : ℤ)) -
              binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - (j : ℤ))) := by
            apply sum_congr rfl
            intro j hj
            rw [shape_block_decomp Q c hQ j (by have := mem_range.mp hj; omega)]
      _ = ∑ j ∈ range (2 * c + 1), ∑ r ∈ range (c + 1),
            blockIncrement Q c r *
              (if c - r ≤ j ∧ j ≤ c + r then
                2 * binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - (j : ℤ)) -
                  binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - 1 - (j : ℤ)) -
                  binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - (j : ℤ))
              else 0) := by
            apply sum_congr rfl
            intro j _
            rw [Finset.sum_mul]
            apply sum_congr rfl
            intro r _
            by_cases hc : c - r ≤ j ∧ j ≤ c + r <;> simp [hc]
      _ = ∑ r ∈ range (c + 1), ∑ j ∈ range (2 * c + 1),
            blockIncrement Q c r *
              (if c - r ≤ j ∧ j ≤ c + r then
                2 * binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - (j : ℤ)) -
                  binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - 1 - (j : ℤ)) -
                  binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - (j : ℤ))
              else 0) := Finset.sum_comm
      _ = ∑ r ∈ range (c + 1), blockIncrement Q c r *
            (∑ j ∈ range (2 * c + 1),
              if c - r ≤ j ∧ j ≤ c + r then
                2 * binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - (j : ℤ)) -
                  binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) - 1 - (j : ℤ)) -
                  binomInt (2 * s) (((c + s : ℕ) : ℤ) - (t : ℤ) + 1 - (j : ℤ))
              else 0) := by
            apply sum_congr rfl
            intro r _
            rw [← Finset.mul_sum]
      _ = _ := by
            apply sum_congr rfl
            intro r hr
            rw [block_curvature_sum s c t r (by have := mem_range.mp hr; omega)]
  rw [hdecomp]
  apply sum_nonneg
  intro r _
  exact mul_nonneg (blockIncrement_nonneg Q c hQ r) (block_binomial_curvature_nonneg s t r hband)

/-- Unconditional growing central concavity band for the source smoothing summand
`(1 + X) ^ (2 * m) * (numB m).comp (X ^ 2)` for every `m ≥ 2` and every offset `t`
with `t = 0` or `2 * (2 * t - 1) ^ 2 ≤ m`. -/
theorem smoothing_central_concavity (m t : ℕ) (hm : 2 ≤ m)
    (hband : t = 0 ∨ 2 * (2 * (t : ℤ) - 1) ^ 2 ≤ (m : ℤ)) :
    0 ≤ curvature ((1 + X : ℤ[X]) ^ (2 * m) * (numB m).comp (X ^ 2))
      ((center (2 * m) : ℤ) - (t : ℤ)) := by
  have hQ : HasShape ((1 + X : ℤ[X]) ^ 2 * (numB m).comp (X ^ 2))
      (2 * (2 * center m + 1)) := by
    have h := binomial_comp_square_shape (numB m) (2 * center m) 2 (by omega) (numB_shape m hm)
    simpa only [show 2 * (2 * center m) + 2 = 2 * (2 * center m + 1) by omega] using h
  have hfac : (1 + X : ℤ[X]) ^ (2 * m) * (numB m).comp (X ^ 2) =
      (1 + X : ℤ[X]) ^ (2 * (m - 1)) * ((1 + X : ℤ[X]) ^ 2 * (numB m).comp (X ^ 2)) := by
    rw [← mul_assoc, ← pow_add, show 2 * (m - 1) + 2 = 2 * m by omega]
  have hc : ((2 * center m + 1) + (m - 1) : ℕ) = center (2 * m) := by
    rw [center_double m]
    omega
  rw [hfac, ← hc]
  exact binomial_central_concavity _ (2 * center m + 1) (m - 1) t hQ (by
    rcases hband with rfl | hb
    · exact Or.inl rfl
    · exact Or.inr (by omega))

/-- Unconditional growing central concavity band for `numB (2 * m)` for every `m ≥ 50`
and every offset `t` with `t ≤ jumpLength (m - 1) - 1` and `t = 0 ∨ 2 * (2 * t - 1)^2 ≤ m`. -/
theorem numB_growing_central_concavity (m t : ℕ) (hm : 50 ≤ m)
    (htj : t ≤ jumpLength (m - 1) - 1)
    (hband : t = 0 ∨ 2 * (2 * (t : ℤ) - 1) ^ 2 ≤ (m : ℤ)) :
    0 ≤ curvature (numB (2 * m)) ((center (2 * m) : ℤ) - (t : ℤ)) := by
  have hrec : numB (2 * m) =
      jump (m - 1) * numB (2 * (m - 1)) +
      (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2) := by
    have hr := numB_even_recurrence (m - 1)
    simpa only [show 2 * (m - 1) + 2 = 2 * m by omega,
      show m - 1 + 1 = m by omega] using hr
  rw [hrec, curvature_add]
  have hstep := center_step (m - 1)
  rw [show 2 * (m - 1) + 2 = 2 * m by omega] at hstep
  have hq := jumpLength_two_le (m - 1)
  have hpos : t ≤ center (2 * m) := by omega
  have heq : (center (2 * m) : ℤ) - (t : ℤ) = ((center (2 * m) - t : ℕ) : ℤ) := by omega
  have hgeom : 0 ≤ curvature (jump (m - 1) * numB (2 * (m - 1)))
      ((center (2 * m) : ℤ) - (t : ℤ)) := by
    rw [heq]
    have hg := source_geometric_central_concavity (m - 1) (by omega)
      (center (2 * m) - t) (by omega) (by omega)
    exact hg
  have hsm := smoothing_central_concavity m t (by omega) hband
  exact add_nonneg hgeom hsm

/-! ### Part 2: Complete Second-Beside-Center Log-Concavity for Every `n ≥ 6` (Issue #28) -/

/-- For every even `2 * m` with `m ≥ 50`, `numB (2 * m)` has nonnegative curvature
at `center (2 * m) - 2` (covering both even and odd `m`). -/
theorem source_second_beside_center_concavity (m : ℕ) (hm : 50 ≤ m) :
    0 ≤ curvature (numB (2 * m)) ((center (2 * m) - 2 : ℕ) : ℤ) := by
  have hrec : numB (2 * m) =
      jump (m - 1) * numB (2 * (m - 1)) +
      (1 + X) ^ (2 * m) * (numB m).comp (X ^ 2) := by
    have hr := numB_even_recurrence (m - 1)
    simpa only [show 2 * (m - 1) + 2 = 2 * m by omega,
      show m - 1 + 1 = m by omega] using hr
  have hc := center_window (2 * (m - 1)) (by omega)
  have hstep := center_step (m - 1)
  rw [show 2 * (m - 1) + 2 = 2 * m by omega] at hstep
  have hq := jumpLength_two_le (m - 1)
  have hsm : 0 ≤ curvature ((1 + X : ℤ[X]) ^ (2 * m) * (numB m).comp (X ^ 2))
      ((center (2 * m) - 2 : ℕ) : ℤ) := by
    have h := smoothing_central_concavity m 2 (by omega) (Or.inr (by omega))
    have heq : (center (2 * m) : ℤ) - (2 : ℕ) = ((center (2 * m) - 2 : ℕ) : ℤ) := by omega
    rw [heq] at h
    exact h
  have hgeom : 0 ≤ curvature (jump (m - 1) * numB (2 * (m - 1)))
      ((center (2 * m) - 2 : ℕ) : ℤ) := by
    rcases Nat.even_or_odd (m - 1) with heven | hodd
    · have hq2 : jumpLength (m - 1) = 2 := jumpLength_of_even (m - 1) heven
      have hidx : center (2 * m) - 2 = center (2 * (m - 1)) - 1 := by omega
      rw [hidx]
      have hcore := geometric_core_lower_boundary_curvature (m - 1) (by omega) hq2
      have he := geometricCorrection_curvature_lower (m - 1) ((center (2 * (m - 1)) - 1 : ℕ) : ℤ)
      have ha := (amplitude_bounds (2 * (m - 1))).2
      have hp := three_power_twice_two (2 * (m - 1)) (by omega)
      rw [geometric_source_decomposition]
      change 0 ≤ curvature (uniform (2 * jumpLength (m - 1)) * residual (2 * (m - 1)) +
          geometricCorrection (m - 1)) _
      rw [curvature_add]
      linarith
    · have hdvd : 2 ∣ (m - 1) + 1 := by
        obtain ⟨r, hr⟩ := hodd
        exact ⟨r + 1, by omega⟩
      have hq4 : 4 ≤ jumpLength (m - 1) := by
        unfold jumpLength
        let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hv : 1 ≤ padicValNat 2 ((m - 1) + 1) :=
          one_le_padicValNat_of_dvd (by omega) hdvd
        have hpow : 2 ^ 1 ≤ 2 ^ padicValNat 2 ((m - 1) + 1) :=
          Nat.pow_le_pow_right (by omega) hv
        omega
      have hg := source_geometric_central_concavity (m - 1) (by omega)
        (center (2 * m) - 2) (by omega)
        (by omega)
      exact hg
  rw [hrec, curvature_add]
  exact add_nonneg hgeom hsm

def SecondBesideCenterLC (n : ℕ) : Prop :=
  (numB n).coeff (center n - 3) * (numB n).coeff (center n - 1) ≤
      ((numB n).coeff (center n - 2)) ^ 2 ∧
  (numB n).coeff (center n + 1) * (numB n).coeff (center n + 3) ≤
      ((numB n).coeff (center n + 2)) ^ 2

lemma secondBesideCenterLC_of_list (n : ℕ) (L : List ℕ) (he : listPoly L = numB n)
    (h : L[center n - 3]?.getD 0 * L[center n - 1]?.getD 0 ≤ (L[center n - 2]?.getD 0) ^ 2 ∧
      L[center n + 1]?.getD 0 * L[center n + 3]?.getD 0 ≤ (L[center n + 2]?.getD 0) ^ 2) :
    SecondBesideCenterLC n := by
  unfold SecondBesideCenterLC
  rw [← he]
  simp only [listPoly_coeff]
  exact_mod_cast h

set_option maxHeartbeats 0 in
lemma secondBesideCenterLC_even_le98 (m : ℕ) (hm : 3 ≤ m) (hhi : m ≤ 49) :
    SecondBesideCenterLC (2 * m) := by
  interval_cases m
  · exact secondBesideCenterLC_of_list 6 Bases.p006 Bases.numerator006 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 8 Bases.p008 Bases.numerator008 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 10 Bases.p010 Bases.numerator010 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 12 Bases.p012 Bases.numerator012 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 14 Bases.p014 Bases.numerator014 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 16 Bases.p016 Bases.numerator016 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 18 Bases.p018 Bases.numerator018 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 20 Bases.p020 Bases.numerator020 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 22 Bases.p022 Bases.numerator022 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 24 Bases.p024 Bases.numerator024 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 26 Bases.p026 Bases.numerator026 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 28 Bases.p028 Bases.numerator028 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 30 Bases.p030 Bases.numerator030 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 32 Bases.p032 Bases.numerator032 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 34 Bases.p034 Bases.numerator034 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 36 Bases.p036 Bases.numerator036 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 38 Bases.p038 Bases.numerator038 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 40 Bases.p040 Bases.numerator040 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 42 Bases.p042 Bases.numerator042 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 44 Bases.p044 Bases.numerator044 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 46 Bases.p046 Bases.numerator046 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 48 Bases.p048 Bases.numerator048 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 50 Bases.p050 Bases.numerator050 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 52 Bases.p052 Bases.numerator052 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 54 Bases.p054 Bases.numerator054 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 56 Bases.p056 Bases.numerator056 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 58 Bases.p058 Bases.numerator058 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 60 Bases.p060 Bases.numerator060 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 62 Bases.p062 Bases.numerator062 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 64 Bases.p064 Bases.numerator064 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 66 Bases.p066 Bases.numerator066 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 68 Bases.p068 Bases.numerator068 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 70 Bases.p070 Bases.numerator070 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 72 Bases.p072 Bases.numerator072 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 74 Bases.p074 Bases.numerator074 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 76 Bases.p076 Bases.numerator076 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 78 Bases.p078 Bases.numerator078 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 80 Bases.p080 Bases.numerator080 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 82 Bases.p082 Bases.numerator082 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 84 Bases.p084 Bases.numerator084 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 86 Bases.p086 Bases.numerator086 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 88 Bases.p088 Bases.numerator088 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 90 Bases.p090 Bases.numerator090 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 92 Bases.p092 Bases.numerator092 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 94 Bases.p094 Bases.numerator094 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 96 Bases.p096 Bases.numerator096 (by decide +kernel)
  · exact secondBesideCenterLC_of_list 98 centralBase098 centralBase098_source (by decide +kernel)

/-- Complete all-`n ≥ 6` second-beside-center log-concavity (Issue #28):
extends `BBFM.binaryLogConcavityBesideCenter` to offsets `center n - 2` and `center n + 2`
for every `n ≥ 6`. -/
theorem binaryLogConcavitySecondBesideCenter (n : ℕ) (hn : 6 ≤ n) :
    (numB n).coeff (center n - 3) * (numB n).coeff (center n - 1) ≤
        ((numB n).coeff (center n - 2)) ^ 2 ∧
    (numB n).coeff (center n + 1) * (numB n).coeff (center n + 3) ≤
        ((numB n).coeff (center n + 2)) ^ 2 := by
  rw [numB_even_part n, center_even_part n]
  set m := n / 2
  by_cases hsmall : m ≤ 49
  · exact secondBesideCenterLC_even_le98 m (by omega) hsmall
  · have hm50 : 50 ≤ m := by omega
    have hc := center_window (2 * m) (by omega)
    have hcurv := source_second_beside_center_concavity m hm50
    dsimp only [curvature] at hcurv
    rw [show ((center (2 * m) - 2 : ℕ) : ℤ) - 1 = ((center (2 * m) - 3 : ℕ) : ℤ) by omega,
      show ((center (2 * m) - 2 : ℕ) : ℤ) + 1 = ((center (2 * m) - 1 : ℕ) : ℤ) by omega,
      intCoeff_nat, intCoeff_nat, intCoeff_nat] at hcurv
    have hlo : (numB (2 * m)).coeff (center (2 * m) - 3) *
        (numB (2 * m)).coeff (center (2 * m) - 1) ≤
        ((numB (2 * m)).coeff (center (2 * m) - 2)) ^ 2 :=
      concavity_implies_turan _ _ _ (numB_nonneg _ _) (numB_nonneg _ _) (by omega)
    have hsh := numB_shape (2 * m) (by omega)
    have hs1 := hsh.symm (center (2 * m) + 1) (by omega)
    have hs2 := hsh.symm (center (2 * m) + 2) (by omega)
    have hs3 := hsh.symm (center (2 * m) + 3) (by omega)
    rw [show 2 * center (2 * m) - (center (2 * m) + 1) = center (2 * m) - 1 by omega] at hs1
    rw [show 2 * center (2 * m) - (center (2 * m) + 2) = center (2 * m) - 2 by omega] at hs2
    rw [show 2 * center (2 * m) - (center (2 * m) + 3) = center (2 * m) - 3 by omega] at hs3
    refine ⟨hlo, ?_⟩
    rw [hs1, hs2, hs3, mul_comm]
    exact hlo

/-! ### Part 3: Arbitrary-Parameter Geometric Power-Concavity (Issue #62) -/

lemma powerConcaveAt_of_concave_mono (p a b c : ℤ) (hp : 1 ≤ p)
    (hb : 0 ≤ b) (hab : a ≤ b) (hbc : b ≤ c) (hcurv : 0 ≤ 2 * b - a - c) :
    PowerConcaveAt p a b c := by
  unfold PowerConcaveAt
  have hid := power_defect_identity p a b c
  have h1 : 0 ≤ p * b * (2 * b - a - c) := mul_nonneg (mul_nonneg (by omega) hb) hcurv
  have h2 : 0 ≤ (p - 1) * (b - a) * (c - b) :=
    mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  linarith

lemma powerConcaveAt_of_right_le (p a b c c' : ℤ) (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcc' : c' ≤ c) (h : PowerConcaveAt p a b c) :
    PowerConcaveAt p a b c' := by
  unfold PowerConcaveAt at *
  have hcoef : 0 ≤ b + (p - 1) * a := by nlinarith
  nlinarith [mul_nonneg hcoef (sub_nonneg.mpr hcc')]

/-- Arbitrary-parameter geometric-source power-concavity transfer (Issue #62):
for every `m ≥ 49` and every `p ≥ 1`, `PowerConcave p (residual (2 * m))` implies
`PowerConcave (p + 1) (jump m * numB (2 * m))`. -/
theorem geometric_source_powerConcave (m : ℕ) (hm : 49 ≤ m) (p : ℤ) (hp : 1 ≤ p)
    (hR : PowerConcave p (residual (2 * m))) :
    PowerConcave (p + 1) (jump m * numB (2 * m)) := by
  have hsh := geometric_source_shape m (by omega)
  have hRsh : HasShape (residual (2 * m)) (2 * center (2 * m) - 1) :=
    (strong_even m (by omega)).residualShape
  have hc := center_window (2 * m) (by omega)
  have hstep := center_step m
  have hq := jumpLength_two_le m
  have hR0 : 0 < (residual (2 * m)).coeff 0 := residual_coeff_pos_even m (by omega) 0 (by omega)
  have hcore_pc : PowerConcave (p + 1) (residual (2 * m) * uniform (2 * jumpLength m)) :=
    uniform_preserves_powerConcave (residual (2 * m)) (2 * center (2 * m) - 1)
      (2 * jumpLength m) p hp (by omega) hRsh hR0 hR
  have hmul_comm : uniform (2 * jumpLength m) * residual (2 * m) =
      residual (2 * m) * uniform (2 * jumpLength m) := mul_comm _ _
  apply powerConcave_of_lower_half (p + 1) _ (2 * center (2 * m + 2)) hsh
  intro k hk
  have heq_low (j : ℕ) (hj : j < center (2 * m)) :
      (jump m * numB (2 * m)).coeff j =
        (residual (2 * m) * uniform (2 * jumpLength m)).coeff j := by
    rw [geometric_source_coeff_decomposition, geometricCorrection_coeff_low m j hj,
      add_zero, hmul_comm]
  by_cases hk0 : k = 0
  · subst hk0
    have hl1 : intCoeff (jump m * numB (2 * m)) (((0 : ℕ) : ℤ) - 1) = 0 := by
      simp [intCoeff]
    have hl2 : intCoeff (residual (2 * m) * uniform (2 * jumpLength m)) (((0 : ℕ) : ℤ) - 1) = 0 := by
      simp [intCoeff]
    have hm1 : intCoeff (jump m * numB (2 * m)) ((0 : ℕ) : ℤ) = (jump m * numB (2 * m)).coeff 0 :=
      intCoeff_nat _ 0
    have hm2 : intCoeff (residual (2 * m) * uniform (2 * jumpLength m)) ((0 : ℕ) : ℤ) =
        (residual (2 * m) * uniform (2 * jumpLength m)).coeff 0 := intCoeff_nat _ 0
    have hr1 : intCoeff (jump m * numB (2 * m)) (((0 : ℕ) : ℤ) + 1) = (jump m * numB (2 * m)).coeff 1 := by
      rw [show ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by norm_num, intCoeff_nat]
    have hr2 : intCoeff (residual (2 * m) * uniform (2 * jumpLength m)) (((0 : ℕ) : ℤ) + 1) =
        (residual (2 * m) * uniform (2 * jumpLength m)).coeff 1 := by
      rw [show ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) by norm_num, intCoeff_nat]
    have h0 := hcore_pc 0
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, hl2, hm2, hr2] at h0
    rw [hl1, hm1, hr1, heq_low 0 (by omega), heq_low 1 (by omega)]
    exact h0
  · have he1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    have he2 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [he1, he2, intCoeff_nat, intCoeff_nat, intCoeff_nat]
    by_cases hlow : k < center (2 * m) - 1
    · have h0 := hcore_pc (k : ℤ)
      rw [he1, he2, intCoeff_nat, intCoeff_nat, intCoeff_nat] at h0
      rw [heq_low (k - 1) (by omega), heq_low k (by omega), heq_low (k + 1) (by omega)]
      exact h0
    · by_cases hbd : k = center (2 * m) - 1
      · subst hbd
        rcases Nat.even_or_odd m with heven | hodd
        · have hcore := geometric_core_lower_boundary_curvature m hm (jumpLength_of_even m heven)
          have he := geometricCorrection_curvature_lower m ((center (2 * m) - 1 : ℕ) : ℤ)
          have ha := (amplitude_bounds (2 * m)).2
          have h32 := three_power_twice_two (2 * m) (by omega)
          have hcurv : 0 ≤ curvature (jump m * numB (2 * m)) ((center (2 * m) - 1 : ℕ) : ℤ) := by
            rw [geometric_source_decomposition]
            change 0 ≤ curvature (uniform (2 * jumpLength m) * residual (2 * m) +
              geometricCorrection m) _
            rw [curvature_add]
            linarith
          dsimp only [curvature] at hcurv
          rw [show ((center (2 * m) - 1 : ℕ) : ℤ) - 1 = ((center (2 * m) - 1 - 1 : ℕ) : ℤ) by omega,
            show ((center (2 * m) - 1 : ℕ) : ℤ) + 1 = ((center (2 * m) - 1 + 1 : ℕ) : ℤ) by omega,
            intCoeff_nat, intCoeff_nat, intCoeff_nat] at hcurv
          have hm1 := hsh.mono (center (2 * m) - 1 - 1) (by omega)
          rw [show center (2 * m) - 1 - 1 + 1 = center (2 * m) - 1 by omega] at hm1
          have hm2 := hsh.mono (center (2 * m) - 1) (by omega)
          exact powerConcaveAt_of_concave_mono (p + 1) _ _ _ (by omega)
            (hsh.nonneg _) hm1 hm2 hcurv
        · have h0 := hcore_pc ((center (2 * m) - 1 : ℕ) : ℤ)
          rw [show ((center (2 * m) - 1 : ℕ) : ℤ) - 1 = ((center (2 * m) - 1 - 1 : ℕ) : ℤ) by omega,
            show ((center (2 * m) - 1 : ℕ) : ℤ) + 1 = ((center (2 * m) - 1 + 1 : ℕ) : ℤ) by omega,
            intCoeff_nat, intCoeff_nat, intCoeff_nat] at h0
          rw [heq_low (center (2 * m) - 1 - 1) (by omega), heq_low (center (2 * m) - 1) (by omega)]
          have hhi : (jump m * numB (2 * m)).coeff (center (2 * m) - 1 + 1) ≤
              (residual (2 * m) * uniform (2 * jumpLength m)).coeff (center (2 * m) - 1 + 1) := by
            rw [geometric_source_coeff_decomposition, hmul_comm]
            have := geometricCorrection_nonpos_of_odd m (center (2 * m) - 1 + 1) hodd
            omega
          have ha_nn : 0 ≤ (residual (2 * m) * uniform (2 * jumpLength m)).coeff (center (2 * m) - 1 - 1) := by
            rw [← heq_low _ (by omega)]; exact hsh.nonneg _
          have hb_nn : 0 ≤ (residual (2 * m) * uniform (2 * jumpLength m)).coeff (center (2 * m) - 1) := by
            rw [← heq_low _ (by omega)]; exact hsh.nonneg _
          exact powerConcaveAt_of_right_le (p + 1) _ _ _ _ (by omega) ha_nn hb_nn hhi h0
      · have hcurv := source_geometric_central_concavity m hm k (by omega) (by omega)
        dsimp only [curvature] at hcurv
        rw [he1, he2, intCoeff_nat, intCoeff_nat, intCoeff_nat] at hcurv
        by_cases htop : k = center (2 * m + 2)
        · subst htop
          have hsym := hsh.symm (center (2 * m + 2) + 1) (by omega)
          rw [show 2 * center (2 * m + 2) - (center (2 * m + 2) + 1) =
            center (2 * m + 2) - 1 by omega] at hsym
          have hm1 := hsh.mono (center (2 * m + 2) - 1) (by omega)
          rw [show center (2 * m + 2) - 1 + 1 = center (2 * m + 2) by omega] at hm1
          unfold PowerConcaveAt
          rw [hsym]
          have hnn1 := hsh.nonneg (center (2 * m + 2) - 1)
          have hnn2 := hsh.nonneg (center (2 * m + 2))
          have hsq : 0 ≤ ((jump m * numB (2 * m)).coeff (center (2 * m + 2)) -
              (jump m * numB (2 * m)).coeff (center (2 * m + 2) - 1)) ^ 2 := sq_nonneg _
          have hdiff : 0 ≤ (jump m * numB (2 * m)).coeff (center (2 * m + 2)) ^ 2 -
              (jump m * numB (2 * m)).coeff (center (2 * m + 2) - 1) *
              (jump m * numB (2 * m)).coeff (center (2 * m + 2) - 1) := by nlinarith
          nlinarith [mul_nonneg (show 0 ≤ p + 1 by omega) hdiff]
        · have hm1 := hsh.mono (k - 1) (by omega)
          rw [show k - 1 + 1 = k by omega] at hm1
          have hm2 := hsh.mono k (by omega)
          exact powerConcaveAt_of_concave_mono (p + 1) _ _ _ (by omega)
            (hsh.nonneg _) hm1 hm2 hcurv

end Swarm.BBFM7CentralAndGeomPC
