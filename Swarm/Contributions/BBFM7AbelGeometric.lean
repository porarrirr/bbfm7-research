import Mathlib.Tactic

/-!
# Abel compensation for even-geometric windows

The staircase is the coefficient kernel of (1 + X² + ... + X^(2L-2))/(1-X).
Unlike that staircase itself, its cumulative kernel compensates all ordered
staircase minors. The results here isolate this mechanism without source-specific
curvature assumptions. They do not establish the terminal BBFM7 theorem.
-/

namespace Swarm.BBFM7.AbelGeometric

open Finset

def stair (L z : ℤ) : ℤ := max 0 (min L (z / 2 + 1))

def ramp (L z : ℤ) : ℤ :=
  if z < 0 then 0 else
  if z < 2 * L - 2 then (z / 2 + 1) * ((z + 1) / 2 + 1)
  else L * (z - L + 2)

theorem stair_nonneg (L z : ℤ) : 0 ≤ stair L z := by
  exact le_max_left _ _

theorem stair_of_neg (L z : ℤ) (hz : z < 0) : stair L z = 0 := by
  unfold stair
  apply max_eq_left
  exact (min_le_right _ _).trans (by omega)

theorem ramp_nonneg (L z : ℤ) (hL : 1 ≤ L) : 0 ≤ ramp L z := by
  unfold ramp
  split_ifs with hz hb
  · exact le_rfl
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

private theorem stair_uncapped (L z : ℤ) (hz : 0 ≤ z)
    (h : z / 2 + 1 ≤ L) : stair L z = z / 2 + 1 := by
  simp [stair, min_eq_right h, max_eq_right (show 0 ≤ z / 2 + 1 by omega)]

private theorem stair_capped (L z : ℤ) (hL : 1 ≤ L)
    (h : L ≤ z / 2 + 1) : stair L z = L := by
  simp [stair, min_eq_left h, max_eq_right (show 0 ≤ L by omega)]

/-- The closed form for the cumulative staircase, including both boundaries. -/
theorem ramp_step (L z : ℤ) (hL : 1 ≤ L) :
    ramp L (z + 1) = ramp L z + stair L (z + 1) := by
  by_cases hz : z < 0
  · by_cases hz1 : z + 1 < 0
    · simp [ramp, hz, hz1, stair_of_neg L (z + 1) hz1]
    · have he : z = -1 := by omega
      subst z
      have hw : stair L 0 = 1 := by
        simpa using stair_uncapped L 0 (by omega) (by omega)
      by_cases h : L = 1
      · subst L
        norm_num [ramp, stair]
      · have hcut : (0 : ℤ) < 2 * L - 2 := by omega
        norm_num [ramp, hcut, hw]
        intro hle
        omega
  · have hz1 : ¬ z + 1 < 0 := by omega
    by_cases hcut : z < 2 * L - 2
    · by_cases hcut1 : z + 1 < 2 * L - 2
      · have hw := stair_uncapped L (z + 1) (by omega) (by omega)
        simp only [ramp, ite_eq_right hz, ite_eq_right hz1, ite_eq_left hcut, ite_eq_left hcut1, hw]
        by_cases hpar : z % 2 = 0
        · have h1 : (z + 1) / 2 = z / 2 := by omega
          have h2 : (z + 1 + 1) / 2 = z / 2 + 1 := by omega
          rw [h1, h2]
          ring
        · have h1 : (z + 1) / 2 = z / 2 + 1 := by omega
          have h2 : (z + 1 + 1) / 2 = z / 2 + 1 := by omega
          rw [h1, h2]
          ring
      · have hw := stair_capped L (z + 1) hL (by omega)
        have h1 : z / 2 + 1 = L - 1 := by omega
        have h2 : (z + 1) / 2 + 1 = L := by omega
        have h3 : z + 1 - L + 2 = L := by omega
        simp only [ramp, ite_eq_right hz, ite_eq_right hz1, ite_eq_left hcut, ite_eq_right hcut1,
          hw, h1, h2, h3]
        ring
    · have hcut1 : ¬ z + 1 < 2 * L - 2 := by omega
      have hw := stair_capped L (z + 1) hL (by omega)
      simp only [ramp, ite_eq_right hz, ite_eq_right hz1, ite_eq_right hcut, ite_eq_right hcut1, hw]
      ring

/-- All ordered staircase-versus-cumulative minors have the favorable sign.
This holds for arbitrary length, including the unsaturated even/odd regime. -/
theorem ordered_stair_ramp (L s n : ℤ) (hL : 1 ≤ L) (hsn : s < n) :
    stair L (n + 1) * ramp L s ≤ stair L n * ramp L (s + 1) := by
  by_cases hs : s < 0
  · simp only [ramp, ite_eq_left hs, mul_zero]
    exact mul_nonneg (stair_nonneg _ _) (ramp_nonneg _ _ hL)
  · have hn : 0 ≤ n := by omega
    by_cases he : stair L (n + 1) = stair L n
    · rw [he, ramp_step L s hL, mul_add]
      exact le_add_of_nonneg_right (mul_nonneg (stair_nonneg _ _) (stair_nonneg _ _))
    · have hp : n % 2 = 1 := by
        by_contra h
        have hd : (n + 1) / 2 = n / 2 := by omega
        exact he (by simp [stair, hd])
      have hu : n / 2 + 1 < L := by
        by_contra h
        have h1 := stair_capped L n hL (by omega)
        have h2 := stair_capped L (n + 1) hL (by omega)
        exact he (h2.trans h1.symm)
      have hw := stair_uncapped L n hn (by omega)
      have hwn : stair L (n + 1) = n / 2 + 2 := by
        rw [stair_uncapped L (n + 1) (by omega) (by omega)]
        omega
      have hcut : s < 2 * L - 2 := by omega
      have hws := stair_uncapped L (s + 1) (by omega) (by omega)
      have hrs : ramp L s = (s / 2 + 1) * ((s + 1) / 2 + 1) := by
        simp [ramp, hs, hcut]
      have hbound : ramp L s ≤ (n / 2 + 1) * stair L (s + 1) := by
        rw [hrs, hws]
        exact mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [hw, hwn, ramp_step L s hL]
      nlinarith only [hbound]

def convolve (I : Finset ℤ) (w u : ℤ → ℤ) (k : ℤ) : ℤ :=
  ∑ i ∈ I, u i * w (k - i)

/-- Finite-sum compensation: the positive atoms precede every nonzero
negative-tail increment. No sign assertion about an individual staircase
minor is required. -/
theorem ordered_compensation (L k : ℤ) (hL : 1 ≤ L)
    (I J : Finset ℤ) (u c : ℤ → ℤ)
    (hu : ∀ i ∈ I, 0 ≤ u i) (hc : ∀ j ∈ J, 0 ≤ c j)
    (hord : ∀ i ∈ I, ∀ j ∈ J, 0 < u i → 0 < c j → i < j) :
    convolve I (stair L) u (k + 1) * convolve J (ramp L) c k ≤
      convolve I (stair L) u k * convolve J (ramp L) c (k + 1) := by
  unfold convolve
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  apply Finset.sum_le_sum
  intro i hi
  by_cases h1 : u i = 0
  · simp [h1]
  by_cases h2 : c j = 0
  · simp [h2]
  have hij := hord i hi j hj (lt_of_le_of_ne (hu i hi) (Ne.symm h1))
    (lt_of_le_of_ne (hc j hj) (Ne.symm h2))
  have h := ordered_stair_ramp L (k - j) (k - i) hL (by omega)
  have hmul := mul_le_mul_of_nonneg_left h (mul_nonneg (hu i hi) (hc j hj))
  rw [show k - j + 1 = k + 1 - j by ring,
    show k - i + 1 = k + 1 - i by ring] at hmul
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul

theorem ramp_convolve_step (L k : ℤ) (hL : 1 ≤ L) (J : Finset ℤ)
    (c : ℤ → ℤ) (hc : ∀ j ∈ J, 0 ≤ c j) :
    convolve J (ramp L) c k ≤ convolve J (ramp L) c (k + 1) := by
  unfold convolve
  apply Finset.sum_le_sum
  intro j hj
  rw [show k + 1 - j = k - j + 1 by ring, ramp_step L (k-j) hL]
  rw [mul_add]
  exact le_add_of_nonneg_right (mul_nonneg (hc j hj) (stair_nonneg _ _))

/-- At a balanced comparison threshold the compensated earlier determinant
is nonnegative. The split identities are supplied by ordinary Abel summation. -/
theorem determinant_of_abel_split (L k : ℤ) (hL : 1 ≤ L)
    (I J : Finset ℤ) (u c F : ℤ → ℤ)
    (hu : ∀ i ∈ I, 0 ≤ u i) (hc : ∀ j ∈ J, 0 ≤ c j)
    (hord : ∀ i ∈ I, ∀ j ∈ J, 0 < u i → 0 < c j → i < j)
    (hbal : convolve I (stair L) u (k+1) = convolve J (ramp L) c (k+1))
    (hsplit : F k ^ 2 - F (k-1) * F (k+1) =
      convolve I (stair L) u k - convolve J (ramp L) c k) :
    F (k-1) * F (k+1) ≤ F k ^ 2 := by
  have h := ordered_compensation L k hL I J u c hu hc hord
  rw [hbal] at h
  have hv : 0 ≤ convolve J (ramp L) c (k+1) := by
    unfold convolve
    exact Finset.sum_nonneg fun j hj => mul_nonneg (hc j hj) (ramp_nonneg _ _ hL)
  have hu0 : 0 ≤ convolve I (stair L) u k := by
    unfold convolve
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hu i hi) (stair_nonneg _ _)
  by_cases hz : convolve J (ramp L) c (k+1) = 0
  · have hm := ramp_convolve_step L k hL J c hc
    linarith only [hm, hz, hu0, hsplit]
  · have hpos := lt_of_le_of_ne hv (Ne.symm hz)
    have hcomp : convolve J (ramp L) c k ≤ convolve I (stair L) u k := by
      by_contra! hb
      have hbad := mul_pos hpos (sub_pos.mpr hb)
      nlinarith only [h, hbad]
    linarith only [hcomp, hsplit]

end Swarm.BBFM7.AbelGeometric
