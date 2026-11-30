import Swarm.Contributions.BBFM7RationalTranscendental

namespace Swarm.BBFM7.RationalTranscendental

/-- A purely rational test for an enclosure of the real logarithm.
    The proposed endpoints may be supplied by an untrusted search. -/
def logCheck (x l u : ℚ) (s n : ℕ) : Bool :=
  decide (0 < x ∧ 0 < n ∧ |l / (2 : ℚ)^s| ≤ 1 ∧
    |u / (2 : ℚ)^s| ≤ 1 ∧
    (expEval l s n).upper ≤ x ∧ x ≤ (expEval u s n).lower)

theorem logCheck_sound (x l u : ℚ) (s n : ℕ)
    (h : logCheck x l u s n = true) :
    (l : ℝ) ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (u : ℝ) := by
  unfold logCheck at h
  obtain ⟨hx, hn, hl, hu, hL, hU⟩ := of_decide_eq_true h
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have hL' : ((expEval l s n).upper : ℝ) ≤ (x : ℝ) := by exact_mod_cast hL
  have hU' : (x : ℝ) ≤ ((expEval u s n).lower : ℝ) := by exact_mod_cast hU
  exact ⟨(Real.le_log_iff_exp_le hx').2 ((upper_sound
    (expEval_sound l s n hl hn)).trans hL'),
    (Real.log_le_iff_le_exp hx').2 (hU'.trans (lower_sound
      (expEval_sound u s n hu hn)))⟩

def logOnePlusCheck (x l u : ℚ) (s n : ℕ) : Bool :=
  logCheck (1 + x) l u s n

theorem logOnePlusCheck_sound (x l u : ℚ) (s n : ℕ)
    (h : logOnePlusCheck x l u s n = true) :
    (l : ℝ) ≤ Real.log (1 + (x : ℝ)) ∧
    Real.log (1 + (x : ℝ)) ≤ (u : ℝ) := by
  have hh := logCheck_sound (1 + x) l u s n h
  push_cast at hh
  exact hh

/-- Cross multiplication avoids dividing by an approximate cosine. -/
def atanCross (x y : ℚ) (n : ℕ) : Ball :=
  (trigSmall y n).2.sub ((exactBall x).mul (trigSmall y n).1)

theorem atanCross_sound (x y : ℚ) (n : ℕ) (hy : |y| ≤ 1) (hn : 0 < n) :
    (atanCross x y n).Holds
      (Real.sin (y : ℝ) - (x : ℝ) * Real.cos (y : ℝ)) := by
  have hy' : |(y : ℝ)| ≤ 1 := by exact_mod_cast hy
  have h := trigSmall_sound y n hy' hn
  exact sub_sound h.2 (mul_sound (exact_sound x) h.1)

private theorem arctan_tan_small {y : ℝ} (hy : |y| ≤ 1) :
    Real.arctan (Real.tan y) = y := by
  have h := abs_le.mp hy
  apply Real.arctan_tan <;> linarith [Real.pi_gt_three, h.1, h.2]

theorem atanLower_sound (x y : ℚ) (n : ℕ)
    (hy : |y| ≤ 1) (hn : 0 < n) (h : (atanCross x y n).upper ≤ 0) :
    (y : ℝ) ≤ Real.arctan (x : ℝ) := by
  have hy' : |(y : ℝ)| ≤ 1 := by exact_mod_cast hy
  have h' : ((atanCross x y n).upper : ℝ) ≤ 0 := by exact_mod_cast h
  have hc := (upper_sound (atanCross_sound x y n hy hn)).trans h'
  have ht : Real.tan (y : ℝ) ≤ (x : ℝ) := by
    rw [Real.tan_eq_sin_div_cos]
    apply (div_le_iff₀ (Real.cos_pos_of_le_one hy')).2
    linarith
  simpa only [arctan_tan_small hy'] using Real.arctan_mono ht

theorem atanUpper_sound (x y : ℚ) (n : ℕ)
    (hy : |y| ≤ 1) (hn : 0 < n) (h : 0 ≤ (atanCross x y n).lower) :
    Real.arctan (x : ℝ) ≤ (y : ℝ) := by
  have hy' : |(y : ℝ)| ≤ 1 := by exact_mod_cast hy
  have h' : 0 ≤ ((atanCross x y n).lower : ℝ) := by exact_mod_cast h
  have hc := h'.trans (lower_sound (atanCross_sound x y n hy hn))
  have ht : (x : ℝ) ≤ Real.tan (y : ℝ) := by
    rw [Real.tan_eq_sin_div_cos]
    apply (le_div_iff₀ (Real.cos_pos_of_le_one hy')).2
    linarith
  simpa only [arctan_tan_small hy'] using Real.arctan_mono ht

def atanSmallCheck (x l u : ℚ) (n : ℕ) : Bool :=
  decide (0 < n ∧ |l| ≤ 1 ∧ |u| ≤ 1 ∧
    (atanCross x l n).upper ≤ 0 ∧ 0 ≤ (atanCross x u n).lower)

theorem atanSmallCheck_sound (x l u : ℚ) (n : ℕ)
    (h : atanSmallCheck x l u n = true) :
    (l : ℝ) ≤ Real.arctan (x : ℝ) ∧ Real.arctan (x : ℝ) ≤ (u : ℝ) := by
  unfold atanSmallCheck at h
  obtain ⟨hn, hl, hu, hL, hU⟩ := of_decide_eq_true h
  exact ⟨atanLower_sound x l n hl hn hL, atanUpper_sound x u n hu hn hU⟩

/-- Rational endpoints for the half-pi constant from the pinned mathlib. -/
def halfPiLo : ℚ := 314159265358979323846 / 200000000000000000000
def halfPiHi : ℚ := 314159265358979323847 / 200000000000000000000

theorem halfPi_bounds :
    (halfPiLo : ℝ) ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ (halfPiHi : ℝ) := by
  constructor
  · unfold halfPiLo
    push_cast
    linarith [Real.pi_gt_d20]
  · unfold halfPiHi
    push_cast
    linarith [Real.pi_lt_d20]

/-- Reciprocal reduction covers arbitrarily large positive arguments,
    without ever evaluating tangent near a pole. -/
theorem atanReciprocal_sound (x l u : ℚ) (n : ℕ) (hx : 0 < x)
    (h : atanSmallCheck x⁻¹ l u n = true) :
    ((halfPiLo - u : ℚ) : ℝ) ≤ Real.arctan (x : ℝ) ∧
    Real.arctan (x : ℝ) ≤ ((halfPiHi - l : ℚ) : ℝ) := by
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have hh := atanSmallCheck_sound x⁻¹ l u n h
  push_cast at hh ⊢
  rw [Real.arctan_inv_of_pos hx'] at hh
  exact ⟨by linarith [halfPi_bounds.1, hh.2],
    by linarith [halfPi_bounds.2, hh.1]⟩

theorem atanReflection_sound {x l u : ℚ}
    (h : (l : ℝ) ≤ Real.arctan (x : ℝ) ∧ Real.arctan (x : ℝ) ≤ (u : ℝ)) :
    ((-u : ℚ) : ℝ) ≤ Real.arctan ((-x : ℚ) : ℝ) ∧
    Real.arctan ((-x : ℚ) : ℝ) ≤ ((-l : ℚ) : ℝ) := by
  push_cast
  rw [Real.arctan_neg]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

def sqrtCheck (x l u : ℚ) : Bool :=
  decide (0 ≤ x ∧ 0 ≤ l ∧ 0 ≤ u ∧ l^2 ≤ x ∧ x ≤ u^2)

theorem sqrtCheck_sound (x l u : ℚ) (h : sqrtCheck x l u = true) :
    (l : ℝ) ≤ Real.sqrt (x : ℝ) ∧ Real.sqrt (x : ℝ) ≤ (u : ℝ) := by
  unfold sqrtCheck at h
  obtain ⟨hx, hl, hu, hL, hU⟩ := of_decide_eq_true h
  have hx' : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have hl' : 0 ≤ (l : ℝ) := by exact_mod_cast hl
  have hu' : 0 ≤ (u : ℝ) := by exact_mod_cast hu
  have hL' : (l : ℝ)^2 ≤ (x : ℝ) := by exact_mod_cast hL
  have hU' : (x : ℝ) ≤ (u : ℝ)^2 := by exact_mod_cast hU
  have hs := Real.sq_sqrt hx'
  have hnon := Real.sqrt_nonneg (x : ℝ)
  constructor
  · by_contra! hbad
    have hp := mul_pos (sub_pos.mpr hbad) (show 0 < (l : ℝ) + Real.sqrt (x : ℝ) by linarith)
    nlinarith
  · by_contra! hbad
    have hp := mul_pos (sub_pos.mpr hbad) (show 0 < Real.sqrt (x : ℝ) + (u : ℝ) by linarith)
    nlinarith

end Swarm.BBFM7.RationalTranscendental
