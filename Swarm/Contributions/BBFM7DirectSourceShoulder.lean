import Swarm.Contributions.BBFM7AllDepthFourierTail

/-!
Direct-source low-row shoulder support. The unit factors need not be
deleted when proving the original numerator curvature. Consequently the
first retained dyadic scale may be the root itself. The new relative
level lemma avoids falsely treating real levels as possibly absent when
lambda <= 1/4. This module is not a proof of the continuous curvature
acceptance certificate.
-/

open Polynomial BinaryResearch
open Swarm.BBFM7.LiteralDyadicPaths

namespace Swarm.BBFM7.DirectSourceShoulder
open Swarm.BBFM7.AllDepthFourierTail

/-- The actual dyadic pivot satisfies u > 1/2. Under the lower-row
threshold lambda <= 1/4, the pivot is at least scale four. -/
theorem pivot_ge_two (lam : ℝ) (h : ℕ)
    (hlam : lam ≤ 1/4) (hu : 1/2 < lam * (2:ℝ)^h) : 2 ≤ h := by
  by_contra! hn
  have hh : h = 0 ∨ h = 1 := by omega
  rcases hh with h0 | h1
  · rw [h0] at hu
    norm_num at hu
    linarith
  · rw [h1] at hu
    norm_num at hu
    linarith

/-- The mesh labels i=0,...,18 denote relative levels j=i-12.
Every i>=10 corresponds to an actual nonnegative dyadic exponent,
even when a continuous lambda interval crosses a possible pivot.
The exact scaled equality identifies its literal real parameter. -/
theorem guaranteed_relative_level (lam : ℝ) (h i : ℕ)
    (hlam : lam ≤ 1/4) (hu : 1/2 < lam * (2:ℝ)^h)
    (hi : 10 ≤ i) :
    12 ≤ h+i ∧
      lam*(2:ℝ)^(h+i-12)*(2:ℝ)^12 =
        (lam*(2:ℝ)^h)*(2:ℝ)^i := by
  have hh := pivot_ge_two lam h hlam hu
  have hs : 12 ≤ h+i := by omega
  refine ⟨hs, ?_⟩
  calc
    _ = lam*((2:ℝ)^(h+i-12)*(2:ℝ)^12) := by ring
    _ = lam*(2:ℝ)^(h+i) := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    _ = _ := by rw [pow_add]; ring

/-- The count calculation N/t for a present relative scale is the
original row capacity divided by the actual integral dyadic stride. -/
theorem capacity_ratio (m e : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    ((m:ℝ)*lam)/(lam*(2:ℝ)^e) = (m:ℝ)/(2:ℝ)^e := by
  have hp : (2:ℝ)^e ≠ 0 := by positivity
  field_simp [hlam.ne', hp]

/-- No root deletion: apply the verified arbitrary-depth suffix
theorem directly to the literal full path law. This extends its
source endpoint from theta <= 1/4 to theta <= 1/2, without a new
selected-scale hypothesis or a previous-row curvature premise. -/
theorem source_small_angle_through_half (d m : ℕ)
    (hd : m < 2^(d+1)) (lam theta : ℝ)
    (hl : 0 ≤ lam) (hlt : lam ≤ theta/8) (hth : 0 < theta)
    (hhi : theta ≤ 1/2) (hlarge : 128 ≤ (m:ℝ)*theta) :
    ‖evalC (circle lam theta) (numB (2*m))‖ ≤
      prefactor m theta * evalR (radius lam) (numB (2*m)) := by
  have hc : (m:ℝ) < ((m:ℝ)+1)*((1:ℕ):ℝ) := by norm_num
  have hx : theta*((1:ℕ):ℝ) ≤ 1/2 := by simpa using hhi
  have h := suffix_small_angle m lam theta hl hlt hth hlarge
    (d+1) m m 1 hd le_rfl hc hx
  rwa [paths_eq_numB (d+1) m hd] at h

/-- Monotone uniform volume bound for a proposed high-arc estimate
of 2 exp(-m/30). This only pays the scalar tail, not the high-arc
characteristic-function bound itself. -/
theorem high_volume_2048 (m : ℝ) (hm : 2048 ≤ m) :
    m^3 * Real.exp (-m/30) ≤ (2048:ℝ)^3 * Real.exp (-2048/30) := by
  have h : m/2048 ≤ Real.exp ((m-2048)/90) := by
    linarith only [hm, Real.add_one_le_exp ((m-2048)/90)]
  have h3 := pow_le_pow_left₀ (show 0 ≤ m/2048 by positivity) h 3
  rw [← Real.exp_nat_mul] at h3
  have h3' : m^3 ≤ (2048:ℝ)^3 * Real.exp ((m-2048)/30) := by
    rw [div_pow] at h3
    have hh := (div_le_iff₀ (by norm_num : 0 < (2048:ℝ)^3)).mp h3
    have hexp : ((3:ℕ):ℝ)*((m-2048)/90) = (m-2048)/30 := by ring
    rw [hexp] at hh
    simpa [mul_comm] using hh
  calc
    _ ≤ ((2048:ℝ)^3 * Real.exp ((m-2048)/30))*Real.exp (-m/30) :=
      mul_le_mul_of_nonneg_right h3' (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      ring_nf

private lemma exp_seven_tenths_gt_two : (2:ℝ) < Real.exp (7/10) := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ (7:ℝ)/10 by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Even the deliberately crude beta-volume m^3 is affordable at
the new row cutoff. Both the density and curvature integrals use
this pad once the high-arc characteristic bound is established. -/
theorem high_tail_scalar_2048 (m : ℝ) (hm : 2048 ≤ m) :
    2*m^3*Real.exp (-m/30) < 1/10^11 := by
  have hp : (2:ℝ)^97 ≤ (Real.exp (7/10))^97 :=
    pow_le_pow_left₀ (by norm_num) exp_seven_tenths_gt_two.le _
  rw [← Real.exp_nat_mul] at hp
  have hE : Real.exp (-(2048:ℝ)/30) < 1/(2:ℝ)^97 := by
    have he : Real.exp ((97:ℝ)*(7/10)) < Real.exp (2048/30) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hb := hp.trans_lt he
    rw [show -(2048:ℝ)/30 = -(2048/30) by ring, Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) hb
  calc
    _ = 2*(m^3*Real.exp (-m/30)) := by ring
    _ ≤ 2*((2048:ℝ)^3*Real.exp (-2048/30)) :=
      mul_le_mul_of_nonneg_left (high_volume_2048 m hm) (by norm_num)
    _ < 2*((2048:ℝ)^3*(1/(2:ℝ)^97)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hE (by norm_num)) (by norm_num)
    _ < _ := by norm_num

end Swarm.BBFM7.DirectSourceShoulder

#print axioms Swarm.BBFM7.DirectSourceShoulder.guaranteed_relative_level
#print axioms Swarm.BBFM7.DirectSourceShoulder.source_small_angle_through_half
#print axioms Swarm.BBFM7.DirectSourceShoulder.high_tail_scalar_2048
