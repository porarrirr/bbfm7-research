import Swarm.Contributions.BBFM7RationalInterval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Swarm.BBFM7.RationalInterval

open scoped BigOperators

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.unusedVariables false
open Set

def atanPoly (n : ℕ) (q : ℚ) : ℚ :=
  ∑ i ∈ Finset.range n, (-1:ℚ)^i*q^(2*i+1)/(2*i+1:ℚ)

def atanSmall (n : ℕ) (q : ℚ) : Box :=
  around (atanPoly n q) (|q|^(2*n+1))

private theorem signed_geometric (n : ℕ) (x : ℝ) :
    (1+x^2)*(∑ i ∈ Finset.range n, (-1:ℝ)^i*x^(2*i)) =
      1-(-1:ℝ)^n*x^(2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    rw [show 2*(n+1) = 2*n+2 by omega, pow_add]
    ring

private theorem atan_remainder_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ => Real.arctan y -
        ∑ i ∈ Finset.range n, (-1:ℝ)^i*y^(2*i+1)/(2*i+1:ℝ))
      ((-1:ℝ)^n*x^(2*n)/(1+x^2)) x := by
  have hsum : HasDerivAt
      (fun y : ℝ => ∑ i ∈ Finset.range n, (-1:ℝ)^i*y^(2*i+1)/(2*i+1:ℝ))
      (∑ i ∈ Finset.range n, (-1:ℝ)^i*x^(2*i)) x := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hi : (2*(i:ℝ)+1) ≠ 0 := by positivity
    have hd := (((hasDerivAt_pow (2*i+1) x).const_mul ((-1:ℝ)^i)).div_const (2*(i:ℝ)+1))
    apply hd.congr_deriv
    have hsub : 2*i+1-1 = 2*i := by omega
    have hcast : ((2*i+1:ℕ):ℝ) = 2*(i:ℝ)+1 := by norm_num
    rw [hsub, hcast]
    field_simp [hi]
  apply ((Real.hasDerivAt_arctan x).sub hsum).congr_deriv
  have hden : 0 < 1+x^2 := by positivity
  have hg := signed_geometric n x
  field_simp [hden.ne'] <;> linarith only [hg]

/-- A finite, kernel-proved arctan remainder, not an approximation
assumption. The deliberately loose bound suffices after range reduction. -/
theorem atanSmall_sound (n : ℕ) (q : ℚ) :
    Contains (atanSmall n q) (Real.arctan (q:ℝ)) := by
  let x : ℝ := q
  let F (y : ℝ) := Real.arctan y -
    ∑ i ∈ Finset.range n, (-1:ℝ)^i*y^(2*i+1)/(2*i+1:ℝ)
  let F' (y : ℝ) := (-1:ℝ)^n*y^(2*n)/(1+y^2)
  have A (y : ℝ) : HasDerivAt F (F' y) y := atan_remainder_deriv n y
  have B (y : ℝ) (hy : y ∈ Icc (-|x|) |x|) : ‖F' y‖ ≤ |x|^(2*n) := by
    have hy' : |y| ≤ |x| := abs_le.mpr hy
    have hd : 1 ≤ 1+y^2 := le_add_of_nonneg_right (sq_nonneg y)
    calc
      _ = |y|^(2*n)/(1+y^2) := by
        simp [F', Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
          abs_of_nonneg (show 0 ≤ 1+y^2 by positivity)]
      _ ≤ |y|^(2*n) := div_le_self (by positivity) hd
      _ ≤ _ := by gcongr
  have C : ‖F x-F 0‖ ≤ |x|^(2*n)*‖x-0‖ :=
    (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (A y).hasDerivWithinAt) B
      (by simp) (by simp [le_abs_self, neg_le, neg_le_abs x])
  have h0 : F 0 = 0 := by
    unfold F
    simp
  unfold atanSmall
  apply around_sound
  unfold atanPoly
  push_cast
  rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at C
  simpa [pow_succ, F, x] using C

/-- Reduce the positive unit interval to arguments in [0,1/2]. -/
def atanUnit (n : ℕ) (q : ℚ) : Box :=
  if q ≤ 1/2 then atanSmall n q
  else add (atanSmall n (1/2)) (atanSmall n ((q-1/2)/(1+q/2)))

theorem atanUnit_sound (n : ℕ) (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Contains (atanUnit n q) (Real.arctan (q:ℝ)) := by
  unfold atanUnit
  split
  · exact atanSmall_sound n q
  · rename_i h
    have hq0' : (0:ℝ) ≤ q := by exact_mod_cast hq0
    have hq1' : (q:ℝ) ≤ 1 := by exact_mod_cast hq1
    have hq2q : (1/2:ℚ) < q := lt_of_not_ge h
    have hq2' : ((1/2:ℚ):ℝ) < (q:ℝ) := by exact_mod_cast hq2q
    let r : ℝ := ((q:ℝ)-1/2)/(1+(q:ℝ)/2)
    have hd : 0 < 1+(q:ℝ)/2 := by linarith
    have hr0 : 0 ≤ r := div_nonneg (by linarith) hd.le
    have hr1 : r ≤ 1/2 := by
      dsimp [r]
      exact (div_le_iff₀ hd).2 (by linarith)
    have hm : (1/2:ℝ)*r < 1 := by linarith
    have he : ((1/2:ℝ)+r)/(1-(1/2:ℝ)*r) = (q:ℝ) := by
      have hd' : 1-(1/2:ℝ)*r ≠ 0 := by linarith
      apply (div_eq_iff hd').2
      dsimp [r]
      field_simp [hd.ne'] <;> ring
    have hh := add_sound (atanSmall_sound n (1/2))
      (atanSmall_sound n ((q-1/2)/(1+q/2)))
    push_cast at hh
    change Contains _ (Real.arctan (1/2)+Real.arctan r) at hh
    rw [Real.arctan_add hm, he] at hh
    exact hh

/-- Machin's elementary identity pi/4 = atan(1/2)+atan(1/3) gives an
arbitrary-precision rational enclosure without a trusted value of pi. -/
def halfPi (n : ℕ) : Box :=
  mul (point 2) (add (atanSmall n (1/2)) (atanSmall n (1/3)))

theorem halfPi_sound (n : ℕ) : Contains (halfPi n) (Real.pi/2) := by
  have h := mul_sound (point_sound (2:ℚ))
    (add_sound (atanSmall_sound n (1/2)) (atanSmall_sound n (1/3)))
  norm_num at h
  have he : Real.arctan (1/2)+Real.arctan (1/3) = Real.pi/4 := by
    simpa only [one_div] using Real.arctan_inv_2_add_arctan_inv_3
  rw [he] at h
  have he' : (2:ℝ)*(Real.pi/4)=Real.pi/2 := by ring
  rw [he'] at h
  exact h

def atanPositive (n : ℕ) (q : ℚ) : Box :=
  if q ≤ 1 then atanUnit n q else sub (halfPi n) (atanUnit n (1/q))

theorem atanPositive_sound (n : ℕ) (q : ℚ) (hq : 0 ≤ q) :
    Contains (atanPositive n q) (Real.arctan (q:ℝ)) := by
  unfold atanPositive
  split
  · rename_i h
    exact atanUnit_sound n q hq h
  · rename_i h
    have hq' : 1 < q := lt_of_not_ge h
    have hq0 : 0 < q := by linarith
    have hu0 : 0 ≤ 1/q := by positivity
    have hu1 : 1/q ≤ 1 := (div_le_iff₀ hq0).2 (by linarith)
    have hh := sub_sound (halfPi_sound n) (atanUnit_sound n (1/q) hu0 hu1)
    have hqr : (0:ℝ) < q := by exact_mod_cast hq0
    push_cast at hh
    have hinv : Real.arctan (1/(q:ℝ)) = Real.pi/2 - Real.arctan (q:ℝ) := by
      rw [one_div]
      exact Real.arctan_inv_of_pos hqr
    rw [hinv] at hh
    have he : Real.pi/2-(Real.pi/2-Real.arctan (q:ℝ)) = Real.arctan (q:ℝ) := by ring
    rwa [he] at hh

def atanPoint (p n : ℕ) (q : ℚ) : Box :=
  roundBox (if 0 ≤ q then atanPositive n q else neg (atanPositive n (-q))) p

theorem atanPoint_sound (p n : ℕ) (q : ℚ) :
    Contains (atanPoint p n q) (Real.arctan (q:ℝ)) := by
  unfold atanPoint
  apply round_sound
  split
  · rename_i h
    exact atanPositive_sound n q h
  · rename_i h
    have hn : 0 ≤ -q := by linarith
    have hh := neg_sound (atanPositive_sound n (-q) hn)
    simpa only [Rat.cast_neg, Real.arctan_neg, neg_neg] using hh

theorem atanBox_sound (p n : ℕ) (a : Box) (x : ℝ) (ha : Contains a x) :
    Contains (hull (atanPoint p n a.lo) (atanPoint p n a.hi)) (Real.arctan x) :=
  ⟨(atanPoint_sound p n a.lo).1.trans (Real.arctan_mono ha.1),
   (Real.arctan_mono ha.2).trans (atanPoint_sound p n a.hi).2⟩

end Swarm.BBFM7.RationalInterval
