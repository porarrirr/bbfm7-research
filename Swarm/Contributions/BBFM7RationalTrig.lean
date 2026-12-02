import Swarm.Contributions.BBFM7RationalInterval
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Complex.BigOperators

namespace Swarm.BBFM7.RationalInterval

open scoped BigOperators

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.unusedVariables false

/-- The rational real and imaginary components of I^n. -/
def iPower : ℕ → ℚ × ℚ
  | 0 => (1,0)
  | n+1 => (-(iPower n).2, (iPower n).1)

theorem iPower_sound (n : ℕ) :
    (Complex.I^n).re = ((iPower n).1:ℝ) ∧
    (Complex.I^n).im = ((iPower n).2:ℝ) := by
  induction n with
  | zero => simp [iPower]
  | succ n ih =>
    simp [iPower, pow_succ, Complex.mul_re, Complex.mul_im, ih.1, ih.2]

def cosPoly (n : ℕ) (q : ℚ) : ℚ :=
  ∑ i ∈ Finset.range n, q^i*(iPower i).1/(i.factorial:ℚ)
def sinPoly (n : ℕ) (q : ℚ) : ℚ :=
  ∑ i ∈ Finset.range n, q^i*(iPower i).2/(i.factorial:ℚ)

def trigSmall (n : ℕ) (q : ℚ) : Box × Box :=
  (around (cosPoly n q) (expErr n q), around (sinPoly n q) (expErr n q))

/-- Simultaneous small-angle enclosure obtained from the genuine complex
exponential remainder, projecting onto the two real coordinates. -/
theorem trigSmall_sound (n : ℕ) (q : ℚ) (hn : 0 < n) (hq : |q| ≤ 1) :
    Contains (trigSmall n q).1 (Real.cos (q:ℝ)) ∧
    Contains (trigSmall n q).2 (Real.sin (q:ℝ)) := by
  let z : ℂ := ((q:ℝ):ℂ)*Complex.I
  have hnorm : ‖z‖ = |(q:ℝ)| := by simp [z, norm_mul, Real.norm_eq_abs]
  have hz : ‖z‖ ≤ 1 := by
    rw [hnorm]
    exact_mod_cast hq
  let S : ℂ := ∑ i ∈ Finset.range n, z^i/(i.factorial:ℂ)
  have hbound : ‖Complex.exp z-S‖ ≤ (expErr n q:ℝ) := by
    unfold expErr
    push_cast
    rw [← hnorm, div_eq_mul_inv]
    have hb := Complex.exp_bound hz hn
    rw [Nat.cast_succ] at hb
    exact hb
  have hc : S.re = (cosPoly n q:ℝ) := by
    unfold S cosPoly
    push_cast
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.div_natCast_re]
    simp only [z, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, (iPower_sound i).1]
  have hs : S.im = (sinPoly n q:ℝ) := by
    unfold S sinPoly
    push_cast
    rw [Complex.im_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.div_natCast_im]
    simp only [z, mul_pow, ← Complex.ofReal_pow, Complex.im_ofReal_mul, (iPower_sound i).2]
  unfold trigSmall
  constructor
  · apply around_sound
    have h := (Complex.abs_re_le_norm (Complex.exp z-S)).trans hbound
    simpa only [Complex.sub_re, z, Complex.exp_ofReal_mul_I_re, hc] using h
  · apply around_sound
    have h := (Complex.abs_im_le_norm (Complex.exp z-S)).trans hbound
    simpa only [Complex.sub_im, z, Complex.exp_ofReal_mul_I_im, hs] using h

def clipUnit (a : Box) : Box := ⟨max (-1) a.lo, min 1 a.hi⟩

theorem clipUnit_sound {a : Box} {x : ℝ} (ha : Contains a x)
    (hl : -1 ≤ x) (hu : x ≤ 1) : Contains (clipUnit a) x := by
  unfold Contains clipUnit
  simp only [Rat.cast_max, Rat.cast_min, Rat.cast_neg, Rat.cast_one]
  exact ⟨max_le hl ha.1, le_min hu ha.2⟩

def trigStep (p : ℕ) (a : Box × Box) : Box × Box :=
  (clipUnit (roundBox (sub (mul a.1 a.1) (mul a.2 a.2)) p),
   clipUnit (roundBox (mul (point 2) (mul a.2 a.1)) p))

theorem trigStep_sound (p : ℕ) (a : Box × Box) (x : ℝ)
    (hc : Contains a.1 (Real.cos x)) (hs : Contains a.2 (Real.sin x)) :
    Contains (trigStep p a).1 (Real.cos (2*x)) ∧
    Contains (trigStep p a).2 (Real.sin (2*x)) := by
  have h₁ : Contains (roundBox (sub (mul a.1 a.1) (mul a.2 a.2)) p) (Real.cos (2*x)) := by
    rw [Real.cos_two_mul']
    simpa only [pow_two] using round_sound (sub_sound (mul_sound hc hc) (mul_sound hs hs)) p
  have h₂ : Contains (roundBox (mul (point 2) (mul a.2 a.1)) p) (Real.sin (2*x)) := by
    rw [Real.sin_two_mul]
    simpa [mul_assoc] using
      round_sound (mul_sound (point_sound (2:ℚ)) (mul_sound hs hc)) p
  exact ⟨clipUnit_sound h₁ (Real.neg_one_le_cos _) (Real.cos_le_one _),
    clipUnit_sound h₂ (Real.neg_one_le_sin _) (Real.sin_le_one _)⟩

def trigDouble (p : ℕ) : ℕ → Box × Box → Box × Box
  | 0, a => a
  | k+1, a => trigDouble p k (trigStep p a)

theorem trigDouble_sound (p k : ℕ) (a : Box × Box) (x : ℝ)
    (hc : Contains a.1 (Real.cos x)) (hs : Contains a.2 (Real.sin x)) :
    Contains (trigDouble p k a).1 (Real.cos ((2:ℝ)^k*x)) ∧
    Contains (trigDouble p k a).2 (Real.sin ((2:ℝ)^k*x)) := by
  induction k generalizing a x with
  | zero => simpa [trigDouble] using And.intro hc hs
  | succ k ih =>
    obtain ⟨hc', hs'⟩ := trigStep_sound p a x hc hs
    simpa only [trigDouble, pow_succ, mul_assoc] using ih (trigStep p a) (2*x) hc' hs'

def trigPoint (p n k : ℕ) (q : ℚ) : Box × Box :=
  let a := trigSmall n (q/2^k)
  trigDouble p k (roundBox a.1 p,roundBox a.2 p)

theorem trigPoint_sound (p n k : ℕ) (q : ℚ) (hn : 0 < n)
    (hq : |q/(2:ℚ)^k| ≤ 1) :
    Contains (trigPoint p n k q).1 (Real.cos (q:ℝ)) ∧
    Contains (trigPoint p n k q).2 (Real.sin (q:ℝ)) := by
  obtain ⟨hc, hs⟩ := trigSmall_sound n (q/2^k) hn hq
  have h := trigDouble_sound p k
    (roundBox (trigSmall n (q/(2:ℚ)^k)).1 p, roundBox (trigSmall n (q/(2:ℚ)^k)).2 p)
    ((q/(2:ℚ)^k : ℚ) : ℝ) (round_sound hc p) (round_sound hs p)
  have he : (2:ℝ)^k*((q/(2:ℚ)^k:ℚ):ℝ) = (q:ℝ) := by
    push_cast
    field_simp [show (2:ℝ)^k ≠ 0 by positivity]
  rw [he] at h
  exact h

def middle (a : Box) : ℚ := (a.lo+a.hi)/2
def radius (a : Box) : ℚ := (a.hi-a.lo)/2

def trigBox (p n k : ℕ) (a : Box) : Box × Box :=
  let b := trigPoint p n k (middle a)
  (clipUnit (expand b.1 (radius a)),clipUnit (expand b.2 (radius a)))

/-- Whole-box trigonometric enclosure; no monotonicity assumption or
sample interpolation is needed even across multiple periods. -/
theorem trigBox_sound (p n k : ℕ) (a : Box) (x : ℝ) (ha : Contains a x)
    (hn : 0 < n) (hq : |middle a/(2:ℚ)^k| ≤ 1) :
    Contains (trigBox p n k a).1 (Real.cos x) ∧
    Contains (trigBox p n k a).2 (Real.sin x) := by
  obtain ⟨hc, hs⟩ := trigPoint_sound p n k (middle a) hn hq
  have hd : |x-(middle a:ℝ)| ≤ (radius a:ℝ) := by
    apply abs_le.mpr
    unfold middle radius
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  exact ⟨clipUnit_sound (expand_sound hc ((Real.abs_cos_sub_cos_le x _).trans hd))
      (Real.neg_one_le_cos _) (Real.cos_le_one _),
    clipUnit_sound (expand_sound hs ((Real.abs_sin_sub_sin_le x _).trans hd))
      (Real.neg_one_le_sin _) (Real.sin_le_one _)⟩

end Swarm.BBFM7.RationalInterval
