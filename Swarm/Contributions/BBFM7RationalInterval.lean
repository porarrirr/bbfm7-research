import BBFM.Binary.Results
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-! Rational arithmetic for the continuous Fourier certificates (#160).
Every enclosure is computed or checked over rationals; its soundness concerns
real arguments. No floating point evaluation is part of the proof. -/

namespace Swarm.BBFM7.RationalInterval

open scoped BigOperators

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.unusedVariables false

structure Box where
  lo : ℚ
  hi : ℚ
  deriving Repr, DecidableEq

def Contains (a : Box) (x : ℝ) : Prop := (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

def point (q : ℚ) : Box := ⟨q, q⟩
def around (q e : ℚ) : Box := ⟨q-e, q+e⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo, a.hi+b.hi⟩
def neg (a : Box) : Box := ⟨-a.hi, -a.lo⟩
def sub (a b : Box) : Box := add a (neg b)
def mul (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

def expand (a : Box) (e : ℚ) : Box := ⟨a.lo-e, a.hi+e⟩
def hull (a b : Box) : Box := ⟨a.lo, b.hi⟩

/-- Round a rational endpoint outwards at a prescribed positive grid. -/
def roundDown (q : ℚ) (p : ℕ) : ℚ := ((⌊q*2^p⌋ : ℤ):ℚ) / (2:ℚ)^p
def roundUp (q : ℚ) (p : ℕ) : ℚ := ((⌈q*2^p⌉ : ℤ):ℚ) / (2:ℚ)^p
def roundBox (a : Box) (p : ℕ) : Box :=
  ⟨roundDown a.lo p, roundUp a.hi p⟩

theorem point_sound (q : ℚ) : Contains (point q) (q : ℝ) := ⟨le_rfl, le_rfl⟩

theorem around_sound (q e : ℚ) (x : ℝ) (h : |x-(q:ℝ)| ≤ (e:ℝ)) :
    Contains (around q e) x := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  unfold Contains around
  push_cast
  constructor <;> linarith

theorem add_sound {a b : Box} {x y : ℝ}
    (ha : Contains a x) (hb : Contains b y) : Contains (add a b) (x+y) := by
  unfold Contains add at *
  push_cast
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem neg_sound {a : Box} {x : ℝ} (h : Contains a x) : Contains (neg a) (-x) := by
  unfold Contains neg at *
  push_cast
  exact ⟨neg_le_neg h.2, neg_le_neg h.1⟩

theorem sub_sound {a b : Box} {x y : ℝ}
    (ha : Contains a x) (hb : Contains b y) : Contains (sub a b) (x-y) := by
  simpa [sub, sub_eq_add_neg] using add_sound ha (neg_sound hb)

private theorem linear_bounds (l u x y : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    min (l*y) (u*y) ≤ x*y ∧ x*y ≤ max (l*y) (u*y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl hy),
      (mul_le_mul_of_nonneg_right hu hy).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu hy),
      (mul_le_mul_of_nonpos_right hl hy).trans (le_max_left _ _)⟩

theorem mul_sound {a b : Box} {x y : ℝ}
    (ha : Contains a x) (hb : Contains b y) : Contains (mul a b) (x*y) := by
  obtain ⟨hl, hu⟩ := linear_bounds (a.lo:ℝ) (a.hi:ℝ) x y ha.1 ha.2
  obtain ⟨hl₀, hu₀⟩ := linear_bounds (b.lo:ℝ) (b.hi:ℝ) y (a.lo:ℝ) hb.1 hb.2
  obtain ⟨hl₁, hu₁⟩ := linear_bounds (b.lo:ℝ) (b.hi:ℝ) y (a.hi:ℝ) hb.1 hb.2
  rw [mul_comm (b.lo:ℝ) (a.lo:ℝ), mul_comm (b.hi:ℝ) (a.lo:ℝ), mul_comm y (a.lo:ℝ)] at hl₀ hu₀
  rw [mul_comm (b.lo:ℝ) (a.hi:ℝ), mul_comm (b.hi:ℝ) (a.hi:ℝ), mul_comm y (a.hi:ℝ)] at hl₁ hu₁
  unfold Contains mul
  simp only [Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  constructor
  · apply le_trans _ hl
    exact le_min ((min_le_left _ _).trans hl₀) ((min_le_right _ _).trans hl₁)
  · apply hu.trans
    exact max_le (hu₀.trans (le_max_left _ _)) (hu₁.trans (le_max_right _ _))

theorem expand_sound {a : Box} {x y : ℝ} {e : ℚ} (ha : Contains a x)
    (h : |y-x| ≤ (e:ℝ)) : Contains (expand a e) y := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  unfold Contains expand at *
  push_cast
  constructor <;> linarith [ha.1, ha.2]

theorem round_sound {a : Box} {x : ℝ} (ha : Contains a x) (p : ℕ) :
    Contains (roundBox a p) x := by
  have hd : (0:ℚ) < 2^p := by positivity
  have hl : roundDown a.lo p ≤ a.lo := by
    unfold roundDown
    apply (div_le_iff₀ hd).2
    exact Int.floor_le _
  have hu : a.hi ≤ roundUp a.hi p := by
    unfold roundUp
    apply (le_div_iff₀ hd).2
    exact Int.le_ceil _
  exact ⟨(Rat.cast_le.mpr hl).trans ha.1, ha.2.trans (Rat.cast_le.mpr hu)⟩

/-- Positive division is enough for all denominators in the phase certificate;
the condition is checked on the rational lower endpoint. -/
def reciprocal (a : Box) : Box := ⟨1/a.hi, 1/a.lo⟩

theorem reciprocal_sound {a : Box} {x : ℝ} (ha : Contains a x) (hp : 0 < a.lo) :
    Contains (reciprocal a) (1/x) := by
  have hl : (0:ℝ) < a.lo := by exact_mod_cast hp
  have hx : 0 < x := hl.trans_le ha.1
  unfold Contains reciprocal
  push_cast
  exact ⟨one_div_le_one_div_of_le hx ha.2, one_div_le_one_div_of_le hl ha.1⟩

/-- A proposed square-root enclosure is accepted by rational squaring alone. -/
def sqrtCheck (a b : Box) : Bool :=
  decide (0 ≤ b.lo ∧ 0 ≤ b.hi ∧ b.lo^2 ≤ a.lo ∧ a.hi ≤ b.hi^2)

theorem sqrtCheck_sound {a b : Box} {x : ℝ}
    (ha : Contains a x) (h : sqrtCheck a b = true) :
    Contains b (Real.sqrt x) := by
  have h' : 0 ≤ b.lo ∧ 0 ≤ b.hi ∧ b.lo^2 ≤ a.lo ∧ a.hi ≤ b.hi^2 :=
    of_decide_eq_true h
  obtain ⟨hl, hu, hll, huu⟩ := h'
  have hl' : (0:ℝ) ≤ b.lo := by exact_mod_cast hl
  have hu' : (0:ℝ) ≤ b.hi := by exact_mod_cast hu
  have hll' : (b.lo:ℝ)^2 ≤ (a.lo:ℝ) := by exact_mod_cast hll
  have huu' : (a.hi:ℝ) ≤ (b.hi:ℝ)^2 := by exact_mod_cast huu
  have hx : 0 ≤ x := (sq_nonneg (b.lo:ℝ)).trans (hll'.trans ha.1)
  have hs := Real.sq_sqrt hx
  have hs0 := Real.sqrt_nonneg x
  constructor
  · by_contra! hn
    have hh := mul_pos (sub_pos.mpr hn) (show 0 < (b.lo:ℝ)+Real.sqrt x by linarith)
    nlinarith only [hh, hs, hll', ha.1]
  · by_contra! hn
    have hh := mul_pos (sub_pos.mpr hn) (show 0 < Real.sqrt x+(b.hi:ℝ) by linarith)
    nlinarith only [hh, hs, huu', ha.2]

/-- Exact Taylor data for exp on [-1,1]. The degree is a certificate parameter. -/
def expPoly (n : ℕ) (q : ℚ) : ℚ := ∑ i ∈ Finset.range n, q^i / (i.factorial:ℚ)
def expErr (n : ℕ) (q : ℚ) : ℚ :=
  |q|^n * ((n+1:ℚ)/((n.factorial:ℚ)*(n:ℚ)))
def expSmall (n : ℕ) (q : ℚ) : Box := around (expPoly n q) (expErr n q)

theorem expSmall_sound (n : ℕ) (q : ℚ) (hn : 0 < n) (hq : |q| ≤ 1) :
    Contains (expSmall n q) (Real.exp (q:ℝ)) := by
  unfold expSmall
  apply around_sound
  have hqr : |(q:ℝ)| ≤ 1 := by exact_mod_cast hq
  have h := Real.exp_bound hqr hn
  unfold expPoly expErr
  push_cast
  simpa [Nat.succ_eq_add_one] using h

/-- Squaring with outward rounding keeps denominators bounded when scaling
the exponential back from a small rational argument. -/
def expDouble (p : ℕ) : ℕ → Box → Box
  | 0, a => a
  | k+1, a => expDouble p k (roundBox (mul a a) p)

theorem expDouble_sound (p k : ℕ) (a : Box) (x : ℝ) (h : Contains a (Real.exp x)) :
    Contains (expDouble p k a) (Real.exp ((2:ℝ)^k*x)) := by
  induction k generalizing a x with
  | zero => simpa [expDouble] using h
  | succ k ih =>
    have h2 := round_sound (mul_sound h h) p
    have h3 : Contains (roundBox (mul a a) p) (Real.exp (2*x)) := by
      rw [two_mul, Real.exp_add]
      exact h2
    have hh := ih (roundBox (mul a a) p) (2*x) h3
    simpa only [expDouble, pow_succ, mul_assoc] using hh

def expPoint (p n k : ℕ) (q : ℚ) : Box :=
  expDouble p k (roundBox (expSmall n (q/2^k)) p)

theorem expPoint_sound (p n k : ℕ) (q : ℚ) (hn : 0 < n)
    (hq : |q/(2:ℚ)^k| ≤ 1) :
    Contains (expPoint p n k q) (Real.exp (q:ℝ)) := by
  have h := expDouble_sound p k _ _ (round_sound (expSmall_sound n (q/2^k) hn hq) p)
  have he : (2:ℝ)^k*((q/(2:ℚ)^k:ℚ):ℝ) = (q:ℝ) := by
    push_cast
    field_simp [show (2:ℝ)^k ≠ 0 by positivity]
  rw [he] at h
  exact h

theorem expBox_sound (p n k : ℕ) (a : Box) (x : ℝ) (ha : Contains a x)
    (hn : 0 < n) (hl : |a.lo/(2:ℚ)^k| ≤ 1) (hu : |a.hi/(2:ℚ)^k| ≤ 1) :
    Contains (hull (expPoint p n k a.lo) (expPoint p n k a.hi)) (Real.exp x) :=
  ⟨(expPoint_sound p n k a.lo hn hl).1.trans (Real.exp_le_exp.mpr ha.1),
   (Real.exp_le_exp.mpr ha.2).trans (expPoint_sound p n k a.hi hn hu).2⟩

/-- Atanh series for log on positive rational inputs. Binary scaling below
keeps the argument of the series at most 1/3 in absolute value. -/
def logArg (q : ℚ) : ℚ := (q-1)/(q+1)
def logPoly (n : ℕ) (r : ℚ) : ℚ := 2 * (∑ i ∈ Finset.range n, r^(2*i+1)/(2*i+1:ℚ))
def logErr (n : ℕ) (r : ℚ) : ℚ := 2*|r|^(2*n+1)/(1-r^2)
def logSmall (n : ℕ) (q : ℚ) : Box := around (logPoly n (logArg q)) (logErr n (logArg q))

theorem logSmall_sound (n : ℕ) (q : ℚ) (hq : 0 < q) :
    Contains (logSmall n q) (Real.log (q:ℝ)) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let r : ℝ := ((q:ℝ)-1)/((q:ℝ)+1)
  have hd : 0 < (q:ℝ)+1 := by positivity
  have hr : |r| < 1 := by
    apply abs_lt.mpr
    dsimp [r]
    constructor
    · apply (lt_div_iff₀ hd).2
      linarith
    · apply (div_lt_iff₀ hd).2
      linarith
  have he : (1+r)/(1-r) = (q:ℝ) := by
    have hr1 : 1-r ≠ 0 := by linarith [(abs_lt.mp hr).2]
    apply (div_eq_iff hr1).2
    dsimp [r]
    field_simp [hd.ne'] <;> ring
  have hs := Real.sum_range_sub_log_div_le hr n
  rw [he] at hs
  unfold logSmall
  apply around_sound
  unfold logPoly logErr logArg
  push_cast
  change |Real.log (q:ℝ) - 2*(∑ i ∈ Finset.range n, r^(2*i+1)/(2*(i:ℝ)+1))| ≤
    2*|r|^(2*n+1)/(1-r^2)
  have he' : Real.log (q:ℝ)-2*(∑ i ∈ Finset.range n, r^(2*i+1)/(2*(i:ℝ)+1)) =
      2*(1/2*Real.log (q:ℝ)-(∑ i ∈ Finset.range n, r^(2*i+1)/(2*(i:ℝ)+1))) := by ring
  rw [he', abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hh := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)
  simpa only [mul_div_assoc] using hh

/-- q = scaled * 2^k; k is supplied by the certificate and need not be trusted. -/
def logPoint (p n : ℕ) (k : ℤ) (q : ℚ) : Box :=
  roundBox (add (logSmall n (q/(2:ℚ)^k)) (mul (point k) (logSmall n 2))) p

theorem logPoint_sound (p n : ℕ) (k : ℤ) (q : ℚ) (hq : 0 < q) :
    Contains (logPoint p n k q) (Real.log (q:ℝ)) := by
  have hpow : (0:ℚ) < (2:ℚ)^k := by positivity
  have h := round_sound (add_sound (logSmall_sound n (q/(2:ℚ)^k) (div_pos hq hpow))
    (mul_sound (point_sound (k:ℚ)) (logSmall_sound n 2 (by norm_num)))) p
  unfold logPoint
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hp' : (0:ℝ) < (2:ℝ)^k := by positivity
  push_cast [Rat.cast_zpow] at h
  rw [Real.log_div hq'.ne' hp'.ne', Real.log_zpow] at h
  simpa only [sub_add_cancel] using h

theorem logBox_sound (p n : ℕ) (kl ku : ℤ) (a : Box) (x : ℝ)
    (ha : Contains a x) (hp : 0 < a.lo) :
    Contains (hull (logPoint p n kl a.lo) (logPoint p n ku a.hi)) (Real.log x) := by
  have hl : (0:ℝ) < a.lo := by exact_mod_cast hp
  have hx := hl.trans_le ha.1
  have hu : 0 < a.hi := by
    have hr : (0:ℝ) < a.hi := hx.trans_le ha.2
    exact_mod_cast hr
  exact ⟨(logPoint_sound p n kl a.lo hp).1.trans (Real.log_le_log hl ha.1),
    (Real.log_le_log hx ha.2).trans (logPoint_sound p n ku a.hi hu).2⟩

end Swarm.BBFM7.RationalInterval
