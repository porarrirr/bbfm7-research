import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace Swarm.BBFM7.RationalTranscendental

/-- Exact rational midpoint and radius. A real value is enclosed by Holds. -/
structure Ball where
  center : ℚ
  radius : ℚ

def Ball.Holds (b : Ball) (x : ℝ) : Prop :=
  |x - (b.center : ℝ)| ≤ (b.radius : ℝ)

def Ball.lower (b : Ball) : ℚ := b.center - b.radius
def Ball.upper (b : Ball) : ℚ := b.center + b.radius

def exactBall (x : ℚ) : Ball := ⟨x, 0⟩

def Ball.add (a b : Ball) : Ball :=
  ⟨a.center + b.center, a.radius + b.radius⟩

def Ball.neg (a : Ball) : Ball := ⟨-a.center, a.radius⟩

def Ball.sub (a b : Ball) : Ball := a.add b.neg

def Ball.mul (a b : Ball) : Ball :=
  ⟨a.center * b.center,
    a.radius * (|b.center| + b.radius) + |a.center| * b.radius⟩

def Ball.inflate (b : Ball) (r : ℚ) : Ball :=
  ⟨b.center, b.radius + r⟩

theorem exact_sound (x : ℚ) : (exactBall x).Holds (x : ℝ) := by
  simp [exactBall, Ball.Holds]

theorem lower_sound {b : Ball} {x : ℝ} (h : b.Holds x) :
    (b.lower : ℝ) ≤ x := by
  have hh := (abs_le.mp h).1
  unfold Ball.lower
  push_cast
  linarith

theorem upper_sound {b : Ball} {x : ℝ} (h : b.Holds x) :
    x ≤ (b.upper : ℝ) := by
  have hh := (abs_le.mp h).2
  unfold Ball.upper
  push_cast
  linarith

theorem add_sound {a b : Ball} {x y : ℝ}
    (ha : a.Holds x) (hb : b.Holds y) : (a.add b).Holds (x + y) := by
  unfold Ball.Holds Ball.add
  push_cast
  calc
    |x + y - ((a.center : ℝ) + (b.center : ℝ))| =
        |(x - (a.center : ℝ)) + (y - (b.center : ℝ))| := by
          congr 1
          ring
    _ ≤ |x - (a.center : ℝ)| + |y - (b.center : ℝ)| := abs_add_le _ _
    _ ≤ (a.radius : ℝ) + (b.radius : ℝ) := add_le_add ha hb

theorem neg_sound {a : Ball} {x : ℝ} (h : a.Holds x) :
    a.neg.Holds (-x) := by
  unfold Ball.Holds Ball.neg
  push_cast
  rw [show -x - -(a.center : ℝ) = -(x - (a.center : ℝ)) by ring, abs_neg]
  exact h

theorem sub_sound {a b : Ball} {x y : ℝ}
    (ha : a.Holds x) (hb : b.Holds y) : (a.sub b).Holds (x - y) := by
  simpa only [Ball.sub, sub_eq_add_neg] using add_sound ha (neg_sound hb)

theorem mul_sound {a b : Ball} {x y : ℝ}
    (ha : a.Holds x) (hb : b.Holds y) : (a.mul b).Holds (x * y) := by
  have har : 0 ≤ (a.radius : ℝ) := (abs_nonneg _).trans ha
  have hy : |y| ≤ |(b.center : ℝ)| + (b.radius : ℝ) := by
    calc
      |y| = |(b.center : ℝ) + (y - (b.center : ℝ))| := by
        congr 1
        ring
      _ ≤ |(b.center : ℝ)| + |y - (b.center : ℝ)| := abs_add_le _ _
      _ ≤ |(b.center : ℝ)| + (b.radius : ℝ) := add_le_add_left hb _
  unfold Ball.Holds Ball.mul
  push_cast
  calc
    |x * y - (a.center : ℝ) * (b.center : ℝ)| =
      |(x - (a.center : ℝ)) * y + (a.center : ℝ) * (y - (b.center : ℝ))| := by
        congr 1
        ring
    _ ≤ |(x - (a.center : ℝ)) * y| +
        |(a.center : ℝ) * (y - (b.center : ℝ))| := abs_add_le _ _
    _ ≤ (a.radius : ℝ) * (|(b.center : ℝ)| + (b.radius : ℝ)) +
        |(a.center : ℝ)| * (b.radius : ℝ) := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul ha hy (abs_nonneg _) har)
            (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

theorem inflate_sound {b : Ball} {r : ℚ} {x y : ℝ}
    (hb : b.Holds x) (hr : |y - x| ≤ (r : ℝ)) :
    (b.inflate r).Holds y := by
  unfold Ball.Holds Ball.inflate
  push_cast
  calc
    |y - (b.center : ℝ)| = |(x - (b.center : ℝ)) + (y - x)| := by
      congr 1
      ring
    _ ≤ |x - (b.center : ℝ)| + |y - x| := abs_add_le _ _
    _ ≤ (b.radius : ℝ) + (r : ℝ) := add_le_add hb hr

/-- Allow cheap bounded-size rational rounding; the new radius pays the
    exact displacement of the midpoint. -/
theorem recenter_sound {b : Ball} {c r : ℚ} {x : ℝ}
    (hb : b.Holds x) (hr : b.radius + |b.center - c| ≤ r) :
    (Ball.mk c r).Holds x := by
  have hr' : (b.radius : ℝ) + |(b.center : ℝ) - (c : ℝ)| ≤ (r : ℝ) := by
    exact_mod_cast hr
  unfold Ball.Holds
  calc
    |x - (c : ℝ)| = |(x - (b.center : ℝ)) + ((b.center : ℝ) - (c : ℝ))| := by
      congr 1
      ring
    _ ≤ |x - (b.center : ℝ)| + |(b.center : ℝ) - (c : ℝ)| := abs_add_le _ _
    _ ≤ (b.radius : ℝ) + |(b.center : ℝ) - (c : ℝ)| := add_le_add_right hb _
    _ ≤ (r : ℝ) := hr'

def tailQ (x : ℚ) (n : ℕ) : ℚ :=
  |x| ^ n * ((n.succ : ℚ) / ((n.factorial : ℚ) * (n : ℚ)))

def expSumQ (x : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℚ)

def expSmall (x : ℚ) (n : ℕ) : Ball := ⟨expSumQ x n, tailQ x n⟩

theorem expSmall_sound (x : ℚ) (n : ℕ)
    (hx : |(x : ℝ)| ≤ 1) (hn : 0 < n) :
    (expSmall x n).Holds (Real.exp (x : ℝ)) := by
  unfold Ball.Holds expSmall expSumQ tailQ
  push_cast
  exact Real.exp_bound hx hn

/-- A pair of rationals represents the real and imaginary parts. -/
def asC (p : ℚ × ℚ) : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩

def ipow (x : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 => (-(ipow x n).2 * x, (ipow x n).1 * x)

theorem ipow_asC (x : ℚ) (n : ℕ) :
    asC (ipow x n) = (((x : ℝ) : ℂ) * Complex.I) ^ n := by
  induction n with
  | zero =>
      apply Complex.ext <;> simp [ipow, asC]
  | succ n ih =>
      rw [ipow, pow_succ, ← ih]
      apply Complex.ext <;>
        simp [asC, Complex.mul_re, Complex.mul_im] <;> push_cast

def trigSumQ (x : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, 0)
  | n + 1 =>
      ((trigSumQ x n).1 + (ipow x n).1 / (n.factorial : ℚ),
       (trigSumQ x n).2 + (ipow x n).2 / (n.factorial : ℚ))

theorem trigSum_asC (x : ℚ) (n : ℕ) :
    asC (trigSumQ x n) =
      ∑ i ∈ Finset.range n, (((x : ℝ) : ℂ) * Complex.I) ^ i / (i.factorial : ℂ) := by
  induction n with
  | zero =>
      apply Complex.ext <;> simp [trigSumQ, asC]
  | succ n ih =>
      rw [trigSumQ, Finset.sum_range_succ, ← ih, ← ipow_asC]
      rw [show (n.factorial : ℂ) = ((n.factorial : ℝ) : ℂ) by norm_cast]
      apply Complex.ext <;> simp [asC] <;> push_cast

def trigSmall (x : ℚ) (n : ℕ) : Ball × Ball :=
  (⟨(trigSumQ x n).1, tailQ x n⟩, ⟨(trigSumQ x n).2, tailQ x n⟩)

theorem trigSmall_sound (x : ℚ) (n : ℕ)
    (hx : |(x : ℝ)| ≤ 1) (hn : 0 < n) :
    (trigSmall x n).1.Holds (Real.cos (x : ℝ)) ∧
    (trigSmall x n).2.Holds (Real.sin (x : ℝ)) := by
  let z : ℂ := ((x : ℝ) : ℂ) * Complex.I
  have hz : ‖z‖ ≤ 1 := by
    simpa [z, norm_mul, Complex.norm_real, Real.norm_eq_abs] using hx
  have h : ‖Complex.exp z - asC (trigSumQ x n)‖ ≤ (tailQ x n : ℝ) := by
    rw [trigSum_asC]
    unfold tailQ
    push_cast
    simpa [z, norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      Complex.exp_bound hz hn
  have hr := (Complex.abs_re_le_norm (Complex.exp z - asC (trigSumQ x n))).trans h
  have hi := (Complex.abs_im_le_norm (Complex.exp z - asC (trigSumQ x n))).trans h
  constructor
  · simpa [Ball.Holds, trigSmall, z, Complex.exp_mul_I, asC, Complex.mul_re] using hr
  · simpa [Ball.Holds, trigSmall, z, Complex.exp_mul_I, asC, Complex.mul_im] using hi

def liftExp : ℕ → Ball → Ball
  | 0, a => a
  | s + 1, a => liftExp s (a.mul a)

theorem liftExp_sound (s : ℕ) (b : Ball) (x : ℝ) (h : b.Holds (Real.exp x)) :
    (liftExp s b).Holds (Real.exp ((2 : ℝ) ^ s * x)) := by
  induction s generalizing b x with
  | zero => simpa [liftExp] using h
  | succ s ih =>
      have hh : (b.mul b).Holds (Real.exp (2 * x)) := by
        rw [two_mul, Real.exp_add]
        exact mul_sound h h
      rw [liftExp, show (2 : ℝ) ^ (s + 1) * x = 2 ^ s * (2 * x) by
        rw [pow_succ]
        ring]
      exact ih (b.mul b) (2 * x) hh

def doubleTrig (p : Ball × Ball) : Ball × Ball :=
  ((p.1.mul p.1).sub (p.2.mul p.2), (p.2.add p.2).mul p.1)

def liftTrig : ℕ → (Ball × Ball) → (Ball × Ball)
  | 0, p => p
  | s + 1, p => liftTrig s (doubleTrig p)

theorem liftTrig_sound (s : ℕ) (p : Ball × Ball) (x : ℝ)
    (hc : p.1.Holds (Real.cos x)) (hs : p.2.Holds (Real.sin x)) :
    (liftTrig s p).1.Holds (Real.cos ((2 : ℝ) ^ s * x)) ∧
    (liftTrig s p).2.Holds (Real.sin ((2 : ℝ) ^ s * x)) := by
  induction s generalizing p x with
  | zero => simpa [liftTrig] using And.intro hc hs
  | succ s ih =>
      have hc' : (doubleTrig p).1.Holds (Real.cos (2 * x)) := by
        simpa [doubleTrig, Real.cos_two_mul', pow_two] using
          sub_sound (mul_sound hc hc) (mul_sound hs hs)
      have hs' : (doubleTrig p).2.Holds (Real.sin (2 * x)) := by
        simpa [doubleTrig, Real.sin_two_mul, two_mul] using
          mul_sound (add_sound hs hs) hc
      rw [liftTrig, show (2 : ℝ) ^ (s + 1) * x = 2 ^ s * (2 * x) by
        rw [pow_succ]
        ring]
      exact ih (doubleTrig p) (2 * x) hc' hs'

def expEval (x : ℚ) (s n : ℕ) : Ball :=
  liftExp s (expSmall (x / (2 : ℚ) ^ s) n)

def trigEval (x : ℚ) (s n : ℕ) : Ball × Ball :=
  liftTrig s (trigSmall (x / (2 : ℚ) ^ s) n)

private theorem scale_cancel (x : ℚ) (s : ℕ) :
    (2 : ℝ) ^ s * ((x / (2 : ℚ) ^ s : ℚ) : ℝ) = (x : ℝ) := by
  push_cast
  field_simp

theorem expEval_sound (x : ℚ) (s n : ℕ)
    (hx : |x / (2 : ℚ) ^ s| ≤ 1) (hn : 0 < n) :
    (expEval x s n).Holds (Real.exp (x : ℝ)) := by
  have hx' : |((x / (2 : ℚ) ^ s : ℚ) : ℝ)| ≤ 1 := by exact_mod_cast hx
  have h := liftExp_sound s _ _ (expSmall_sound _ n hx' hn)
  simpa only [expEval, scale_cancel] using h

theorem trigEval_sound (x : ℚ) (s n : ℕ)
    (hx : |x / (2 : ℚ) ^ s| ≤ 1) (hn : 0 < n) :
    (trigEval x s n).1.Holds (Real.cos (x : ℝ)) ∧
    (trigEval x s n).2.Holds (Real.sin (x : ℝ)) := by
  have hx' : |((x / (2 : ℚ) ^ s : ℚ) : ℝ)| ≤ 1 := by exact_mod_cast hx
  have h := trigSmall_sound _ n hx' hn
  have ht := liftTrig_sound s _ _ h.1 h.2
  simpa only [trigEval, scale_cancel] using ht

theorem cos_interval {b : Ball} {q r : ℚ} {x : ℝ}
    (hb : b.Holds (Real.cos (q : ℝ))) (hr : |x - (q : ℝ)| ≤ (r : ℝ)) :
    (b.inflate r).Holds (Real.cos x) :=
  inflate_sound hb (Real.abs_cos_sub_cos_le.trans hr)

theorem sin_interval {b : Ball} {q r : ℚ} {x : ℝ}
    (hb : b.Holds (Real.sin (q : ℝ))) (hr : |x - (q : ℝ)| ≤ (r : ℝ)) :
    (b.inflate r).Holds (Real.sin x) :=
  inflate_sound hb (Real.abs_sin_sub_sin_le.trans hr)

end Swarm.BBFM7.RationalTranscendental
