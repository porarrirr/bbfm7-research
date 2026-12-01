import Swarm.Contributions.BBFM7SourceFourierTail
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Complex.BigOperators

/-! Exact centered evaluation and modulus-reweighted path law. In contrast
to a norm bound on the polynomial, this retains the signed phase of every
literal path, including the zero/one/two deleted root bits. -/

open Finset Polynomial
open Swarm.BBFM7.LiteralDyadicPaths
open Swarm.BBFM7.SourceFourierTail

namespace Swarm.BBFM7.LiteralPolarPayoff

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.unusedVariables false

noncomputable section

def unit (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem unit_mul (x y : ℝ) : unit x * unit y = unit (x+y) := by
  simp only [unit, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem unit_pow (x : ℝ) (n : ℕ) : unit x ^ n = unit ((n : ℝ)*x) := by
  induction n with
  | zero => simp [unit]
  | succ n ih =>
    rw [pow_succ, ih, unit_mul, Nat.cast_succ]
    congr 1
    ring

def point (z theta : ℝ) : ℂ := (z : ℂ)*unit theta

theorem point_pow (z theta : ℝ) (w : ℕ) :
    point z theta ^ w = (↑(z^w) : ℂ)*unit ((w : ℝ)*theta) := by
  simp only [point, mul_pow, unit_pow, Complex.ofReal_pow]

theorem polar_pow (c : ℂ) (n : ℕ) :
    c^n = (↑(‖c‖^n) : ℂ)*unit ((n : ℝ)*c.arg) := by
  calc
    c^n = ((‖c‖ : ℂ)*unit c.arg)^n :=
      congrArg (fun b : ℂ => b^n) (Complex.norm_mul_exp_arg_mul_I c).symm
    _ = _ := by simp only [mul_pow, unit_pow, Complex.ofReal_pow]

def referenceTotal (p : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | d+1, m, w => 2*(m : ℝ)*p w + referenceTotal p d (m/2) (2*w)

def phaseLoss (p : ℕ → ℝ) (t : ℂ) (m j w q : ℕ) : ℝ :=
  2*(m : ℝ)*(p w-(1+t^w).arg) +
    ((m-j : ℕ) : ℝ)*(2*(1+t^w).arg-(1+t^(2*w)).arg) +
    (q : ℝ)*(1+t^w).arg

def localAngle (t : ℂ) (m j w q : ℕ) : ℝ :=
  ((2*j-q : ℕ) : ℝ)*(1+t^w).arg +
    ((m-j : ℕ) : ℝ)*(1+t^(2*w)).arg

def normWeight (t : ℂ) (m j w q : ℕ) : ℝ :=
  complexA t w ^ (2*j-q) * complexB t w ^ (m-j)

def ratioWeight (t : ℂ) (m j w _q : ℕ) : ℝ :=
  factorRatio (complexA t) (complexB t) w ^ (m-j)

theorem phase_balance (p : ℕ → ℝ) (t : ℂ) (m j w q : ℕ)
    (hj : j ≤ m) (hq : q ≤ 2*j) :
    localAngle t m j w q = 2*(m : ℝ)*p w - phaseLoss p t m j w q := by
  unfold localAngle phaseLoss
  rw [Nat.cast_sub hq, Nat.cast_sub hj]
  push_cast
  ring

theorem local_polar (t : ℂ) (m j w q : ℕ) :
    (1+t^w)^(2*j-q)*(1+t^(2*w))^(m-j) =
      (↑(normWeight t m j w q) : ℂ)*unit (localAngle t m j w q) := by
  rw [polar_pow (1+t^w) (2*j-q), polar_pow (1+t^(2*w)) (m-j)]
  simp only [normWeight, complexA, complexB, localAngle, Complex.ofReal_mul, ← unit_mul]
  ring

theorem phase_step (p : ℕ → ℝ) (t c : ℂ) (m j w q : ℕ)
    (h tail : ℝ) (hj : j ≤ m) (hq : q ≤ 2*j) :
    (unit (h-(2*(m : ℝ)*p w+tail)) *
      ((1+t^w)^(2*j-q)*(1+t^(2*w))^(m-j)*c)).re =
    normWeight t m j w q *
      (unit ((h-phaseLoss p t m j w q)-tail)*c).re := by
  rw [local_polar, ← Complex.re_ofReal_mul]
  have he : h-(2*(m : ℝ)*p w+tail)+localAngle t m j w q =
      (h-phaseLoss p t m j w q)-tail := by
    rw [phase_balance p t m j w q hj hq]
    ring
  rw [← he, ← unit_mul]
  congr 1
  ring

/-- Finite sum of weighted payoffs of the *signed* final phase.
The weight is supplied independently so that the same recursion handles
both the literal path modulus and the factored conditional ratio law. -/
def payoff (p : ℕ → ℝ) (t : ℂ) (W : ℕ → ℕ → ℕ → ℕ → ℝ)
    (f : ℝ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, _, _, _, h => f h
  | d+1, m, a, w, h =>
    ∑ j ∈ range (a+1), W m j w 0 *
      payoff p t W f d (m/2) (j/2) (2*w) (h-phaseLoss p t m j w 0)

def rootPay (p : ℕ → ℝ) (t : ℂ) (W : ℕ → ℕ → ℕ → ℕ → ℝ)
    (f : ℝ → ℝ) (d m lo q : ℕ) (h : ℝ) : ℝ :=
  ∑ i ∈ range (m+1-lo), W m (lo+i) 1 q *
    payoff p t W f d (m/2) ((lo+i)/2) 2 (h-phaseLoss p t m (lo+i) 1 q)

private lemma evalC_X_here (t : ℂ) : evalC t X = t :=
  Polynomial.eval₂_X _ _

theorem suffix_cos (p : ℕ → ℝ) (t : ℂ) (d m a w : ℕ) (h : ℝ)
    (ha : a ≤ m) :
    (unit (h-referenceTotal p d m w)*evalC t (paths d m a w)).re =
      payoff p t (normWeight t) Real.cos d m a w h := by
  induction d generalizing m a w h with
  | zero => simp [paths, referenceTotal, payoff, unit, Complex.exp_ofReal_mul_I_re]
  | succ d ih =>
    simp only [paths, map_sum, map_mul, map_pow, map_add, map_one,
      evalC_X_here, Finset.mul_sum, Complex.re_sum, payoff, referenceTotal]
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m := by have := mem_range.mp hj; omega
    have hs := phase_step p t (evalC t (paths d (m/2) (j/2) (2*w)))
      m j w 0 h (referenceTotal p d (m/2) (2*w)) hjm (by omega)
    rw [ih (m/2) (j/2) (2*w) (h-phaseLoss p t m j w 0) (by omega)] at hs
    simpa only [Nat.sub_zero] using hs

/-- The actual source family (including its positive core), not an
unrelated characteristic function with independent lags. -/
theorem root_cos (p : ℕ → ℝ) (t : ℂ) (d m lo q : ℕ) (h : ℝ)
    (hq : q ≤ 2*lo) :
    (unit (h-referenceTotal p (d+1) m 1)*evalC t (family d m lo q)).re =
      rootPay p t (normWeight t) Real.cos d m lo q h := by
  simp only [eval_family_C, Finset.mul_sum, Complex.re_sum, rootPay, referenceTotal]
  apply sum_congr rfl
  intro i hi
  have hj : lo+i ≤ m := by have := mem_range.mp hi; omega
  have hs := phase_step p t (evalC t (paths d (m/2) ((lo+i)/2) 2))
    m (lo+i) 1 q h (referenceTotal p d (m/2) 2) hj (by omega)
  simp only [pow_one, Nat.mul_one] at hs
  rw [suffix_cos p t d (m/2) ((lo+i)/2) 2
      (h-phaseLoss p t m (lo+i) 1 q) (by omega)] at hs
  exact hs

theorem local_weight_factor (t : ℂ) (m j w q : ℕ) (hj : j ≤ m)
    (hq : q ≤ 2*j) (hA : complexA t w ≠ 0) :
    normWeight t m j w q =
      complexA t w ^ (2*m-q) * ratioWeight t m j w q := by
  unfold normWeight ratioWeight factorRatio
  let A := complexA t w
  let B := complexB t w
  change A^(2*j-q)*B^(m-j) = A^(2*m-q)*(B/A^2)^(m-j)
  rw [show 2*m-q=(2*j-q)+2*(m-j) by omega, pow_add A,
    div_pow, pow_mul A 2 (m-j)]
  have hD : (A^2)^(m-j) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hA)
  field_simp [hD, hA]

/-- The common base factors out for EVERY payoff, not just the total mass. -/
theorem payoff_factor (p : ℕ → ℝ) (t : ℂ) (f : ℝ → ℝ)
    (d m a w : ℕ) (h : ℝ) (ha : a ≤ m) (hA : ∀ w, complexA t w ≠ 0) :
    payoff p t (normWeight t) f d m a w h =
      weightedBase (complexA t) d m w * payoff p t (ratioWeight t) f d m a w h := by
  induction d generalizing m a w h with
  | zero => simp [payoff, weightedBase]
  | succ d ih =>
    simp only [payoff, weightedBase, Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m := by have := mem_range.mp hj; omega
    rw [ih (m/2) (j/2) (2*w) (h-phaseLoss p t m j w 0) (by omega),
      local_weight_factor t m j w 0 hjm (by omega) (hA w), Nat.sub_zero]
    ring

def rootModBase (t : ℂ) (d m q : ℕ) : ℝ :=
  complexA t 1^(2*m-q)*weightedBase (complexA t) d (m/2) 2

theorem root_payoff_factor (p : ℕ → ℝ) (t : ℂ) (f : ℝ → ℝ)
    (d m lo q : ℕ) (h : ℝ) (hq : q ≤ 2*lo) (hA : ∀ w, complexA t w ≠ 0) :
    rootPay p t (normWeight t) f d m lo q h =
      rootModBase t d m q * rootPay p t (ratioWeight t) f d m lo q h := by
  simp only [rootPay, rootModBase, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have hj : lo+i ≤ m := by have := mem_range.mp hi; omega
  rw [payoff_factor p t f d (m/2) ((lo+i)/2) 2
      (h-phaseLoss p t m (lo+i) 1 q) (by omega) hA,
    local_weight_factor t m (lo+i) 1 q hj (by omega) (hA 1)]
  ring

theorem ratio_payoff_one (p : ℕ → ℝ) (t : ℂ) (d m a w : ℕ) (h : ℝ) :
    payoff p t (ratioWeight t) (fun _ => 1) d m a w h =
      mass (factorRatio (complexA t) (complexB t)) d m a w := by
  induction d generalizing m a w h with
  | zero => rfl
  | succ d ih =>
    simp only [payoff, mass, layerMass, Nat.sub_zero, Nat.zero_add, ratioWeight]
    apply sum_congr rfl
    intro j _
    rw [ih]

theorem root_ratio_one (p : ℕ → ℝ) (t : ℂ) (d m lo q : ℕ) (h : ℝ) :
    rootPay p t (ratioWeight t) (fun _ => 1) d m lo q h =
      layerMass (factorRatio (complexA t) (complexB t) 1)
        (fun b => mass (factorRatio (complexA t) (complexB t)) d (m/2) b 2)
        m lo m := by
  simp only [rootPay, layerMass, ratioWeight, ratio_payoff_one]

theorem payoff_mono (p : ℕ → ℝ) (t : ℂ) (W : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hW : ∀ m j w q, 0 ≤ W m j w q) (f g : ℝ → ℝ)
    (hfg : ∀ x, f x ≤ g x) (d m a w : ℕ) (h : ℝ) :
    payoff p t W f d m a w h ≤ payoff p t W g d m a w h := by
  induction d generalizing m a w h with
  | zero => exact hfg h
  | succ d ih =>
    simp only [payoff]
    exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
      (ih (m/2) (j/2) (2*w) (h-phaseLoss p t m j w 0)) (hW m j w 0))

theorem root_mono (p : ℕ → ℝ) (t : ℂ) (W : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hW : ∀ m j w q, 0 ≤ W m j w q) (f g : ℝ → ℝ)
    (hfg : ∀ x, f x ≤ g x) (d m lo q : ℕ) (h : ℝ) :
    rootPay p t W f d m lo q h ≤ rootPay p t W g d m lo q h := by
  unfold rootPay
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (payoff_mono p t W hW f g hfg d (m/2) ((lo+i)/2) 2
      (h-phaseLoss p t m (lo+i) 1 q)) (hW m (lo+i) 1 q))

theorem payoff_linear (p : ℕ → ℝ) (t : ℂ) (W : ℕ → ℕ → ℕ → ℕ → ℝ)
    (f g : ℝ → ℝ) (A B : ℝ) (d m a w : ℕ) (h : ℝ) :
    payoff p t W (fun x => A*f x+B*g x) d m a w h =
      A*payoff p t W f d m a w h+B*payoff p t W g d m a w h := by
  induction d generalizing m a w h with
  | zero => rfl
  | succ d ih =>
    simp only [payoff, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring

theorem root_linear (p : ℕ → ℝ) (t : ℂ) (W : ℕ → ℕ → ℕ → ℕ → ℝ)
    (f g : ℝ → ℝ) (A B : ℝ) (d m lo q : ℕ) (h : ℝ) :
    rootPay p t W (fun x => A*f x+B*g x) d m lo q h =
      A*rootPay p t W f d m lo q h+B*rootPay p t W g d m lo q h := by
  simp only [rootPay, payoff_linear, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem normWeight_nonneg (t : ℂ) (m j w q : ℕ) :
    0 ≤ normWeight t m j w q := by
  unfold normWeight complexA complexB
  positivity

/-- The exact unnormalized cosine lower bound, whose second term is
the actual modulus-weighted signed second moment. -/
theorem root_cos_lower (p : ℕ → ℝ) (t : ℂ) (d m lo q : ℕ) (h : ℝ)
    (hq : q ≤ 2*lo) :
    rootPay p t (normWeight t) (fun _ => 1) d m lo q h -
      rootPay p t (normWeight t) (fun x => x^2) d m lo q h / 2 ≤
      (unit (h-referenceTotal p (d+1) m 1)*evalC t (family d m lo q)).re := by
  rw [root_cos p t d m lo q h hq]
  have hl := root_mono p t (normWeight t) (normWeight_nonneg t)
    (fun x => (1 : ℝ)*1+(-1/2)*x^2) Real.cos
    (fun x => by
      have hc : 1-x^2/2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
      linarith) d m lo q h
  have he := root_linear p t (normWeight t) (fun _ => 1) (fun x => x^2)
    1 (-1/2) d m lo q h
  linarith only [hl, he]

def reference (z theta : ℝ) (w : ℕ) : ℝ :=
  theta*((z^w/(1+z^w))*(w : ℝ))

def referenceMean (z : ℝ) (d m : ℕ) : ℝ :=
  referenceTotal (fun w => (z^w/(1+z^w))*(w : ℝ)) d m 1

theorem referenceTotal_scale (p : ℕ → ℝ) (theta : ℝ) (d m w : ℕ) :
    referenceTotal (fun j => theta*p j) d m w =
      theta*referenceTotal p d m w := by
  induction d generalizing m w with
  | zero => simp [referenceTotal]
  | succ d ih =>
    rw [referenceTotal, referenceTotal, ih]
    ring

/-- Reference-mean centering at every real k, before any saddle
certificate or discretization is used. -/
theorem literal_centered_cos (z theta k : ℝ) (d m lo q : ℕ) (hq : q ≤ 2*lo) :
    (unit (-k*theta)*evalC (point z theta) (family d m lo q)).re =
      rootPay (reference z theta) (point z theta) (normWeight (point z theta))
        Real.cos d m lo q (theta*(referenceMean z (d+1) m-k)) := by
  have hr : referenceTotal (reference z theta) (d+1) m 1 =
      theta*referenceMean z (d+1) m :=
    referenceTotal_scale _ theta (d+1) m 1
  have he : theta*(referenceMean z (d+1) m-k) -
      referenceTotal (reference z theta) (d+1) m 1 = -k*theta := by rw [hr]; ring
  rw [← he, root_cos _ _ _ _ _ _ _ hq]

/-- The exact center offset of the shifted saddle used in the phase
certificate: no monotonicity or numerical mean estimate is needed. -/
theorem shifted_centered_cos (z lam beta k : ℝ) (d m lo q : ℕ)
    (hq : q ≤ 2*lo) (hlam : lam ≠ 0)
    (hk : k = referenceMean z (d+1) m-3/lam) :
    (unit (-k*(lam*beta))*evalC (point z (lam*beta)) (family d m lo q)).re =
      rootPay (reference z (lam*beta)) (point z (lam*beta))
        (normWeight (point z (lam*beta))) Real.cos d m lo q (3*beta) := by
  rw [literal_centered_cos z (lam*beta) k d m lo q hq]
  have he : lam*beta*(referenceMean z (d+1) m-k) = 3*beta := by
    rw [hk]
    field_simp [hlam]
    <;> ring
  rw [he]

/-- Branch-correct identification of the arctangent used in the
interval certificate with the actual phase of a complex factor. -/
def literalAngle (z x : ℝ) : ℝ :=
  Real.arctan (z*Real.sin x/(1+z*Real.cos x))

theorem factor_re (z theta : ℝ) (w : ℕ) :
    (1+point z theta ^ w).re = 1+z^w*Real.cos ((w : ℝ)*theta) := by
  rw [point_pow]
  simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
    unit, Complex.exp_ofReal_mul_I_re]

theorem factor_im (z theta : ℝ) (w : ℕ) :
    (1+point z theta ^ w).im = z^w*Real.sin ((w : ℝ)*theta) := by
  rw [point_pow]
  simp only [Complex.add_im, Complex.one_im, zero_add, Complex.im_ofReal_mul,
    unit, Complex.exp_ofReal_mul_I_im]

theorem factor_re_pos (z theta : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) (w : ℕ) :
    0 < (1+point z theta ^ w).re := by
  cases w with
  | zero => simp
  | succ w =>
    have hp : z^w ≤ 1 := by
      induction w with
      | zero => simp
      | succ w ih =>
        rw [pow_succ]
        exact (mul_le_mul_of_nonneg_right ih hz).trans (by simpa only [one_mul] using hz1.le)
    have hp1 : z^(w+1) < 1 := by
      rw [pow_succ]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hp hz) (by simpa only [one_mul] using hz1)
    rw [factor_re]
    have hc := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos ((↑(w+1) : ℝ)*theta))
      (pow_nonneg hz (w+1))
    linarith

theorem arg_factor (z theta : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) (w : ℕ) :
    (1+point z theta ^ w).arg = literalAngle (z^w) ((w : ℝ)*theta) := by
  have hp := factor_re_pos z theta hz hz1 w
  have ha : |(1+point z theta ^ w).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp)
  have hl := abs_lt.mp ha
  unfold literalAngle
  rw [← factor_re z theta w, ← factor_im z theta w, ← Complex.tan_arg]
  exact (Real.arctan_tan hl.1 hl.2).symm

theorem literal_nonzero (z theta : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) (w : ℕ) :
    complexA (point z theta) w ≠ 0 := by
  unfold complexA
  apply norm_ne_zero_iff.mpr
  intro he
  have hp := factor_re_pos z theta hz hz1 w
  rw [he, Complex.zero_re] at hp
  exact (lt_irrefl 0) hp

/-- Identifies the signed deficit, carry and root correction literally;
the positive and negative parts need only be separated for estimates. -/
theorem literal_phase_loss (z theta : ℝ) (hz : 0 ≤ z) (hz1 : z < 1)
    (m j w q : ℕ) :
    phaseLoss (reference z theta) (point z theta) m j w q =
      2*(m : ℝ)*(z^w/(1+z^w)*((w : ℝ)*theta)-literalAngle (z^w) ((w : ℝ)*theta)) +
      ((m-j : ℕ) : ℝ)*(2*literalAngle (z^w) ((w : ℝ)*theta)-
        literalAngle ((z^w)^2) (2*((w : ℝ)*theta))) +
      (q : ℝ)*literalAngle (z^w) ((w : ℝ)*theta) := by
  unfold phaseLoss reference
  rw [arg_factor z theta hz hz1 w, arg_factor z theta hz hz1 (2*w)]
  rw [show z^(2*w) = (z^w)^2 by rw [← pow_mul]; congr 1; omega]
  rw [show ((2*w : ℕ) : ℝ)*theta = 2*((w : ℝ)*theta) by push_cast; ring]
  ring

/-- The exact squared normalized modulus evaluated by the continuous
interval certificate. The identity holds at aliases as well. -/
def modulusSq (z x : ℝ) : ℝ :=
  1-4*(z/(1+z))*(1-z/(1+z))*Real.sin (x/2)^2

theorem literal_modulusSq (z theta : ℝ) (hz : 0 ≤ z) (w : ℕ) :
    (complexA (point z theta) w/(1+z^w))^2 =
      modulusSq (z^w) ((w : ℝ)*theta) := by
  have hn : ‖point z theta ^ w‖ = z^w := by
    rw [point_pow, norm_mul, Complex.norm_of_nonneg (pow_nonneg hz _),
      unit, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hre : (point z theta ^ w).re = z^w*Real.cos ((w : ℝ)*theta) := by
    rw [point_pow]
    simp only [Complex.re_ofReal_mul, unit, Complex.exp_ofReal_mul_I_re]
  have hc := Real.cos_two_mul (((w : ℝ)*theta)/2)
  have hs := Real.sin_sq_add_cos_sq (((w : ℝ)*theta)/2)
  rw [show 2*(((w : ℝ)*theta)/2) = (w : ℝ)*theta by ring] at hc
  have hcos : Real.cos ((w : ℝ)*theta) =
      1-2*Real.sin (((w : ℝ)*theta)/2)^2 := by linarith only [hc, hs]
  unfold complexA modulusSq
  rw [div_pow, norm_add_one_sq _ _ hn, hre, hcos]
  field_simp [show 1+z^w ≠ 0 by positivity] <;> ring

theorem actual_ratio_cos_lower (z theta k : ℝ) (d m lo q : ℕ)
    (hz : 0 ≤ z) (hz1 : z < 1) (hq : q ≤ 2*lo) :
    rootModBase (point z theta) d m q *
      (rootPay (reference z theta) (point z theta) (ratioWeight (point z theta))
          (fun _ => 1) d m lo q (theta*(referenceMean z (d+1) m-k)) -
       rootPay (reference z theta) (point z theta) (ratioWeight (point z theta))
          (fun x => x^2) d m lo q (theta*(referenceMean z (d+1) m-k))/2) ≤
      (unit (-k*theta)*evalC (point z theta) (family d m lo q)).re := by
  let p := reference z theta
  let t := point z theta
  let h := theta*(referenceMean z (d+1) m-k)
  have hA : ∀ w, complexA t w ≠ 0 := literal_nonzero z theta hz hz1
  have hc := root_cos_lower p t d m lo q h hq
  rw [root_payoff_factor p t (fun _ => 1) d m lo q h hq hA,
    root_payoff_factor p t (fun x => x^2) d m lo q h hq hA] at hc
  have hr : referenceTotal p (d+1) m 1 = theta*referenceMean z (d+1) m :=
    referenceTotal_scale _ theta (d+1) m 1
  have he : h-referenceTotal p (d+1) m 1 = -k*theta := by
    rw [hr]
    dsimp [h]
    ring
  rw [he] at hc
  change rootModBase t d m q *
    (rootPay p t (ratioWeight t) (fun _ => 1) d m lo q h -
      rootPay p t (ratioWeight t) (fun x => x^2) d m lo q h/2) ≤ _
  linarith only [hc]

theorem payoff_positive (p : ℕ → ℝ) (t : ℂ) (W : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hW : ∀ m j w q, 0 < W m j w q) (d m a w : ℕ) (h : ℝ) :
    0 < payoff p t W (fun _ => 1) d m a w h := by
  induction d generalizing m a w h with
  | zero => norm_num [payoff]
  | succ d ih =>
    rw [payoff]
    apply Finset.sum_pos
    · intro j _
      exact mul_pos (hW m j w 0)
        (ih (m/2) (j/2) (2*w) (h-phaseLoss p t m j w 0))
    · exact ⟨0, mem_range.mpr (by omega)⟩

theorem root_positive (p : ℕ → ℝ) (t : ℂ) (W : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hW : ∀ m j w q, 0 < W m j w q) (d m lo q : ℕ) (h : ℝ)
    (hlo : lo ≤ m) : 0 < rootPay p t W (fun _ => 1) d m lo q h := by
  unfold rootPay
  apply Finset.sum_pos
  · intro i _
    exact mul_pos (hW m (lo+i) 1 q)
      (payoff_positive p t W hW d (m/2) ((lo+i)/2) 2
        (h-phaseLoss p t m (lo+i) 1 q))
  · exact ⟨0, mem_range.mpr (by omega)⟩

theorem ratioWeight_pos (z theta : ℝ) (hz : 0 ≤ z) (hz1 : z < 1)
    (m j w q : ℕ) : 0 < ratioWeight (point z theta) m j w q := by
  have hA (v : ℕ) : 0 < complexA (point z theta) v :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm (literal_nonzero z theta hz hz1 v))
  have hB : 0 < complexB (point z theta) w := hA (2*w)
  unfold ratioWeight factorRatio
  exact pow_pos (div_pos hB (pow_pos (hA w) 2)) _

private lemma evalR_X_here (z : ℝ) : evalR z X = z :=
  Polynomial.eval₂_X _ _

theorem real_suffix_pos (z : ℝ) (hz : 0 ≤ z) (d m a w : ℕ) :
    0 < evalR z (paths d m a w) := by
  induction d generalizing m a w with
  | zero => simp [paths]
  | succ d ih =>
    simp only [paths, map_sum, map_mul, map_pow, map_add, map_one, evalR_X_here]
    apply Finset.sum_pos
    · intro j _
      exact mul_pos (mul_pos (by positivity) (by positivity))
        (ih (m/2) (j/2) (2*w))
    · exact ⟨0, mem_range.mpr (by omega)⟩

theorem real_root_pos (z : ℝ) (hz : 0 ≤ z) (d m lo q : ℕ) (hlo : lo ≤ m) :
    0 < evalR z (family d m lo q) := by
  rw [eval_family_R]
  apply Finset.sum_pos
  · intro i _
    unfold realTerm
    exact mul_pos (mul_pos (by positivity) (by positivity))
      (real_suffix_pos z hz d (m/2) ((lo+i)/2) 2)
  · exact ⟨0, mem_range.mpr (by omega)⟩

/-- Fully normalized source-level bridge: the curvature certificate can
bound the second moment of exactly the ratio-weighted law, not an
assumed independent collection of lags. -/
theorem normalized_ratio_cos_lower (z theta k : ℝ) (d m lo q : ℕ)
    (hz : 0 ≤ z) (hz1 : z < 1) (hlo : lo ≤ m) (hq : q ≤ 2*lo) :
    let t := point z theta
    let p := reference z theta
    let h := theta*(referenceMean z (d+1) m-k)
    let D := evalR z (family d m lo q)
    let H := rootPay p t (ratioWeight t) (fun _ => 1) d m lo q h
    let S := rootPay p t (ratioWeight t) (fun x => x^2) d m lo q h
    (rootModBase t d m q*H/D)*(1-S/H/2) ≤
      (unit (-k*theta)*evalC t (family d m lo q)).re/D := by
  dsimp only
  let t := point z theta
  let p := reference z theta
  let h := theta*(referenceMean z (d+1) m-k)
  let D := evalR z (family d m lo q)
  let H := rootPay p t (ratioWeight t) (fun _ => 1) d m lo q h
  let S := rootPay p t (ratioWeight t) (fun x => x^2) d m lo q h
  let B := rootModBase t d m q
  have hD : 0 < D := real_root_pos z hz d m lo q hlo
  have hH : 0 < H := root_positive p t (ratioWeight t)
    (ratioWeight_pos z theta hz hz1) d m lo q h hlo
  have hc : B*(H-S/2) ≤ (unit (-k*theta)*evalC t (family d m lo q)).re :=
    actual_ratio_cos_lower z theta k d m lo q hz hz1 hq
  change (B*H/D)*(1-S/H/2) ≤ (unit (-k*theta)*evalC t (family d m lo q)).re/D
  apply (le_div_iff₀ hD).2
  calc
    _ = B*(H-S/2) := by field_simp [hD.ne', hH.ne'] <;> ring
    _ ≤ _ := hc

/-- The actual modulus-reweighted continuation ratio in the interval
certificate, including its denominator and square-root normalization. -/
theorem literal_ratio_formula (z theta : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) (w : ℕ) :
    factorRatio (complexA (point z theta)) (complexB (point z theta)) w =
      tiltRatio z w *
        (Real.sqrt (modulusSq (z^(2*w)) (((2*w : ℕ) : ℝ)*theta)) /
          modulusSq (z^w) ((w : ℝ)*theta)) := by
  rw [← literal_modulusSq z theta hz (2*w), ← literal_modulusSq z theta hz w]
  rw [Real.sqrt_sq (show 0 ≤ complexA (point z theta) (2*w)/(1+z^(2*w)) by
    unfold complexA
    positivity)]
  unfold factorRatio tiltRatio complexA complexB
  have hA : ‖1+point z theta ^ w‖ ≠ 0 := literal_nonzero z theta hz hz1 w
  field_simp [hA, show 1+z^w ≠ 0 by positivity,
    show 1+z^(2*w) ≠ 0 by positivity] <;> ring

end

end Swarm.BBFM7.LiteralPolarPayoff
