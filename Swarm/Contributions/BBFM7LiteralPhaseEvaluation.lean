import Swarm.Contributions.BBFM7LiteralDyadicPaths
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Exact rotated source evaluation and the modulus-weighted phase payment.
The weights are norms of individual path factors, not norms of sums.
The arbitrary-depth identity includes the two deleted unit bits of the core. -/

open Polynomial Finset BinaryResearch
open scoped BigOperators

namespace Swarm.BBFM7.LiteralPhaseEvaluation
open Swarm.BBFM7.LiteralDyadicPaths

noncomputable section

def cis (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  unfold cis
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_pow (x : ℝ) (n : ℕ) : cis x ^ n = cis ((n : ℝ)*x) := by
  induction n with
  | zero => simp [cis_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← cis_add, Nat.cast_succ, add_mul, one_mul]

theorem cis_re (x : ℝ) : (cis x).re = Real.cos x := by
  simp [cis, Complex.exp_mul_I, Complex.cos_ofReal_re]

theorem cis_im (x : ℝ) : (cis x).im = Real.sin x := by
  simp [cis, Complex.exp_mul_I, Complex.sin_ofReal_re]

def point (z theta : ℝ) : ℂ := (z : ℂ) * cis theta

def angle (t : ℂ) (w : ℕ) : ℝ := Complex.arg (1+t^w)

def amplitude (t : ℂ) (w : ℕ) : ℝ := ‖1+t^w‖

theorem factor_polar (t : ℂ) (w : ℕ) :
    1+t^w = (amplitude t w : ℂ)*cis (angle t w) := by
  exact (Complex.norm_mul_exp_arg_mul_I (1+t^w)).symm

theorem point_pow (z theta : ℝ) (w : ℕ) :
    point z theta ^ w = ((z^w : ℝ) : ℂ)*cis ((w:ℝ)*theta) := by
  rw [point, mul_pow, cis_pow, ← Complex.ofReal_pow]

/-- In the strict positive tilt the right-half-plane branch is automatic
at every positive stride, for all frequencies, including above pi. -/
theorem angle_arctan (z theta : ℝ) (w : ℕ) (hz : 0 ≤ z) (hz1 : z < 1)
    (hw : 0 < w) :
    angle (point z theta) w =
      Real.arctan (z^w * Real.sin ((w:ℝ)*theta) /
        (1+z^w * Real.cos ((w:ℝ)*theta))) := by
  let a : ℂ := 1+point z theta ^ w
  have hp : 0 ≤ z^w := pow_nonneg hz _
  have hp1 : z^w < 1 := by
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
    have hv : z^v ≤ 1 := pow_le_one₀ hz hz1.le
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right hv hz).trans_lt (by simpa only [one_mul] using hz1)
  have hre : a.re = 1+z^w*Real.cos ((w:ℝ)*theta) := by
    dsimp [a]
    rw [point_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, cis_re, cis_im,
      zero_mul, sub_zero]
  have him : a.im = z^w*Real.sin ((w:ℝ)*theta) := by
    dsimp [a]
    rw [point_pow]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, cis_re, cis_im,
      zero_mul, add_zero, zero_add]
  have hlow := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos ((w:ℝ)*theta)) hp
  have ha : 0 < a.re := by rw [hre]; linarith
  have harg : |a.arg| < Real.pi/2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have harg' := abs_lt.mp harg
  change a.arg = _
  rw [← hre, ← him, ← Complex.tan_arg, Real.arctan_tan harg'.1 harg'.2]

def bitP (z : ℝ) (w : ℕ) : ℝ := z^w/(1+z^w)

def alpha (z theta : ℝ) (w : ℕ) : ℝ :=
  bitP z w*((w:ℝ)*theta)-angle (point z theta) w

def carry (t : ℂ) (w : ℕ) : ℝ := 2*angle t w-angle t (2*w)

def localPhase (t : ℂ) (m j w : ℕ) : ℝ :=
  (2*(j:ℝ))*angle t w+((m-j:ℕ):ℝ)*angle t (2*w)

def localReference (z theta : ℝ) (m w : ℕ) : ℝ :=
  2*(m:ℝ)*bitP z w*((w:ℝ)*theta)

/-- Literal phase deficit of a layer. This is the signed carry formula
used by the interval certificate, not a Gaussian approximation. -/
theorem local_phase_deficit (z theta : ℝ) (m j w : ℕ) (hj : j ≤ m) :
    localPhase (point z theta) m j w - localReference z theta m w =
      -2*(m:ℝ)*alpha z theta w-((m-j:ℕ):ℝ)*carry (point z theta) w := by
  unfold localPhase localReference alpha carry
  rw [Nat.cast_sub hj]
  ring

/-- The real phase-weighted payoff on the exact dyadic path tree. -/
def pay (t : ℂ) (F : ℝ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, _, _, _, h => F h
  | d+1, m, a, w, h =>
    ∑ j ∈ range (a+1), amplitude t w^(2*j)*amplitude t (2*w)^(m-j) *
      pay t F d (m/2) (j/2) (2*w) (h+localPhase t m j w)

def evalC (t : ℂ) : ℤ[X] →+* ℂ :=
  Polynomial.eval₂RingHom (Int.castRingHom ℂ) t

private theorem evalC_X (t : ℂ) : evalC t X = t := by
  change (X : ℤ[X]).eval₂ (Int.castRingHom ℂ) t = t
  exact Polynomial.eval₂_X _ _

theorem rotated_layer (t : ℂ) (m j w : ℕ) (h : ℝ) :
    cis h * ((1+t^w)^(2*j)*(1+t^(2*w))^(m-j)) =
      ((amplitude t w^(2*j)*amplitude t (2*w)^(m-j) : ℝ) : ℂ) *
        cis (h+localPhase t m j w) := by
  have h1 := factor_polar t w
  have h2 := factor_polar t (2*w)
  calc
    _ = cis h*(((amplitude t w : ℂ)*cis (angle t w))^(2*j)*
        (((amplitude t (2*w) : ℂ)*cis (angle t (2*w)))^(m-j))) := by rw [← h1, ← h2]
    _ = _ := by
      simp only [mul_pow, cis_pow, Complex.ofReal_mul, Complex.ofReal_pow,
        localPhase, cis_add, Nat.cast_mul, Nat.cast_ofNat]
      ring

/-- At any depth the exact rotated complex evaluation is the real
cosine payoff, with the literal product of individual norms. -/
theorem rotated_paths (t : ℂ) (d m a w : ℕ) (h : ℝ) :
    (cis h*evalC t (paths d m a w)).re =
      pay t Real.cos d m a w h := by
  induction d generalizing m a w h with
  | zero => simp [paths, pay, cis_re]
  | succ d ih =>
    simp only [paths, map_sum, map_mul, map_pow, map_add, map_one,
      evalC_X, pay, mul_sum, Complex.re_sum]
    apply sum_congr rfl
    intro j hj
    rw [← mul_assoc, rotated_layer, mul_assoc, Complex.re_ofReal_mul]
    rw [ih]

/-- The actual cutoff and exactly two unit bits removed at the root. -/
def corePay (t : ℂ) (F : ℝ → ℝ) (d m : ℕ) (h : ℝ) : ℝ :=
  ∑ j ∈ range m, amplitude t 1^(2*j)*amplitude t 2^(m-(j+1)) *
    pay t F d (m/2) ((j+1)/2) 2
      (h+localPhase t m (j+1) 1-2*angle t 1)

private theorem rotated_core_layer (t : ℂ) (m j : ℕ) (h : ℝ) :
    cis h*((1+t)^(2*j)*(1+t^2)^(m-(j+1))) =
      ((amplitude t 1^(2*j)*amplitude t 2^(m-(j+1)) : ℝ) : ℂ) *
        cis (h+localPhase t m (j+1) 1-2*angle t 1) := by
  have he : h+localPhase t m (j+1) 1-2*angle t 1 =
      h+localPhase t (m-(j+1)+j) j 1 := by
    unfold localPhase
    rw [show m-(j+1)+j-j=m-(j+1) by omega, Nat.cast_add, Nat.cast_one]
    ring
  rw [he]
  have hsub : m-(j+1)+j-j=m-(j+1) := by omega
  simpa only [pow_one, Nat.mul_one, hsub] using
    rotated_layer t (m-(j+1)+j) j 1 h

theorem rotated_core (t : ℂ) (d m : ℕ) (h : ℝ) :
    (cis h*evalC t (rootCore d m)).re = corePay t Real.cos d m h := by
  simp only [rootCore, map_sum, map_mul, map_pow, map_add, map_one,
    evalC_X, corePay, mul_sum, Complex.re_sum]
  apply sum_congr rfl
  intro j hj
  rw [← mul_assoc, rotated_core_layer, mul_assoc, Complex.re_ofReal_mul]
  rw [rotated_paths]

theorem pay_mono (t : ℂ) (F G : ℝ → ℝ) (hFG : ∀ x, F x ≤ G x)
    (d m a w : ℕ) (h : ℝ) :
    pay t F d m a w h ≤ pay t G d m a w h := by
  induction d generalizing m a w h with
  | zero => exact hFG h
  | succ d ih =>
    rw [pay, pay]
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left (ih _ _ _ _) 
    unfold amplitude
    positivity

theorem corePay_mono (t : ℂ) (F G : ℝ → ℝ) (hFG : ∀ x, F x ≤ G x)
    (d m : ℕ) (h : ℝ) :
    corePay t F d m h ≤ corePay t G d m h := by
  unfold corePay
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left (pay_mono t F G hFG _ _ _ _ _)
  unfold amplitude
  positivity

theorem pay_linear (t : ℂ) (F G : ℝ → ℝ) (a b : ℝ)
    (d m c w : ℕ) (h : ℝ) :
    pay t (fun x => a*F x+b*G x) d m c w h =
      a*pay t F d m c w h+b*pay t G d m c w h := by
  induction d generalizing m c w h with
  | zero => rfl
  | succ d ih =>
    simp only [pay, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [ih]
    ring

theorem corePay_linear (t : ℂ) (F G : ℝ → ℝ) (a b : ℝ)
    (d m : ℕ) (h : ℝ) :
    corePay t (fun x => a*F x+b*G x) d m h =
      a*corePay t F d m h+b*corePay t G d m h := by
  simp only [corePay, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [pay_linear]
  ring

/-- Exact unconditional cosine-square lower bound for the actual
root-deleted polynomial. No independence or characteristic-function
representation is a hypothesis. The mass and square are the actual
unnormalized modulus-reweighted payoffs. -/
theorem core_cosine_square (t : ℂ) (d m : ℕ) (h : ℝ) :
    corePay t (fun _ => 1) d m h -
      corePay t (fun x => x^2) d m h/2 ≤
      (cis h*evalC t (rootCore d m)).re := by
  rw [rotated_core]
  have hm := corePay_mono t (fun x => (1:ℝ)*1+(-1/2)*x^2)
    Real.cos (fun x => by
      have hx := Real.one_sub_sq_div_two_le_cos (x := x)
      linarith only [hx]) d m h
  rw [corePay_linear] at hm
  linarith only [hm]

/-- The identical bound for every literal prefix, including the source
at the full cutoff. -/
theorem paths_cosine_square (t : ℂ) (d m a w : ℕ) (h : ℝ) :
    pay t (fun _ => 1) d m a w h -
      pay t (fun x => x^2) d m a w h/2 ≤
      (cis h*evalC t (paths d m a w)).re := by
  rw [rotated_paths]
  have hm := pay_mono t (fun x => (1:ℝ)*1+(-1/2)*x^2)
    Real.cos (fun x => by
      have hx := Real.one_sub_sq_div_two_le_cos (x := x)
      linarith only [hx]) d m a w h
  rw [pay_linear] at hm
  linarith only [hm]

theorem source_cosine_square (t : ℂ) (d m : ℕ) (h : ℝ)
    (hd : m < 2^d) :
    pay t (fun _ => 1) d m m 1 h -
      pay t (fun x => x^2) d m m 1 h/2 ≤
      (cis h*evalC t (numB (2*m))).re := by
  rw [← paths_eq_numB d m hd]
  exact paths_cosine_square t d m m 1 h

/-- Reference phase sum over the exact floor capacities. -/
def reference (z theta : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | d+1, m, w => localReference z theta m w +
    reference z theta d (m/2) (2*w)

/-- Use the certificate's signed deficit and carry instead of raw angles. -/
def deficitPay (z theta : ℝ) (F : ℝ → ℝ) :
    ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, _, _, _, h => F h
  | d+1, m, a, w, h =>
    ∑ j ∈ range (a+1), amplitude (point z theta) w^(2*j) *
      amplitude (point z theta) (2*w)^(m-j) *
      deficitPay z theta F d (m/2) (j/2) (2*w)
        (h-2*(m:ℝ)*alpha z theta w-((m-j:ℕ):ℝ)*carry (point z theta) w)

theorem deficitPay_eq (z theta : ℝ) (F : ℝ → ℝ)
    (d m a w : ℕ) (ha : a ≤ m) (h : ℝ) :
    pay (point z theta) F d m a w (h-reference z theta d m w) =
      deficitPay z theta F d m a w h := by
  induction d generalizing m a w h with
  | zero => simp [pay, reference, deficitPay]
  | succ d ih =>
    rw [pay, reference, deficitPay]
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m := by have := mem_range.mp hj; omega
    have hphase := local_phase_deficit z theta m j w hjm
    have he : h-(localReference z theta m w+reference z theta d (m/2) (2*w))+
        localPhase (point z theta) m j w =
        (h-2*(m:ℝ)*alpha z theta w-((m-j:ℕ):ℝ)*carry (point z theta) w)-
          reference z theta d (m/2) (2*w) := by linarith only [hphase]
    rw [he, ih _ _ _ (by omega)]

/-- Exact root correction for the literal positive core, now using
the certificate's signed phase deficits at every level. -/
def coreDeficitPay (z theta : ℝ) (F : ℝ → ℝ) (d m : ℕ) (h : ℝ) : ℝ :=
  ∑ j ∈ range m, amplitude (point z theta) 1^(2*j) *
    amplitude (point z theta) 2^(m-(j+1)) *
    deficitPay z theta F d (m/2) ((j+1)/2) 2
      (h-2*(m:ℝ)*alpha z theta 1-
        ((m-(j+1):ℕ):ℝ)*carry (point z theta) 1-2*angle (point z theta) 1)

theorem coreDeficitPay_eq (z theta : ℝ) (F : ℝ → ℝ) (d m : ℕ) (h : ℝ) :
    corePay (point z theta) F d m (h-reference z theta (d+1) m 1) =
      coreDeficitPay z theta F d m h := by
  rw [corePay, reference, coreDeficitPay]
  apply sum_congr rfl
  intro j hj
  have hjm : j+1 ≤ m := by have := mem_range.mp hj; omega
  have hphase := local_phase_deficit z theta m (j+1) 1 hjm
  have he : h-(localReference z theta m 1+reference z theta d (m/2) (2*1))+
      localPhase (point z theta) m (j+1) 1-2*angle (point z theta) 1 =
      (h-2*(m:ℝ)*alpha z theta 1-((m-(j+1):ℕ):ℝ)*carry (point z theta) 1-
        2*angle (point z theta) 1)-reference z theta d (m/2) 2 := by
    simp only [Nat.mul_one]
    linarith only [hphase]
  rw [he, deficitPay_eq z theta F d (m/2) ((j+1)/2) 2 (by omega)]

/-- The exact source core characteristic value after rotation by the
reference mean phase, with the very same signed phase used by #160. -/
theorem literal_core_deficit_cosine (z theta h : ℝ) (d m : ℕ) :
    (cis (h-reference z theta (d+1) m 1)*evalC (point z theta) (rootCore d m)).re =
      coreDeficitPay z theta Real.cos d m h := by
  rw [rotated_core, coreDeficitPay_eq]

theorem literal_core_deficit_lower (z theta h : ℝ) (d m : ℕ) :
    coreDeficitPay z theta (fun _ => 1) d m h-
      coreDeficitPay z theta (fun x => x^2) d m h/2 ≤
      (cis (h-reference z theta (d+1) m 1)*evalC (point z theta) (rootCore d m)).re := by
  rw [← coreDeficitPay_eq, ← coreDeficitPay_eq]
  exact core_cosine_square (point z theta) d m (h-reference z theta (d+1) m 1)

/-- The modulus mass is the sum of norms of individual path products.
This identifies the actual denominator for normalized phase moments. -/
theorem pay_one (t : ℂ) (d m a w : ℕ) (h : ℝ) :
    pay t (fun _ => 1) d m a w h =
      weightedPaths (complexA t) (complexB t) d m a w := by
  induction d generalizing m a w h with
  | zero => rfl
  | succ d ih =>
    rw [pay, weightedPaths]
    apply sum_congr rfl
    intro j hj
    rw [ih]
    all_goals rfl

theorem corePay_one (t : ℂ) (d m : ℕ) (h : ℝ) :
    corePay t (fun _ => 1) d m h =
      ∑ j ∈ range m, complexA t 1^(2*j)*complexB t 1^(m-(j+1)) *
        weightedPaths (complexA t) (complexB t) d (m/2) ((j+1)/2) 2 := by
  unfold corePay
  apply sum_congr rfl
  intro j hj
  rw [pay_one]
  all_goals rfl

/-- Literal normalization by the #180 modulus ratio completion mass.
The deleted two root factors appear on the left, not in the path law. -/
theorem core_modulus_mass (t : ℂ) (hA : ∀ w, complexA t w ≠ 0)
    (d m : ℕ) (h : ℝ) :
    (complexA t 1)^2 * corePay t (fun _ => 1) d m h =
      weightedBase (complexA t) (d+1) m 1 *
        layerMass (factorRatio (complexA t) (complexB t) 1)
          (fun b => mass (factorRatio (complexA t) (complexB t)) d (m/2) b 2) m 1 m := by
  rw [corePay_one, weightedBase, layerMass]
  simp only [Nat.add_sub_cancel, Nat.mul_one]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hjm : j+1 ≤ m := by have := mem_range.mp hj; omega
  rw [weighted_paths_factor _ _ hA d (m/2) ((j+1)/2) 2 (by omega)]
  rw [show 1+j=j+1 by omega]
  have he : complexA t 1^2*(complexA t 1^(2*j)*complexB t 1^(m-(j+1))) =
      complexA t 1^(2*m)*(factorRatio (complexA t) (complexB t) 1)^(m-(j+1)) := by
    unfold factorRatio
    rw [show 2*m=2+2*j+2*(m-(j+1)) by omega,
      pow_add (complexA t 1) (2+2*j) (2*(m-(j+1))),
      pow_add (complexA t 1) 2 (2*j), div_pow,
      pow_mul (complexA t 1) 2 (m-(j+1))]
    have hn : ((complexA t 1)^2)^(m-(j+1)) ≠ 0 :=
      pow_ne_zero _ (pow_ne_zero _ (hA 1))
    field_simp [hn]
  calc
    _ = (complexA t 1^2*(complexA t 1^(2*j)*complexB t 1^(m-(j+1))))*
        (weightedBase (complexA t) d (m/2) 2*
          mass (factorRatio (complexA t) (complexB t)) d (m/2) ((j+1)/2) 2) := by ring
    _ = (complexA t 1^(2*m)*(factorRatio (complexA t) (complexB t) 1)^(m-(j+1)))*
        (weightedBase (complexA t) d (m/2) 2*
          mass (factorRatio (complexA t) (complexB t)) d (m/2) ((j+1)/2) 2) := by rw [he]
    _ = _ := by ring


end

#print axioms angle_arctan
#print axioms local_phase_deficit
#print axioms rotated_core
#print axioms core_cosine_square
#print axioms source_cosine_square
#print axioms literal_core_deficit_lower
#print axioms core_modulus_mass

end Swarm.BBFM7.LiteralPhaseEvaluation
