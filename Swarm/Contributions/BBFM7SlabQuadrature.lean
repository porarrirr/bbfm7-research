import Swarm.Contributions.BBFM7SlabSourceBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Upper-only Gaussian quadrature for the simplified 512-cell source
certificate. Finite arcs use a secant in squared frequency, with exact
polynomial masses. No Mills lower bound and no signed tail subtraction
are needed. -/

open Finset MeasureTheory Set Filter
open scoped BigOperators Interval

namespace Swarm.BBFM7.SlabQuadrature

open OuterFourierDamping ExactShiftedGaussian
open SlabSourceBounds

noncomputable section

def mass (r : ℕ) (a b : ℝ) : ℝ :=
  (b^(r+1)-a^(r+1))/(r+1:ℝ)

def secantMass (r : ℕ) (a b : ℝ) : ℝ :=
  (mass (r+2) a b-a^2*mass r a b)/(b^2-a^2)

theorem mass_eq_integral (r : ℕ) (a b : ℝ) :
    (∫ s in a..b,s^r) = mass r a b := by
  simp [mass]

private lemma squares_gap {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < b^2-a^2 := by
  nlinarith only [mul_pos (sub_pos.mpr hab) (show 0 < b+a by linarith)]

/-- The integral of the affine weight in squared frequency is exactly
the rational expression used in the external checker. -/
theorem secant_mass_eq_integral (r : ℕ) (a b : ℝ) :
    (∫ s in a..b,s^r*((s^2-a^2)/(b^2-a^2))) =
      secantMass r a b := by
  have he : (fun s : ℝ => s^r*((s^2-a^2)/(b^2-a^2))) =
      (fun s => (s^(r+2)-a^2*s^r)/(b^2-a^2)) := by
    funext s
    rw [pow_add]
    ring
  rw [he,intervalIntegral.integral_div,
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,mass_eq_integral,mass_eq_integral]
  rfl

theorem secant_mass_bounds (r : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    0 ≤ secantMass r a b ∧ secantMass r a b ≤ mass r a b := by
  let t := fun s : ℝ => (s^2-a^2)/(b^2-a^2)
  have hgap := squares_gap ha hab
  have ht (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ t s ∧ t s ≤ 1 := by
    have hs0 := ha.trans hs.1
    have h1 := pow_le_pow_left₀ ha hs.1 2
    have h2 := pow_le_pow_left₀ hs0 hs.2 2
    dsimp [t]
    exact ⟨div_nonneg (sub_nonneg.mpr h1) hgap.le,
      (div_le_one hgap).2 (by linarith only [h2])⟩
  rw [← secant_mass_eq_integral,← mass_eq_integral]
  constructor
  · apply intervalIntegral.integral_nonneg hab.le
    intro s hs
    exact mul_nonneg (pow_nonneg (ha.trans hs.1) _) (ht s hs).1
  · apply intervalIntegral.integral_mono_on hab.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro s hs
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht s hs).2
      (pow_nonneg (ha.trans hs.1) r)

/-- Upper bound for a whole finite Gaussian arc by a convex secant.
The constants at the endpoints may themselves be rational outward
exponential upper bounds. -/
theorem gaussian_secant_upper (r : ℕ) (D a b E₀ E₁ : ℝ)
    (ha : 0 ≤ a) (hab : a < b)
    (hE₀ : Real.exp (-D*a^2) ≤ E₀) (hE₁ : Real.exp (-D*b^2) ≤ E₁) :
    (∫ s in a..b,s^r*Real.exp (-D*s^2)) ≤
      E₀*(mass r a b-secantMass r a b)+E₁*secantMass r a b := by
  let t := fun s : ℝ => (s^2-a^2)/(b^2-a^2)
  have hgap := squares_gap ha hab
  have ht (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ t s ∧ t s ≤ 1 := by
    have h1 := pow_le_pow_left₀ ha hs.1 2
    have h2 := pow_le_pow_left₀ (ha.trans hs.1) hs.2 2
    dsimp [t]
    exact ⟨div_nonneg (sub_nonneg.mpr h1) hgap.le,
      (div_le_one hgap).2 (by linarith only [h2])⟩
  let F := fun s : ℝ => s^r*Real.exp (-D*s^2)
  let G := fun s : ℝ => E₀*(s^r-s^r*t s)+E₁*(s^r*t s)
  have hF : IntervalIntegrable F volume a b := Continuous.intervalIntegrable
    (by dsimp [F]; fun_prop) _ _
  have hG : IntervalIntegrable G volume a b := Continuous.intervalIntegrable
    (by dsimp [G,t]; fun_prop) _ _
  have hle : (∫ s in a..b,F s) ≤ ∫ s in a..b,G s := by
    apply intervalIntegral.integral_mono_on hab.le hF hG
    intro s hs
    have hsec := JointGaussianRecoveredDamping.exp_secant
      (-D*a^2) (-D*b^2) (t s) (ht s hs).1 (ht s hs).2
    have he : (1-t s)*(-D*a^2)+t s*(-D*b^2) = -D*s^2 := by
      dsimp [t]
      field_simp [hgap.ne']
      ring
    rw [he] at hsec
    have hh := hsec.trans (add_le_add
      (mul_le_mul_of_nonneg_left hE₀ (sub_nonneg.mpr (ht s hs).2))
      (mul_le_mul_of_nonneg_left hE₁ (ht s hs).1))
    have h := mul_le_mul_of_nonneg_left hh (pow_nonneg (ha.trans hs.1) r)
    dsimp [F,G]
    nlinarith only [h]
  have hgi : (∫ s in a..b,G s) =
      E₀*(mass r a b-secantMass r a b)+E₁*secantMass r a b := by
    dsimp [G]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by dsimp [t]; fun_prop) _ _)
      (Continuous.intervalIntegrable (by dsimp [t]; fun_prop) _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by dsimp [t]; fun_prop) _ _),
      mass_eq_integral]
    dsimp [t]
    rw [secant_mass_eq_integral]
  exact hle.trans_eq hgi

/-- Gaussian tail recurrence on an arbitrary nonnegative lower endpoint.
The proof is the verified #410 half-line integration-by-parts proof,
retaining its nonzero lower boundary instead of setting it to zero. -/
theorem gaussian_tail_step {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (n : ℕ) :
    (∫ s in Ioi a, s^(n+2)*Real.exp (-d*s^2)) =
      a^(n+1)*Real.exp (-d*a^2)/(2*d)+
        ((n+1:ℝ)/(2*d))*(∫ s in Ioi a,s^n*Real.exp (-d*s^2)) := by
  let F : ℝ → ℝ := fun s => -s ^ (n + 1) * Real.exp (-d * s ^ 2) / (2 * d)
  let f : ℝ → ℝ := fun s =>
    s ^ (n + 2) * Real.exp (-d * s ^ 2) - ((n + 1 : ℝ) / (2 * d)) * (s ^ n * Real.exp (-d * s ^ 2))
  have hderiv : ∀ s, HasDerivAt F (f s) s := by
    intro s
    have h1 : HasDerivAt (fun x => -x ^ (n + 1)) (-((n + 1 : ℝ) * s ^ n)) s := by
      exact ((hasDerivAt_pow (n + 1) s).neg).congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun x => Real.exp (-d * x ^ 2))
        (Real.exp (-d * s ^ 2) * (-d * (2 * s))) s := by
      have hsq : HasDerivAt (fun x => -d * x ^ 2) (-d * (2 * s)) s :=
        ((hasDerivAt_pow 2 s).const_mul (-d)).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp (-d * s ^ 2)).comp s hsq
    have hmul := (h1.mul h2).div_const (2 * d)
    exact hmul.congr_deriv (by dsimp [f]; field_simp [hd.ne']; ring)
  have hint : IntegrableOn f (Ioi a) :=
    ((gauss_moment_integrable hd (n + 2)).sub ((gauss_moment_integrable hd n).const_mul _)).mono_set (Ioi_subset_Ioi ha)
  have hzero : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun s : ℝ => s ^ (n + 1) * Real.exp (-d * s ^ 2))
        Filter.atTop (nhds 0) := by
      -- For s >= 1: exp(d s^2) >= (d s^2)^(n+1) / (n+1)!, so
      -- s^(n+1) * exp(-d s^2) <= ((n+1)! / d^(n+1)) * s⁻¹ -> 0.
      let C : ℝ := (Nat.factorial (n + 1) : ℝ) / d ^ (n + 1)
      have hdom : Filter.Tendsto (fun s : ℝ => C * s⁻¹) Filter.atTop (nhds 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul C
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
      have hs0 : 0 < s := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp_ge : (d * s ^ 2) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) ≤ Real.exp (d * s ^ 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (x := d * s ^ 2) (by positivity) (n + 2)
        have hsingle : (d * s ^ 2) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) ≤
            ∑ i ∈ range (n + 2), (d * s ^ 2) ^ i / (Nat.factorial i : ℝ) :=
          Finset.single_le_sum (f := fun i => (d * s ^ 2) ^ i / (Nat.factorial i : ℝ))
            (fun i _ => by positivity) (by simp)
        exact hsingle.trans hsum
      have hexp_inv : Real.exp (-d * s ^ 2) ≤ (Nat.factorial (n + 1) : ℝ) / (d * s ^ 2) ^ (n + 1) := by
        rw [show -d * s ^ 2 = -(d * s ^ 2) by ring, Real.exp_neg]
        have hpos1 : 0 < (d * s ^ 2) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by positivity
        have hinv := inv_anti₀ hpos1 hexp_ge
        rwa [inv_div] at hinv
      have hmul := mul_le_mul_of_nonneg_left hexp_inv (pow_nonneg hs0.le (n + 1))
      have hs_pow : s ^ (n + 2) ≤ (s ^ 2) ^ (n + 1) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hs (by omega)
      have hle_C : s ^ (n + 1) * ((Nat.factorial (n + 1) : ℝ) / (d * s ^ 2) ^ (n + 1)) ≤ C * s⁻¹ := by
        dsimp [C]
        rw [mul_pow, ← div_eq_mul_inv]
        have hpos_d : 0 < d ^ (n + 1) := pow_pos hd (n + 1)
        have hpos_s2 : 0 < (s ^ 2) ^ (n + 1) := by positivity
        have hrew1 : s ^ (n + 1) * ((Nat.factorial (n + 1) : ℝ) / (d ^ (n + 1) * (s ^ 2) ^ (n + 1))) =
            ((Nat.factorial (n + 1) : ℝ) / d ^ (n + 1)) * (s ^ (n + 1) / (s ^ 2) ^ (n + 1)) := by
          ring
        rw [hrew1]
        have hfrac : s ^ (n + 1) / (s ^ 2) ^ (n + 1) ≤ 1 / s := by
          rw [div_le_div_iff₀ hpos_s2 hs0, one_mul]
          have : s ^ (n + 1) * s = s ^ (n + 2) := by ring
          linarith only [this, hs_pow]
        have h2 := mul_le_mul_of_nonneg_left hfrac
          (show 0 ≤ (Nat.factorial (n + 1) : ℝ) / d ^ (n + 1) by positivity)
        have hrew2 : ((Nat.factorial (n + 1) : ℝ) / d ^ (n + 1)) * (1 / s) =
            (Nat.factorial (n + 1) : ℝ) / d ^ (n + 1) / s := by ring
        linarith only [h2, hrew2]
      exact hmul.trans hle_C
    have hF : F = fun s => (-1 / (2 * d)) * (s ^ (n + 1) * Real.exp (-d * s ^ 2)) := by
      funext s; dsimp [F]; ring
    rw [hF]
    simpa using hlim.const_mul (-1 / (2 * d))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s _ => hderiv s) hint hzero
  have h2 := (gauss_moment_integrable hd (n+2)).mono_set (Ioi_subset_Ioi ha)
  have hn := (gauss_moment_integrable hd n).mono_set (Ioi_subset_Ioi ha)
  rw [integral_sub h2 (hn.const_mul _),integral_const_mul] at hftc
  dsimp [F] at hftc
  calc
    _ = (0 - -a^(n+1)*Real.exp (-d*a^2)/(2*d))+
        ((n+1:ℝ)/(2*d))*(∫ s in Ioi a,s^n*Real.exp (-d*s^2)) :=
      sub_eq_iff_eq_add.mp hftc
    _ = _ := by ring

theorem gaussian_tail_one {d : ℝ} (hd : 0 < d) (a : ℝ) (ha : 0 ≤ a) :
    (∫ s in Ioi a,s^1*Real.exp (-d*s^2)) =
      Real.exp (-d*a^2)/(2*d) := by
  let F := fun s : ℝ => -Real.exp (-d*s^2)/(2*d)
  have hderiv (s : ℝ) : HasDerivAt F (s^1*Real.exp (-d*s^2)) s := by
    have hsq : HasDerivAt (fun x : ℝ => -d*x^2) (-d*(2*s)) s :=
      ((hasDerivAt_pow 2 s).const_mul (-d)).congr_deriv (by ring)
    have h := (((Real.hasDerivAt_exp (-d*s^2)).comp s hsq).neg).div_const (2*d)
    exact h.congr_deriv (by field_simp [hd.ne'])
  have hint := (gauss_moment_integrable hd 1).mono_set (Ioi_subset_Ioi ha)
  have hlim : Tendsto (fun s : ℝ => Real.exp (-d*s^2)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.2 hd))
  have hF : F = fun s => (-1/(2*d))*Real.exp (-d*s^2) := by
    funext s; dsimp [F]; ring
  have hzero : Tendsto F atTop (nhds 0) := by
    rw [hF]
    simpa using hlim.const_mul (-1/(2*d))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s _ => hderiv s) hint hzero
  dsimp [F] at h
  calc
    _ = 0 - -Real.exp (-d*a^2)/(2*d) := h
    _ = _ := by ring

/-- Upper Mills payment only. The lower Mills inequality is absent from
the new finite-arc certificate and is deliberately not formalized. -/
theorem gaussian_tail_zero_upper {d a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    (∫ s in Ioi a,s^0*Real.exp (-d*s^2)) ≤
      Real.exp (-d*a^2)/(2*d*a) := by
  have h0 := (gauss_moment_integrable hd 0).mono_set (Ioi_subset_Ioi ha.le)
  have h1 := (gauss_moment_integrable hd 1).mono_set (Ioi_subset_Ioi ha.le)
  have hle : ∀ᵐ s ∂(volume.restrict (Ioi a)),
      s^0*Real.exp (-d*s^2) ≤ (1/a)*(s^1*Real.exp (-d*s^2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : a ≤ s := (mem_Ioi.mp hs).le
    have h := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ ha).2 (by simpa using hs') : (1:ℝ) ≤ s/a)
      (Real.exp_nonneg (-d*s^2))
    simpa only [pow_zero,pow_one,one_mul,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using h
  calc
    _ ≤ ∫ s in Ioi a,(1/a)*(s^1*Real.exp (-d*s^2)) :=
      integral_mono_ae h0 (h1.const_mul _) hle
    _ = _ := by
      rw [integral_const_mul,gaussian_tail_one hd a ha.le]
      ring

/-- Exact real counterpart of the even-power scalar checker tail.
Unlike the old signed subtraction, every recurrence coefficient is
nonnegative. It is a closed expression, not an unevaluated integral. -/
def evenTail (d a : ℝ) : ℕ → ℝ
  | 0 => if a=0 then Real.sqrt (Real.pi/d)/2
    else min (Real.sqrt (Real.pi/d)/2) (Real.exp (-d*a^2)/(2*d*a))
  | n+1 => (a^(2*n+1)*Real.exp (-d*a^2)+(2*(n:ℝ)+1)*evenTail d a n)/(2*d)

theorem evenTail_sound (d a : ℝ) (hd : 0 < d) (ha : 0 ≤ a) (n : ℕ) :
    (∫ s in Ioi a,s^(2*n)*Real.exp (-d*s^2)) ≤ evenTail d a n := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero,evenTail]
    by_cases h : a=0
    · subst a
      rw [ite_eq_left rfl,gauss_moment_0]
    · rw [ite_eq_right h]
      apply le_min
      · rw [← gauss_moment_0 (d := d)]
        exact setIntegral_mono_set (gauss_moment_integrable hd 0)
          (ae_of_all _ (fun s => by positivity))
          (Filter.Eventually.of_forall (fun s hs => ha.trans_lt hs))
      · exact gaussian_tail_zero_upper hd (lt_of_le_of_ne ha (Ne.symm h))
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,gaussian_tail_step hd ha (2*n),evenTail]
    push_cast
    apply (le_div_iff₀ (show 0 < 2*d by positivity)).2
    have h1 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 2*(n:ℝ)+1 by positivity)
    have hc : (2*d)*((2*(n:ℝ)+1)/(2*d)) = 2*(n:ℝ)+1 := by field_simp
    have hp : (2*d)*(a^(2*n+1)*Real.exp (-d*a^2)/(2*d)) =
        a^(2*n+1)*Real.exp (-d*a^2) := by field_simp
    calc
      _ = (2*d)*(a^(2*n+1)*Real.exp (-d*a^2)/(2*d))+
          ((2*d)*((2*(n:ℝ)+1)/(2*d)))*(∫ s in Ioi a,s^(2*n)*Real.exp (-d*s^2)) := by ring
      _ ≤ _ := by rw [hc,hp]; linarith only [h1]

def secantReal (d a b : ℝ) (r : ℕ) : ℝ :=
  if a=b then 0 else Real.exp (-d*a^2)*(mass r a b-secantMass r a b)+
    Real.exp (-d*b^2)*secantMass r a b

theorem secantReal_sound (d a b : ℝ) (r : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ s in a..b,s^r*Real.exp (-d*s^2)) ≤ secantReal d a b r := by
  by_cases h : a=b
  · subst b
    simp [secantReal]
  · unfold secantReal
    rw [ite_eq_right h]
    exact gaussian_secant_upper r d a b _ _ ha (lt_of_le_of_ne hab h) le_rfl le_rfl

def evenMoment (d a : ℝ) (b : Option ℝ) (n : ℕ) : ℝ :=
  match b with
  | none => evenTail d a n
  | some u => secantReal d a ((a+u)/2) (2*n)+
    secantReal d ((a+u)/2) u (2*n)

/-- Integrate over any finite subinterval of the fixed enclosing
frequency slab. In the unbounded N band its enclosing endpoint is
none, and the exact positive recurrence pays the entire half-line. -/
theorem evenMoment_sound (d a l u : ℝ) (b : Option ℝ) (n : ℕ)
    (hd : 0 < d) (ha : 0 ≤ a) (hal : a ≤ l) (hlu : l ≤ u)
    (hb : ∀ v, b=some v → u ≤ v) :
    (∫ s in l..u,s^(2*n)*Real.exp (-d*s^2)) ≤ evenMoment d a b n := by
  have hc : Continuous (fun s : ℝ => s^(2*n)*Real.exp (-d*s^2)) := by fun_prop
  have hnon (x y : ℝ) (hxy : x ≤ y) (hx : 0 ≤ x) :
      0 ≤ ∫ s in x..y,s^(2*n)*Real.exp (-d*s^2) :=
    intervalIntegral.integral_nonneg hxy (fun s hs =>
      mul_nonneg (pow_nonneg (hx.trans hs.1) _) (Real.exp_nonneg _))
  cases b with
  | none =>
    rw [evenMoment,intervalIntegral.integral_of_le hlu]
    have hdom := (gauss_moment_integrable hd (2*n)).mono_set (Ioi_subset_Ioi ha)
    exact (setIntegral_mono_set hdom (ae_of_all _ (fun s => by
      change 0 ≤ s^(2*n)*Real.exp (-d*s^2)
      rw [pow_mul]
      positivity))
      (Filter.Eventually.of_forall (fun s (hs : s ∈ Ioc l u) => show s ∈ Ioi a from hal.trans_lt hs.1))).trans
        (evenTail_sound d a hd ha n)
  | some b =>
    have hub := hb b rfl
    have hab := hal.trans (hlu.trans hub)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) a l) (hc.intervalIntegrable (μ := MeasureTheory.volume) l u)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) a u) (hc.intervalIntegrable (μ := MeasureTheory.volume) u b)
    have hm1 : a ≤ (a+b)/2 := by linarith
    have hm2 : (a+b)/2 ≤ b := by linarith
    have hsplit3 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := MeasureTheory.volume) a ((a+b)/2)) (hc.intervalIntegrable (μ := MeasureTheory.volume) ((a+b)/2) b)
    have h1 := secantReal_sound d a ((a+b)/2) (2*n) ha hm1
    have h2 := secantReal_sound d ((a+b)/2) b (2*n) (ha.trans hm1) hm2
    have h3 := hnon a l hal ha
    have h4 := hnon u b hub (ha.trans (hal.trans hlu))
    unfold evenMoment
    linarith only [hsplit1,hsplit2,hsplit3,h1,h2,h3,h4]

/-- The actual half-line Gaussian moment is also bounded by the
same tail evaluator. This is used by the Gaussian reference tail. -/
theorem evenMoment_tail_sound (d a l : ℝ) (n : ℕ)
    (hd : 0 < d) (ha : 0 ≤ a) (hal : a ≤ l) :
    (∫ s in Ioi l,s^(2*n)*Real.exp (-d*s^2)) ≤ evenMoment d a none n := by
  have hdom := (gauss_moment_integrable hd (2*n)).mono_set (Ioi_subset_Ioi ha)
  exact (setIntegral_mono_set hdom (ae_of_all _ (fun s => by
    change 0 ≤ s^(2*n)*Real.exp (-d*s^2)
    rw [pow_mul]
    positivity)) (Filter.Eventually.of_forall (fun s hs => hal.trans_lt hs))).trans
      (evenTail_sound d a hd ha n)

end

#print axioms evenTail_sound
#print axioms evenMoment_sound
#print axioms evenMoment_tail_sound

end Swarm.BBFM7.SlabQuadrature
