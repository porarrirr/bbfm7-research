import Swarm.Contributions.BBFM7FinePhase

noncomputable section
namespace Swarm.BBFM7.FinePhase
open Finset

/-- The phase function is the actual principal argument of the normalized factor. -/
theorem phase_eq_arg {z x : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
    phase z x = Complex.arg
      (((1+z*Real.cos x)/(1+z) : ℝ) +
        ((z*Real.sin x/(1+z) : ℝ) : ℂ)*Complex.I) := by
  let a : ℂ := (((1+z*Real.cos x)/(1+z) : ℝ) +
        ((z*Real.sin x/(1+z) : ℝ) : ℂ)*Complex.I)
  have hr : a.re = (1+z*Real.cos x)/(1+z) := by
    dsimp [a]
    simp
    have hc : ((z*Real.sin x/(1+z):ℝ):ℂ) =
        (z:ℂ)*Complex.sin (x:ℂ)/(1+(z:ℂ)) := by
      rw [← Complex.ofReal_sin]
      simp
    rw [← hc]
    exact Complex.ofReal_im _
  have hi : a.im = z*Real.sin x/(1+z) := by
    dsimp [a]
    simp
    have hc : ((z*Real.sin x/(1+z):ℝ):ℂ) =
        (z:ℂ)*Complex.sin (x:ℂ)/(1+(z:ℂ)) := by
      rw [← Complex.ofReal_sin]
      simp
    rw [← hc]
    exact Complex.ofReal_re _
  have h1 : 0 < 1+z := by positivity
  have hd : 0 < 1+z*Real.cos x := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x) hz]
  have hrp : 0 < a.re := by rw [hr]; exact div_pos hd h1
  have ha : |Complex.arg a| < Real.pi/2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hrp)
  obtain ⟨hl, hu⟩ := abs_lt.mp ha
  have ht : Real.tan (Complex.arg a) = z*Real.sin x/(1+z*Real.cos x) := by
    rw [Complex.tan_arg, hr, hi]
    field_simp [h1.ne', hd.ne']
  change phase z x = Complex.arg a
  unfold phase
  rw [← ht, Real.arctan_tan hl hu]

/-- The skew coefficient vanishes to first order in the small tilt.
This improves the omitted fine-scale phase bound by a full power of the mesh. -/
theorem deficit_fine {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hx1 : x ≤ 1/2) :
    0 ≤ deficit (Real.exp (-t)) x ∧
      deficit (Real.exp (-t)) x ≤ t*x^3/6 := by
  let z := Real.exp (-t)
  have hz : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg : 1-z ≤ t := by
    have h := Real.add_one_le_exp (-t)
    linarith
  have h1 : 0 < 1+z := by positivity
  have hv := variance_bounds hz.le
  have hsk : skew z = variance z*((1-z)/(1+z)) := by
    unfold skew variance
    field_simp [h1.ne']

  have hr : (1-z)/(1+z) ≤ t := by
    apply (div_le_iff₀ h1).2
    nlinarith [mul_nonneg ht.le hz.le]
  have hk : skew z ≤ t/4 := by
    rw [hsk]
    calc
      variance z*((1-z)/(1+z)) ≤ variance z*t :=
        mul_le_mul_of_nonneg_left hr hv.1
      _ ≤ t/4 := by linarith [mul_le_mul_of_nonneg_right hv.2 ht.le]
  have hx2 : x^2 ≤ 1/4 := by nlinarith
  have hvx : variance z*x^2 ≤ 1/16 := by
    calc
      variance z*x^2 ≤ (1/4)*x^2 := mul_le_mul_of_nonneg_right hv.2 (sq_nonneg _)
      _ ≤ 1/16 := by linarith
  have hB : 0 < 1-variance z*x^2 := by linarith
  have hK : skew z ≤ t*(1-variance z*x^2) := by
    nlinarith [mul_le_mul_of_nonneg_left hvx ht.le]
  change 0 ≤ deficit z x ∧ deficit z x ≤ t*x^3/6
  refine ⟨(deficit_small hz.le hz1.le hx hx1).1, (deficit_interval hz.le hz1.le hx hx1).2.trans ?_⟩
  apply (div_le_iff₀ (show 0 < 6*(1-variance z*x^2) by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_right hK (show 0 ≤ x^3 by positivity)]

private theorem eighth_sum (n : ℕ) :
    (∑ i ∈ range n, (1/8 : ℝ)^i) + (8/7)*(1/8 : ℝ)^n = 8/7 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    linarith

theorem dyadic_cube_sum (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∑ i ∈ range n, (T*(1/2 : ℝ)^i)^3) ≤ (8/7)*T^3 := by
  have hsum : (∑ i ∈ range n, (1/8 : ℝ)^i) ≤ 8/7 := by
    have h := eighth_sum n
    have hp : 0 ≤ (8/7 : ℝ)*(1/8 : ℝ)^n := by positivity
    linarith
  have he : (∑ i ∈ range n, (T*(1/2 : ℝ)^i)^3) =
      T^3 * (∑ i ∈ range n, (1/8 : ℝ)^i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_pow, ← pow_mul, Nat.mul_comm i 3, pow_mul]
    norm_num
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ T^3 by positivity)]

/-- All existing omitted fine levels, in reverse order; absent levels do not
need a fictitious lower count. The count hypothesis follows from floor(m/w). -/
theorem omitted_fine_phase (n : ℕ) {T N beta : ℝ} (m : ℕ → ℝ)
    (hT : 0 < T) (hTmax : T ≤ 1/8192) (hN : 0 ≤ N)
    (hb : 0 ≤ beta) (hbmax : beta ≤ 8)
    (hm : ∀ i ∈ range n, 0 ≤ m i)
    (hc : ∀ i ∈ range n, m i*(T*(1/2 : ℝ)^i) ≤ N) :
    (∑ i ∈ range n, 2*m i*deficit (Real.exp (-(T*(1/2 : ℝ)^i)))
        (beta*(T*(1/2 : ℝ)^i))) ≤ N*beta^3/4096^3 := by
  let t : ℕ → ℝ := fun i => T*(1/2 : ℝ)^i
  have hpos : ∀ i, 0 < t i := by intro i; dsimp [t]; positivity
  have htmax : ∀ i, t i ≤ T := by
    intro i
    have h : (1/2 : ℝ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [t]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h hT.le
  have hpoint : ∀ i ∈ range n,
      2*m i*deficit (Real.exp (-t i)) (beta*t i) ≤ N*beta^3*(t i)^3 := by
    intro i hi
    have ht := hpos i
    have hti : t i ≤ 1/8192 := (htmax i).trans hTmax
    have hx : 0 ≤ beta*t i := by positivity
    have hx1 : beta*t i ≤ 1/2 := by
      have h := mul_le_mul hbmax hti ht.le (by norm_num : (0:ℝ) ≤ 8)
      linarith
    have hd := (deficit_fine ht hx hx1).2
    have hmc : m i*t i ≤ N := hc i hi
    calc
      2*m i*deficit (Real.exp (-t i)) (beta*t i) ≤
          2*m i*(t i*(beta*t i)^3/6) :=
        mul_le_mul_of_nonneg_left hd (by have h := hm i hi; positivity)
      _ ≤ N*beta^3*(t i)^3 := by
        have hprod := mul_le_mul_of_nonneg_right hmc (show 0 ≤ beta^3*(t i)^3 by positivity)
        have h0 : 0 ≤ m i*t i*beta^3*(t i)^3 := by have h := hm i hi; positivity
        nlinarith
  have hsum : (∑ i ∈ range n, (t i)^3) ≤ (1/4096 : ℝ)^3 := by
    have h := dyadic_cube_sum n hT.le
    have hp := pow_le_pow_left₀ hT.le hTmax 3
    change (∑ i ∈ range n, (T*(1/2 : ℝ)^i)^3) ≤ _
    linarith
  change (∑ i ∈ range n, 2*m i*deficit (Real.exp (-t i)) (beta*t i)) ≤ _
  calc
    _ ≤ ∑ i ∈ range n, N*beta^3*(t i)^3 := sum_le_sum hpoint
    _ = N*beta^3*(∑ i ∈ range n, (t i)^3) := by rw [mul_sum]
    _ ≤ N*beta^3*(1/4096 : ℝ)^3 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end Swarm.BBFM7.FinePhase
