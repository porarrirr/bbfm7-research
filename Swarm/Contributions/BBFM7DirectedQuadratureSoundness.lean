import Swarm.Contributions.BBFM7DirectedScalarReplay
import Swarm.Contributions.BBFM7GaussianCertificatePrimitives
import Mathlib.Analysis.Real.Pi.Bounds

/-! Soundness of the actual executable #422 quadratures, using the
CI-verified #418 secant and Gaussian recurrence. In particular, positive
real damping alone is NOT enough for division by sqrtDown: the executable
grid gives a stronger lower bound, proved below. No new error constants
or external numerical integrals are introduced. -/

open Set MeasureTheory Filter
open scoped Interval

namespace Swarm.BBFM7.DirectedQuadratureSoundness

open DirectedScalarReplay GaussianCertificatePrimitives OuterFourierDamping

noncomputable section
set_option maxHeartbeats 4000000

private lemma upR (x : ℚ) : (x:ℝ) ≤ (up x:ℝ) := by
  exact_mod_cast le_up x

/-- A strictly positive rounded-down value is at least one grid unit.
This is stronger than mere positivity, and does not require cell replay. -/
theorem down_positive_grid (x : ℚ) (hx : 0 < down x) :
    1/(grid:ℚ) ≤ down x := by
  unfold down at hx ⊢
  have hg : (0:ℚ) < grid := by norm_num [grid]
  have hf : (0:ℤ) < ⌊x*(grid:ℚ)⌋ := by
    by_contra! hn
    have hn' : ((⌊x*(grid:ℚ)⌋:ℤ):ℚ) ≤ 0 := by exact_mod_cast hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn' hg.le)) hx
  have hf' : (1:ℤ) ≤ ⌊x*(grid:ℚ)⌋ := by omega
  exact div_le_div_of_nonneg_right (by exact_mod_cast hf') hg.le

theorem sqrtDown_positive_of_half_grid (d : ℚ)
    (hd : 1/(2*(grid:ℚ)) ≤ d) : 0 < sqrtDown d := by
  have hd0 : 0 ≤ d := (by norm_num [grid] : (0:ℚ) ≤ 1/(2*(grid:ℚ))).trans hd
  have h0 : 0 ≤ sqrtDown d := by unfold sqrtDown; positivity
  by_contra! h
  have hz : sqrtDown d = 0 := le_antisymm h h0
  have hs := (sqrtRound_sound d hd0).2
  rw [sqrtUp,hz,zero_add] at hs
  have hsR : Real.sqrt (d:ℝ) ≤ 1/(grid:ℝ) := by
    push_cast at hs
    exact hs
  have hq := pow_le_pow_left₀ (Real.sqrt_nonneg (d:ℝ)) hsR 2
  rw [Real.sq_sqrt (by exact_mod_cast hd0 : (0:ℝ) ≤ d)] at hq
  have hdR : (1:ℝ)/(2*(grid:ℝ)) ≤ (d:ℝ) := by
    have h' : ((1/(2*(grid:ℚ)):ℚ):ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    push_cast at h'
    exact h'
  norm_num [grid] at hdR hq
  linarith only [hdR,hq]

theorem damp_positive_grid (gs : List Group) (N : ℚ) (omitted : ℕ) (vu : ℚ)
    (h : 0 < damp gs N omitted vu) :
    1/(grid:ℚ) ≤ damp gs N omitted vu := by
  unfold damp at h ⊢
  exact down_positive_grid _ h

/-- Finite arc: outward rounding preserves both nonnegative secant
weights of the exact continuous Gaussian integral. -/
theorem secant_sound (d a b : ℚ) (r : ℕ) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ s in (a:ℝ)..(b:ℝ), s^r*Real.exp (-(d:ℝ)*s^2)) ≤
      (secant d a b r:ℝ) := by
  by_cases he : a=b
  · subst b
    simp [secant,secantData]
  have hab' : a < b := lt_of_le_of_ne hab he
  have haR : (0:ℝ) ≤ a := by exact_mod_cast ha
  have habR : (a:ℝ) < b := by exact_mod_cast hab'
  let v : ℚ := (b^(r+1)-a^(r+1))/(r+1:ℚ)
  let v2 : ℚ := (b^(r+3)-a^(r+3))/(r+3:ℚ)
  let w : ℚ := (v2-a*a*v)/(b*b-a*a)
  have hv : (v:ℝ) = mass r (a:ℝ) (b:ℝ) := by
    simp [v,mass]
  have hv2 : (v2:ℝ) = mass (r+2) (a:ℝ) (b:ℝ) := by
    simp [v2,mass, Nat.add_assoc]
    ring
  have hw : (w:ℝ) = secantMass r (a:ℝ) (b:ℝ) := by
    simp [w,secantMass,hv,hv2,pow_two]
  have hEa := (expBoxFast_sound (d*a*a) (by positivity)).2
  have hb : 0 ≤ b := ha.trans hab
  have hEb := (expBoxFast_sound (d*b*b) (mul_nonneg (mul_nonneg hd hb) hb)).2
  have hEa' : Real.exp (-(d:ℝ)*(a:ℝ)^2) ≤ ((expBoxFast (d*a*a)).2:ℝ) := by
    convert hEa using 2
    push_cast
    ring
  have hEb' : Real.exp (-(d:ℝ)*(b:ℝ)^2) ≤ ((expBoxFast (d*b*b)).2:ℝ) := by
    convert hEb using 2
    push_cast
    ring
  have h := gaussian_secant_upper r (d:ℝ) (a:ℝ) (b:ℝ) _ _ haR habR hEa' hEb'
  rw [← hv,← hw] at h
  have hpowa : a^(r+1)*a*a = a^(r+3) := by ring
  have hpowb : b^(r+1)*b*b = b^(r+3) := by ring
  have hup := upR ((expBoxFast (d*a*a)).2*(v-w)+(expBoxFast (d*b*b)).2*w)
  apply h.trans
  simpa [secant,secantData,he,v,v2,w,hpowa,hpowb] using hup

theorem arc_sound (d a b : ℚ) (r : ℕ) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ s in (a:ℝ)..(b:ℝ), s^r*Real.exp (-(d:ℝ)*s^2)) ≤
      (arc d a b r:ℝ) := by
  let c : ℚ := (a+b)/2
  have hac : a ≤ c := by dsimp [c]; linarith
  have hcb : c ≤ b := by dsimp [c]; linarith
  have hF : Continuous (fun s : ℝ => s^r*Real.exp (-(d:ℝ)*s^2)) := by fun_prop
  have hAC : IntervalIntegrable (fun s : ℝ => s^r*Real.exp (-(d:ℝ)*s^2))
      volume (a:ℝ) (c:ℝ) := hF.intervalIntegrable _ _
  have hCB : IntervalIntegrable (fun s : ℝ => s^r*Real.exp (-(d:ℝ)*s^2))
      volume (c:ℝ) (b:ℝ) := hF.intervalIntegrable _ _
  have h := intervalIntegral.integral_add_adjacent_intervals hAC hCB
  rw [← h]
  simpa [arc,secant,secantData,c] using add_le_add (secant_sound d a c r hd ha hac)
    (secant_sound d c b r hd (ha.trans hac) hcb)

private lemma gaussianI_zero (d : ℚ) :
    gaussianI d 0 = up ((887/1000:ℚ)/sqrtDown d) := by
  rfl

private lemma gaussianI_even_succ (d : ℚ) (n : ℕ) :
    gaussianI d (2*(n+1)) =
      DirectedScalarReplay.up (gaussianI d (2*n)*((2*n+1:ℕ):ℚ)/(2*d)) := by
  have h0 : (2*n)%2=0 := by omega
  have h1 : (2*(n+1))%2=0 := by omega
  have h2 : (2*n)/2=n := by omega
  have h3 : (2*(n+1))/2=n+1 := by omega
  simp [gaussianI,h1,h3,List.range_succ,List.foldl_append]

private lemma tail_even_zero (d a : ℚ) (ha : a ≠ 0) :
    tail d a 0 = up (min (gaussianI d 0) ((expBoxFast (d*a*a)).2/(2*d*a))) := by
  simp [tail,ha]

private lemma tail_even_succ (d a : ℚ) (ha : a ≠ 0) (n : ℕ) :
    tail d a (2*(n+1)) =
      DirectedScalarReplay.up ((a^(2*n+1)*(expBoxFast (d*a*a)).2+
        ((2*n+1:ℕ):ℚ)*tail d a (2*n))/(2*d)) := by
  have h0 : (2*n)%2=0 := by omega
  have h1 : (2*(n+1))%2=0 := by omega
  have h2 : (2*n)/2=n := by omega
  have h3 : (2*(n+1))/2=n+1 := by omega
  simp [tail,ha,h1,h3,List.range_succ,List.foldl_append]

/-- Exact executable whole-half-line evaluator at the even powers
used by margin. Its base is justified by pi < 3.1416, not by a
floating-point approximation to a Gaussian integral. -/
theorem gaussianI_sound_even (d : ℚ) (hd : 1/(2*(grid:ℚ)) ≤ d) (n : ℕ) :
    (∫ s in Ioi (0:ℝ), s^(2*n)*Real.exp (-(d:ℝ)*s^2)) ≤
      (gaussianI d (2*n):ℝ) := by
  have hdq : 0 < d := (by norm_num [grid] : (0:ℚ) < 1/(2*(grid:ℚ))).trans_le hd
  have hdR : (0:ℝ) < d := by exact_mod_cast hdq
  have hs : (0:ℝ) < sqrtDown d := by
    exact_mod_cast sqrtDown_positive_of_half_grid d hd
  induction n with
  | zero =>
    simp only [Nat.mul_zero,gaussianI_zero,gauss_moment_0]
    have hp : Real.pi ≤ (2*(887/1000:ℝ))^2 := by
      nlinarith only [Real.pi_lt_d4]
    have hp' := Real.sqrt_le_sqrt hp
    rw [Real.sqrt_sq (by norm_num : 0 ≤ 2*(887/1000:ℝ))] at hp'
    have hp'' : Real.sqrt Real.pi/2 ≤ (887/1000:ℝ) := by linarith only [hp']
    rw [Real.sqrt_div Real.pi_pos.le]
    calc
      _ = (Real.sqrt Real.pi/2)/Real.sqrt (d:ℝ) := by ring
      _ ≤ (887/1000:ℝ)/Real.sqrt (d:ℝ) :=
        div_le_div_of_nonneg_right hp'' (Real.sqrt_nonneg _)
      _ ≤ (887/1000:ℝ)/(sqrtDown d:ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hs (sqrtRound_sound d hdq.le).1
      _ ≤ (up ((887/1000:ℚ)/sqrtDown d):ℝ) := by
        simpa using upR ((887/1000:ℚ)/sqrtDown d)
  | succ n ih =>
    rw [gaussianI_even_succ, show 2*(n+1)=2*n+2 by omega, gauss_moment_step hdR (2*n)]
    have hmul := mul_le_mul_of_nonneg_left ih
      (show (0:ℝ) ≤ ((2*n:ℕ):ℝ)+1 by positivity)
    apply le_trans _ (upR _)
    push_cast
    push_cast at hmul
    calc
      _ = (2*(n:ℝ)+1)*(∫ s in Ioi (0:ℝ),s^(2*n)*Real.exp (-(d:ℝ)*s^2))/(2*(d:ℝ)) := by ring
      _ ≤ (2*(n:ℝ)+1)*(gaussianI d (2*n):ℝ)/(2*(d:ℝ)) :=
        div_le_div_of_nonneg_right hmul (by positivity)
      _ = _ := by ring

/-- Literal upper Mills base and positive recurrence for #422 tail.
No lower Mills approximation or subtraction is present. -/
theorem tail_sound_even (d a : ℚ) (hd : 1/(2*(grid:ℚ)) ≤ d)
    (ha : 0 ≤ a) (n : ℕ) :
    (∫ s in Ioi (a:ℝ), s^(2*n)*Real.exp (-(d:ℝ)*s^2)) ≤
      (tail d a (2*n):ℝ) := by
  by_cases haz : a=0
  · subst a
    simpa [tail] using gaussianI_sound_even d hd n
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
  have haR : (0:ℝ) < a := by exact_mod_cast ha'
  have hdq : 0 < d := (by norm_num [grid] : (0:ℚ) < 1/(2*(grid:ℚ))).trans_le hd
  have hdR : (0:ℝ) < d := by exact_mod_cast hdq
  let e := (expBoxFast (d*a*a)).2
  have he : Real.exp (-(d:ℝ)*(a:ℝ)^2) ≤ (e:ℝ) := by
    have hh := (expBoxFast_sound (d*a*a) (by positivity)).2
    convert hh using 2
    push_cast
    ring
  induction n with
  | zero =>
    rw [Nat.mul_zero,tail_even_zero d a haz]
    apply le_trans _ (upR _)
    push_cast
    apply le_min
    · have hm := setIntegral_mono_set (gauss_moment_integrable hdR 0)
        (Filter.Eventually.filter_mono MeasureTheory.ae_restrict_le
          (ae_of_all volume (fun s : ℝ => show 0 ≤ s^0*Real.exp (-(d:ℝ)*s^2) from by positivity)))
        (Filter.Eventually.of_forall (fun s (hs : s ∈ Ioi (a:ℝ)) => haR.le.trans_lt hs))
      exact hm.trans (by simpa using gaussianI_sound_even d hd 0)
    · exact (gaussian_tail_zero_upper hdR haR).trans
        (div_le_div_of_nonneg_right he (by positivity))
  | succ n ih =>
    rw [tail_even_succ d a haz, show 2*(n+1)=2*n+2 by omega,
      gaussian_tail_step hdR haR.le (2*n)]
    apply le_trans _ (upR _)
    push_cast
    have h1 := mul_le_mul_of_nonneg_left he (pow_nonneg haR.le (2*n+1))
    have h2 := mul_le_mul_of_nonneg_left ih
      (show (0:ℝ) ≤ ((2*n:ℕ):ℝ)+1 by positivity)
    push_cast at h2
    calc
      _ = ((a:ℝ)^(2*n+1)*Real.exp (-(d:ℝ)*(a:ℝ)^2)+
        (2*(n:ℝ)+1)*(∫ s in Ioi (a:ℝ), s^(2*n)*Real.exp (-(d:ℝ)*s^2)))/(2*(d:ℝ)) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (add_le_add h1 h2) (by positivity)

/-- All finite or half-infinite enclosing slabs, including an empty
actual interval, are bounded by the unchanged #422 moment function. -/
theorem moment_interval_sound_even (d a : ℚ) (b : Option ℚ) (n : ℕ)
    (l u : ℝ) (hd : 1/(2*(grid:ℚ)) ≤ d) (ha : 0 ≤ a)
    (hal : (a:ℝ) ≤ l) (hlu : l ≤ u)
    (hub : ∀ v : ℚ, b=some v → u ≤ (v:ℝ)) :
    (∫ s in l..u, s^(2*n)*Real.exp (-(d:ℝ)*s^2)) ≤
      (moment d a b (2*n):ℝ) := by
  have hdq : 0 < d := (by norm_num [grid] : (0:ℚ) < 1/(2*(grid:ℚ))).trans_le hd
  have hdR : (0:ℝ) < d := by exact_mod_cast hdq
  have haR : (0:ℝ) ≤ a := by exact_mod_cast ha
  have hF : Continuous (fun s : ℝ => s^(2*n)*Real.exp (-(d:ℝ)*s^2)) := by fun_prop
  cases b with
  | none =>
    rw [moment,intervalIntegral.integral_of_le hlu,integral_Ioc_eq_integral_Ioo]
    have hdom := (gauss_moment_integrable hdR (2*n)).mono_set (Ioi_subset_Ioi haR)
    have hm := setIntegral_mono_set hdom
      (Filter.Eventually.filter_mono MeasureTheory.ae_restrict_le
        (ae_of_all volume (fun s : ℝ => show 0 ≤ s^(2*n)*Real.exp (-(d:ℝ)*s^2) from
          mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg s) n)
            (Real.exp_pos _).le)))
      (Filter.Eventually.of_forall (fun s (hs : s∈Ioo l u) =>
        hal.trans_lt (mem_Ioo.mp hs).1))
    exact hm.trans (tail_sound_even d a hd ha n)
  | some b =>
    have hu := hub b rfl
    have hab : a ≤ b := by exact_mod_cast hal.trans (hlu.trans hu)
    have hInt (x y : ℝ) : IntervalIntegrable
        (fun s : ℝ => s^(2*n)*Real.exp (-(d:ℝ)*s^2)) volume x y :=
      hF.intervalIntegrable _ _
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hInt (a:ℝ) l) (hInt l u)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hInt (a:ℝ) u) (hInt u (b:ℝ))
    have hnon (x y : ℝ) (hxy : x ≤ y) :
        0 ≤ ∫ s in x..y,s^(2*n)*Real.exp (-(d:ℝ)*s^2) := by
      apply intervalIntegral.integral_nonneg hxy
      intro s _
      exact mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg s) n) (Real.exp_pos _).le
    have h1 := hnon (a:ℝ) l hal
    have h2 := hnon u (b:ℝ) hu
    have h3 := arc_sound d a b (2*n) hdq.le ha hab
    unfold moment
    linarith only [hsplit1,hsplit2,h1,h2,h3]

end

#print axioms down_positive_grid
#print axioms sqrtDown_positive_of_half_grid
#print axioms secant_sound
#print axioms gaussianI_sound_even
#print axioms tail_sound_even
#print axioms moment_interval_sound_even

end Swarm.BBFM7.DirectedQuadratureSoundness
