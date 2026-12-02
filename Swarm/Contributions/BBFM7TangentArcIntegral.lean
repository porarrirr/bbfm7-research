import Swarm.Contributions.BBFM7ModerateSlabDamping

open Finset MeasureTheory Set Polynomial BinaryResearch
open scoped BigOperators Interval

namespace Swarm.BBFM7.TangentOuterArc
noncomputable section

def scale (V : ℝ) : ℝ := V * Real.sqrt V

def kernel (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  2*(1-Real.cos x)*|f x|

lemma kernel_continuous (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (kernel f) := by
  unfold kernel
  fun_prop

lemma kernel_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ kernel f x := by
  unfold kernel
  exact mul_nonneg (by linarith [Real.cos_le_one x]) (abs_nonneg _)

lemma kernel_le_sq (f : ℝ → ℝ) (x : ℝ) :
    kernel f x ≤ x^2*|f x| := by
  unfold kernel
  exact mul_le_mul_of_nonneg_right
    (by linarith [Real.one_sub_sq_div_two_le_cos (x:=x)]) (abs_nonneg _)

/-- The derivative-free Gaussian tangent estimate at the left edge.
The condition c*a^2 >= 8 permits a slope of (7/4)*c*a, including the
quadratic curvature weight. No Gaussian integral approximation. -/
theorem weighted_tangent (c a x : ℝ) (hc : 0 < c) (ha : 0 < a)
    (hx : a ≤ x) (h8 : 8 ≤ c*a^2) :
    x^2*Real.exp (-c*x^2) ≤
      a^2*Real.exp (-c*a^2)*Real.exp (-(7/4)*c*a*(x-a)) := by
  have hxa : 0 ≤ x-a := sub_nonneg.mpr hx
  have hr : x/a ≤ Real.exp ((x-a)/a) := by
    have he : (x-a)/a+1=x/a := by field_simp [ha.ne']; ring
    rw [← he]
    exact Real.add_one_le_exp _
  have hsq := pow_le_pow_left₀ (div_nonneg (ha.le.trans hx) ha.le) hr 2
  rw [← Real.exp_nat_mul] at hsq
  have hsq' : x^2 ≤ a^2*Real.exp (2*((x-a)/a)) := by
    have h := mul_le_mul_of_nonneg_left hsq (sq_nonneg a)
    have hsqa : a^2*(x/a)^2=x^2 := by field_simp [ha.ne']
    rw [hsqa,show (((2:ℕ):ℝ)*((x-a)/a))=2*((x-a)/a) by norm_num] at h
    exact h
  have harg1 : 2/a ≤ c*a/4 := by
    apply (div_le_iff₀ ha).2
    nlinarith only [h8]
  have harg : 2*((x-a)/a)-c*x^2 ≤ -c*a^2-(7/4)*c*a*(x-a) := by
    have h1 := mul_le_mul_of_nonneg_right harg1 hxa
    have h2 := mul_nonneg hc.le (sq_nonneg (x-a))
    rw [show 2*((x-a)/a)=2/a*(x-a) by ring]
    nlinarith only [h1,h2,ha]
  calc
    _ ≤ (a^2*Real.exp (2*((x-a)/a)))*Real.exp (-c*x^2) :=
      mul_le_mul_of_nonneg_right hsq' (Real.exp_pos _).le
    _ = a^2*Real.exp (2*((x-a)/a)-c*x^2) := by
      rw [show a^2*Real.exp (2*((x-a)/a))*Real.exp (-c*x^2) =
        a^2*(Real.exp (2*((x-a)/a))*Real.exp (-c*x^2)) by ring,
        ← Real.exp_add]
      congr 1
      ring_nf
    _ ≤ a^2*Real.exp (-c*a^2-(7/4)*c*a*(x-a)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (sq_nonneg _)
    _ = _ := by
      rw [show a^2*Real.exp (-c*a^2)*Real.exp (-(7/4)*c*a*(x-a)) =
        a^2*(Real.exp (-c*a^2)*Real.exp (-(7/4)*c*a*(x-a))) by ring,
        ← Real.exp_add]
      congr 1
      ring_nf

lemma integral_shift_exp_le (a b c : ℝ) (_hab : a ≤ b) (hc : 0 < c) :
    (∫ x in a..b, Real.exp (-c*(x-a))) ≤ 1/c := by
  let F : ℝ → ℝ := fun x => -Real.exp (-c*(x-a))/c
  have hd : ∀ x ∈ uIcc a b, HasDerivAt F (Real.exp (-c*(x-a))) x := by
    intro x _
    have h := ((hasDerivAt_id x).sub_const a).const_mul (-c)
    have he := (Real.hasDerivAt_exp (-c*(x-a))).comp x h
    exact (he.neg.div_const c).congr_deriv (by field_simp [hc.ne'])
  have hi : IntervalIntegrable (fun x => Real.exp (-c*(x-a))) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hpos := Real.exp_pos (-c*(b-a))
  dsimp [F]
  simp only [sub_self, mul_zero, Real.exp_zero]
  have hn : 1-Real.exp (-c*(b-a)) ≤ 1 := by linarith only [hpos]
  have hd := div_le_div_of_nonneg_right hn hc.le
  have heq : -Real.exp (-c*(b-a))/c - -1/c = (1-Real.exp (-c*(b-a)))/c := by ring
  rw [heq]
  exact hd

theorem tangent_integral (f : ℝ → ℝ) (hf : Continuous f)
    (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (h8 : 8 ≤ c*a^2)
    (hb : ∀ x ∈ Icc a b, |f x| ≤ Real.exp (-c*x^2)) :
    (∫ x in a..b, kernel f x) ≤ (4/7)*a/c*Real.exp (-c*a^2) := by
  let L := a^2*Real.exp (-c*a^2)
  let t := (7/4)*c*a
  have ht : 0 < t := by dsimp [t]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hcont : Continuous (fun x : ℝ => L*Real.exp (-t*(x-a))) := by fun_prop
  have hI := intervalIntegral.integral_mono_on hab
    ((kernel_continuous f hf).intervalIntegrable (μ:=volume) a b) (hcont.intervalIntegrable (μ:=volume) a b)
    (fun x hx => by
      have h1 := (kernel_le_sq f x).trans
        (mul_le_mul_of_nonneg_left (hb x hx) (sq_nonneg x))
      exact h1.trans (by
        dsimp [L,t]
        simpa only [neg_mul,mul_neg,mul_assoc] using
          weighted_tangent c a x hc ha hx.1 h8))
  rw [intervalIntegral.integral_const_mul] at hI
  have hJ := mul_le_mul_of_nonneg_left (integral_shift_exp_le a b t hab ht) hL
  calc
    _ ≤ L*(1/t) := hI.trans hJ
    _ = _ := by dsimp [L,t]; field_simp [ha.ne',hc.ne']

lemma scale_bound (m U V : ℝ) (hm : 0 ≤ m) (hU : 0 ≤ U)
    (hV : 0 ≤ V) (hVU : V ≤ m*U) :
    scale V ≤ U*(U+1)/2*(m*Real.sqrt m) := by
  have hpos : 0 ≤ (U+1)/2*Real.sqrt m := by positivity
  have hsq : V ≤ ((U+1)/2*Real.sqrt m)^2 := by
    rw [mul_pow, Real.sq_sqrt hm]
    nlinarith only [hVU,mul_nonneg hm (sq_nonneg (U-1))]
  have hsqrt : Real.sqrt V ≤ (U+1)/2*Real.sqrt m := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hpos).mp
    rwa [Real.sq_sqrt hV]
  unfold scale
  calc
    _ ≤ (m*U)*((U+1)/2*Real.sqrt m) :=
      mul_le_mul hVU hsqrt (Real.sqrt_nonneg _) (mul_nonneg hm hU)
    _ = _ := by ring

lemma sqrt_row (m : ℝ) (hm : 2048 ≤ m) :
    Real.sqrt m ≤ 46*(m/2048) := by
  have hm0 : 0 ≤ m := by linarith
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt hm0]
  nlinarith only [mul_nonneg hm0 (show 0 ≤ m-2048 by linarith),hm]

lemma row_ratio_exp (m : ℝ) :
    m/2048 ≤ Real.exp ((m-2048)/2048) := by
  have h := Real.add_one_le_exp ((m-2048)/2048)
  linarith only [h]

lemma sqrt_row_decay (m c : ℝ) (hm : 2048 ≤ m) (hc : 1 ≤ 2048*c) :
    Real.sqrt m*Real.exp (-c*m) ≤ 46*Real.exp (-c*2048) := by
  have hd : 0 ≤ m-2048 := by linarith
  have harg : (m-2048)/2048 ≤ c*(m-2048) := by
    have h := mul_le_mul_of_nonneg_right (show 1/2048 ≤ c by linarith) hd
    linarith only [h]
  have hr := (row_ratio_exp m).trans (Real.exp_le_exp.mpr harg)
  calc
    _ ≤ 46*(m/2048)*Real.exp (-c*m) :=
      mul_le_mul_of_nonneg_right (sqrt_row m hm) (Real.exp_pos _).le
    _ ≤ 46*Real.exp (c*(m-2048))*Real.exp (-c*m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num)) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 1; ring

lemma volume_row_decay (m c : ℝ) (hm : 2048 ≤ m) (hc : 2 ≤ 2048*c) :
    m*Real.sqrt m*Real.exp (-c*m) ≤ 2048*46*Real.exp (-c*2048) := by
  have hm0 : 0 ≤ m := by linarith
  have hs := pow_le_pow_left₀ (show 0 ≤ m/2048 by positivity) (row_ratio_exp m) 2
  rw [← Real.exp_nat_mul] at hs
  have harg : 2*((m-2048)/2048) ≤ c*(m-2048) := by
    have h := mul_le_mul_of_nonneg_right (show 2/2048 ≤ c by linarith)
      (show 0 ≤ m-2048 by linarith)
    linarith only [h]
  have hr : (m/2048)^2 ≤ Real.exp (c*(m-2048)) := by
    exact hs.trans (Real.exp_le_exp.mpr (by simpa using harg))
  calc
    _ ≤ m*(46*(m/2048))*Real.exp (-c*m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_row m hm) hm0) (Real.exp_pos _).le
    _ = 2048*46*(m/2048)^2*Real.exp (-c*m) := by ring
    _ ≤ 2048*46*Real.exp (c*(m-2048))*Real.exp (-c*m) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num)) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 1; ring

def expPolynomial (x : ℝ) : ℝ :=
  ∑ j ∈ range 21, x^j/(Nat.factorial j:ℝ)

lemma expPolynomial_pos (x : ℝ) (hx : 0 ≤ x) : 0 < expPolynomial x := by
  unfold expPolynomial
  have h : (1:ℝ) ≤ ∑ j ∈ range 21, x^j/(Nat.factorial j:ℝ) := by
    have h0 : (0:ℕ) ∈ range 21 := by decide
    have h1 := Finset.single_le_sum (f:=fun j : ℕ => x^j/(Nat.factorial j:ℝ))
      (fun j _ => by positivity) h0
    simpa using h1
  linarith

lemma exp_neg_le_polynomial (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1/expPolynomial x := by
  have h := Real.sum_le_exp_of_nonneg hx 21
  change expPolynomial x ≤ Real.exp x at h
  rw [Real.exp_neg]
  rw [one_div]
  exact inv_anti₀ (expPolynomial_pos x hx) h

/-- Closed cell cost (the constants are outward rational witnesses). -/
def firstCost (U D a : ℝ) : ℝ :=
  U*(U+1)/2*46*(4/7)*a/D/expPolynomial (2048*D*a^2)

theorem normalized_first_slab (f : ℝ → ℝ) (hf : Continuous f)
    (m U V D a : ℝ) (hm : 2048 ≤ m) (hU : 0 ≤ U)
    (hV : 0 ≤ V) (hVU : V ≤ m*U) (hD : 0 < D) (ha : 0 < a)
    (h8 : 8 ≤ 2048*D*a^2)
    (hb : ∀ x ∈ Icc a (2*a), |f x| ≤ Real.exp (-m*D*x^2)) :
    scale V*(∫ x in a..2*a, kernel f x) ≤ firstCost U D a := by
  have hm0 : 0 ≤ m := by linarith
  have hma : 0 < m := by linarith
  have hmd : 0 < m*D := mul_pos hma hD
  have hh8 : 8 ≤ (m*D)*a^2 := by
    nlinarith only [h8,mul_nonneg (show 0 ≤ m-2048 by linarith)
      (mul_nonneg hD.le (sq_nonneg a))]
  have hI := tangent_integral f hf a (2*a) (m*D) ha (by linarith) hmd hh8 (fun x hx => by simpa only [mul_assoc,neg_mul] using hb x hx)
  have hR : 0 ≤ (4/7:ℝ)*a/(m*D)*Real.exp (-(m*D)*a^2) := by positivity
  have hS : 0 ≤ scale V := by unfold scale; positivity
  have hdec := sqrt_row_decay m (D*a^2) hm (by nlinarith only [h8])
  rw [show -(D*a^2)*m = -(m*D)*a^2 by ring,
    show -(D*a^2)*2048 = -(2048*D*a^2) by ring] at hdec
  have hpoly := exp_neg_le_polynomial (2048*D*a^2) (by positivity)
  have hC : 0 ≤ U*(U+1)/2*(4/7)*a/D := by positivity
  calc
    _ ≤ scale V*((4/7)*a/(m*D)*Real.exp (-(m*D)*a^2)) :=
      mul_le_mul_of_nonneg_left hI hS
    _ ≤ (U*(U+1)/2*(m*Real.sqrt m))*((4/7)*a/(m*D)*Real.exp (-(m*D)*a^2)) :=
      mul_le_mul_of_nonneg_right (scale_bound m U V hm0 hU hV hVU) hR
    _ = (U*(U+1)/2*(4/7)*a/D)*(Real.sqrt m*Real.exp (-(m*D)*a^2)) := by
      field_simp [hma.ne',hD.ne']
    _ ≤ (U*(U+1)/2*(4/7)*a/D)*(46*Real.exp (-(2048*D*a^2))) :=
      mul_le_mul_of_nonneg_left hdec hC
    _ ≤ (U*(U+1)/2*(4/7)*a/D)*(46*(1/expPolynomial (2048*D*a^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpoly (by norm_num)) hC
    _ = _ := by unfold firstCost; ring

lemma exp_neg_nat_upper (n : ℕ) :
    Real.exp (-(n:ℝ)) ≤ (3/8:ℝ)^n := by
  rw [show -(n:ℝ)=(n:ℝ)*(-1:ℝ) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le ReferenceVariance.exp_neg_one_upper _

/-- Common volume payment for an entire interval, including all its
sub-slabs. The factor 78 is the safe bound 12*(12+1)/2. -/
theorem normalized_volume (f : ℝ → ℝ) (hf : Continuous f)
    (m V a b c K : ℝ) (hm : 2048 ≤ m) (hV : 0 ≤ V) (hVU : V ≤ 12*m)
    (hab : a ≤ b) (hK : 0 ≤ K) (hc : 2 ≤ 2048*c)
    (hpoint : ∀ x ∈ Icc a b, kernel f x ≤ K*Real.exp (-c*m)) :
    scale V*(∫ x in a..b, kernel f x) ≤
      (b-a)*K*(78*2048*46)*Real.exp (-c*2048) := by
  have hI := intervalIntegral.integral_mono_on hab
    ((kernel_continuous f hf).intervalIntegrable (μ:=volume) a b)
    (intervalIntegrable_const (μ:=volume)) (fun x hx => hpoint x hx)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hI
  have hB : 0 ≤ (b-a)*(K*Real.exp (-c*m)) := by positivity
  have hS : 0 ≤ scale V := by unfold scale; positivity
  have hscale := scale_bound m 12 V (by linarith) (by norm_num) hV
    (by linarith only [hVU])
  have hscale' : scale V ≤ 78*(m*Real.sqrt m) := by norm_num at hscale; exact hscale
  calc
    _ ≤ scale V*((b-a)*(K*Real.exp (-c*m))) :=
      mul_le_mul_of_nonneg_left hI hS
    _ ≤ (78*(m*Real.sqrt m))*((b-a)*(K*Real.exp (-c*m))) :=
      mul_le_mul_of_nonneg_right hscale' hB
    _ = (b-a)*K*78*(m*Real.sqrt m*Real.exp (-c*m)) := by ring
    _ ≤ (b-a)*K*78*(2048*46*Real.exp (-c*2048)) :=
      mul_le_mul_of_nonneg_left (volume_row_decay m c hm hc) (by positivity)
    _ = _ := by ring

end
end Swarm.BBFM7.TangentOuterArc
