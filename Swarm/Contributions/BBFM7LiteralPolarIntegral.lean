import Swarm.Contributions.BBFM7LiteralPolarTail

/-! Signed integration from the literal polar comparison to the original
coefficient inequality. Every integral error is evaluated by a closed
Gaussian moment or a proved cutoff bound. In contrast to an assumed
low-arc margin, the hypotheses are the pointwise literal comparison
and the scalar budgets that the separate directed cell checker computes. -/

open Polynomial MeasureTheory Set
open scoped Interval
namespace Swarm.BBFM7.LiteralPolarIntegral

open LiteralRootArc LiteralPolarTail OuterFourierDamping
open BBFM7GaussianCutoffTail
open SourcePathKernel.JointFourier
open SourcePathKernel.JointFourier.CenteredBits

noncomputable section

def closedTail (d s : ℝ) : ℝ :=
  Real.exp (-d*s^2)*(s/(2*d)+1/(4*d^2*s))

def closedEven (d : ℝ) : ℕ → ℝ
  | 0 => Real.sqrt (Real.pi/d)/2
  | n+1 => ((2*(n:ℝ)+1)/(2*d))*closedEven d n

theorem closedEven_eq (d : ℝ) (hd : 0 < d) (n : ℕ) :
    tailMoment d 0 (2*n) = closedEven d n := by
  induction n with
  | zero =>
    simpa only [Nat.mul_zero,tailMoment,integrand,closedEven] using
      (gauss_moment_0 (d := d))
  | succ n ih =>
    have h := gauss_moment_step hd (2*n)
    change tailMoment d 0 (2*n+2) =
      (((2*n:ℕ)+1:ℝ)/(2*d))*tailMoment d 0 (2*n) at h
    rw [show 2*(n+1)=2*n+2 by omega,h,ih,closedEven]
    push_cast
    ring

theorem closedTail_sound (d s : ℝ) (hd : 0 < d) (hs : 0 < s) :
    tailMoment d s 2 ≤ closedTail d s :=
  tail_two_bound d s hd hs

private lemma moment_cont (d : ℝ) (n : ℕ) : Continuous (integrand d n) := by
  unfold integrand
  fun_prop

private lemma finite_le_whole (d s : ℝ) (hd : 0 < d) (hs : 0 ≤ s)
    (n : ℕ) (he : Even n) : finiteMoment d 0 s n ≤ tailMoment d 0 n := by
  unfold finiteMoment tailMoment
  rw [intervalIntegral.integral_of_le hs]
  apply setIntegral_mono_set (gauss_moment_integrable hd n)
  · apply ae_of_all
    intro x
    change 0 ≤ x^n * Real.exp (-d*x^2)
    obtain ⟨k,hk⟩ := he
    rw [hk,pow_add]
    exact mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  · exact Filter.Eventually.of_forall (fun x hx => hx.1)

private lemma whole_split (d s : ℝ) (hd : 0 < d) (hs : 0 ≤ s) (n : ℕ) :
    finiteMoment d 0 s n+tailMoment d s n=tailMoment d 0 n := by
  unfold finiteMoment tailMoment
  rw [intervalIntegral.integral_of_le hs]
  have hdis : Disjoint (Ioc (0:ℝ) s) (Ioi s) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy
  have hun : Ioc (0:ℝ) s ∪ Ioi s = Ioi 0 := by
    ext x
    constructor
    · intro hx
      rcases hx with hx | hx
      · exact hx.1
      · exact lt_of_le_of_lt hs hx
    · intro hx
      by_cases h : x ≤ s
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr (lt_of_not_ge h)
  have hI : IntegrableOn (integrand d n) (Ioi 0) volume :=
    gauss_moment_integrable hd n
  have hI1 := hI.mono_set (fun x hx => hx.1 : Ioc (0:ℝ) s ⊆ Ioi 0)
  have hI2 := hI.mono_set (Ioi_subset_Ioi hs)
  rw [← setIntegral_union hdis measurableSet_Ioi hI1 hI2,hun]

private lemma tail_antitone (d s t : ℝ) (hd : 0 < d) (hs : 0 ≤ s)
    (hst : s ≤ t) : tailMoment d t 2 ≤ tailMoment d s 2 := by
  unfold tailMoment integrand
  exact setIntegral_mono_set
    ((gauss_moment_integrable hd 2).mono_set (Ioi_subset_Ioi hs))
    (ae_of_all _ (fun _ => by positivity))
    (Filter.Eventually.of_forall (fun _ hx => lt_of_le_of_lt hst hx))

private lemma main_ge : (5/4:ℝ) ≤ tailMoment (1/2) 0 2 := by
  have h : tailMoment (1/2) 0 2=closedEven (1/2) 1 :=
    closedEven_eq (1/2) (by norm_num) 1
  rw [h,closedEven,closedEven]
  norm_num
  have hp : 0 ≤ Real.pi/(1/2:ℝ) := by positivity
  have hs := Real.sq_sqrt hp
  have hn := Real.sqrt_nonneg (Real.pi/(1/2:ℝ))
  have hb : (5/2:ℝ) ≤ Real.sqrt (Real.pi/(1/2:ℝ)) := by
    by_contra! hlt
    have hmul := mul_lt_mul_of_pos_left hlt
      (show 0 < (5/2:ℝ)+Real.sqrt (Real.pi/(1/2:ℝ)) by linarith only [hn])
    nlinarith only [hmul,hs,Real.pi_gt_d2]
  have heq : Real.sqrt (Real.pi / (1 / 2 : ℝ)) = Real.sqrt Real.pi * Real.sqrt 2 := by
    rw [div_div_eq_mul_div, div_one, Real.sqrt_mul Real.pi_pos.le]
  linarith only [hb, heq]

def lowLower (V q c2 c4 c6 d s : ℝ) : ℝ :=
  Real.exp (-s^2/2)*(1-s^2/(12*V)-q*s^4) -
    Real.exp (-d*s^2)*(c2*s^2+c4*s^4+c6*s^6)

def lowComparison (q c2 c4 c6 d s : ℝ) : ℝ :=
  Real.exp (-s^2/2-q*s^4) -
    Real.exp (-d*s^2)*(c2*s^2+c4*s^4+c6*s^6)

private lemma low_pointwise (V q c2 c4 c6 d theta P : ℝ)
    (hV : 0 < V) (hq : 0 ≤ q) (hc2 : 0 ≤ c2) (hc4 : 0 ≤ c4) (hc6 : 0 ≤ c6)
    (hP : lowComparison q c2 c4 c6 d (Real.sqrt V*theta) ≤ P) :
    theta^2*lowLower V q c2 c4 c6 d (Real.sqrt V*theta) ≤
      2*(1-Real.cos theta)*P := by
  let s := Real.sqrt V*theta
  let W := 2*(1-Real.cos theta)
  let E := Real.exp (-s^2/2)
  let F := Real.exp (-d*s^2)*(c2*s^2+c4*s^4+c6*s^6)
  have hW0 : 0 ≤ W := by dsimp [W]; linarith only [Real.cos_le_one theta]
  have hWup : W ≤ theta^2 := by
    dsimp [W]
    linarith only [Real.one_sub_sq_div_two_le_cos (x := theta)]
  have hWlo : theta^2-theta^4/12 ≤ W := by
    dsimp [W]
    have h := RetainedFourier.cos_fourth_upper theta
    linarith only [h]
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hsq : s^2=V*theta^2 := by dsimp [s]; rw [mul_pow,Real.sq_sqrt hV.le]
  have href : E*(1-q*s^4) ≤ Real.exp (-s^2/2-q*s^4) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-q*s^4))
      (Real.exp_pos (-s^2/2)).le
    dsimp [E]
    rw [← Real.exp_add] at h
    rw [show -s^2/2+(-q*s^4) = -s^2/2-q*s^4 by ring,
      show -q*s^4+1=1-q*s^4 by ring] at h
    exact h
  have hWq := mul_le_mul_of_nonneg_right hWup
    (mul_nonneg hq (show 0 ≤ s^4 by positivity))
  have hpoly : theta^2-theta^4/12-q*s^4*theta^2 ≤ W*(1-q*s^4) := by
    nlinarith only [hWlo,hWq]
  have hr : E*(theta^2-theta^4/12-q*s^4*theta^2) ≤
      W*Real.exp (-s^2/2-q*s^4) := by
    calc
      _ ≤ E*(W*(1-q*s^4)) := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = W*(E*(1-q*s^4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left href hW0
  have herr := mul_le_mul_of_nonneg_right hWup hF
  change Real.exp (-s^2/2-q*s^4)-F ≤ P at hP
  have hp := mul_le_mul_of_nonneg_left hP hW0
  have hid : theta^2*lowLower V q c2 c4 c6 d s =
      E*(theta^2-theta^4/12-q*s^4*theta^2)-theta^2*F := by
    unfold lowLower
    rw [hsq]
    have h : V*theta^2/(12*V)=theta^2/12 := by field_simp [hV.ne']
    rw [h]
    dsimp [E,F]
    rw [hsq]
    ring
  change theta^2*lowLower V q c2 c4 c6 d s ≤ W*P
  rw [hid]
  linarith only [hr,herr,hp]

def lowBudget (V q c2 c4 c6 d s0 : ℝ) : ℝ :=
  5/4-closedTail (1/2) s0-
    (1/(12*V))*closedEven (1/2) 2-q*closedEven (1/2) 3-
    c2*closedEven d 2-c4*closedEven d 3-c6*closedEven d 4

private lemma low_normalized_integral (V q c2 c4 c6 d s s0 : ℝ)
    (hV : 0 < V) (hq : 0 ≤ q) (hc2 : 0 ≤ c2) (hc4 : 0 ≤ c4) (hc6 : 0 ≤ c6)
    (hd : 0 < d) (hs0 : 0 < s0) (hs : s0 ≤ s) :
    lowBudget V q c2 c4 c6 d s0 ≤ ∫ x in (0:ℝ)..s,
      x^2*lowLower V q c2 c4 c6 d x := by
  let e := 1/(12*V)
  have hs' : 0 ≤ s := hs0.le.trans hs
  have hmain := whole_split (1/2) s (by norm_num) hs' 2
  have htail := (tail_antitone (1/2) s0 s (by norm_num) hs0.le hs).trans
    (closedTail_sound (1/2) s0 (by norm_num) hs0)
  have hmain' : (5/4:ℝ)-closedTail (1/2) s0 ≤ finiteMoment (1/2) 0 s 2 := by
    linarith only [hmain,htail,main_ge]
  have h4 := finite_le_whole (1/2) s (by norm_num) hs' 4 (by decide)
  have h6 := finite_le_whole (1/2) s (by norm_num) hs' 6 (by decide)
  have hd4 := finite_le_whole d s hd hs' 4 (by decide)
  have hd6 := finite_le_whole d s hd hs' 6 (by decide)
  have hd8 := finite_le_whole d s hd hs' 8 (by decide)
  have h4' := mul_le_mul_of_nonneg_left h4 (show 0 ≤ e by positivity)
  have h6' := mul_le_mul_of_nonneg_left h6 hq
  have hd4' := mul_le_mul_of_nonneg_left hd4 hc2
  have hd6' := mul_le_mul_of_nonneg_left hd6 hc4
  have hd8' := mul_le_mul_of_nonneg_left hd8 hc6
  have hsplit :
      (∫ x in (0:ℝ)..s,x^2*lowLower V q c2 c4 c6 d x) =
        finiteMoment (1/2) 0 s 2-e*finiteMoment (1/2) 0 s 4-
        q*finiteMoment (1/2) 0 s 6-c2*finiteMoment d 0 s 4-
        c4*finiteMoment d 0 s 6-c6*finiteMoment d 0 s 8 := by
    have heq :
        (∫ x in (0:ℝ)..s,x^2*lowLower V q c2 c4 c6 d x) =
        ∫ x in (0:ℝ)..s,
          integrand (1/2) 2 x-e*integrand (1/2) 4 x-
          q*integrand (1/2) 6 x-c2*integrand d 4 x-
          c4*integrand d 6 x-c6*integrand d 8 x := by
      apply intervalIntegral.integral_congr
      intro x _
      unfold lowLower integrand
      dsimp [e]
      rw [show -(1/2:ℝ)*x^2= -x^2/2 by ring]
      ring
    rw [heq]
    unfold finiteMoment
    have hint (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume 0 s :=
      hf.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hint _ (by unfold integrand; fun_prop))
          (hint _ (by unfold integrand; fun_prop)),
        intervalIntegral.integral_sub (hint _ (by unfold integrand; fun_prop))
          (hint _ (by unfold integrand; fun_prop)),
        intervalIntegral.integral_sub (hint _ (by unfold integrand; fun_prop))
          (hint _ (by unfold integrand; fun_prop)),
        intervalIntegral.integral_sub (hint _ (by unfold integrand; fun_prop))
          (hint _ (by unfold integrand; fun_prop)),
        intervalIntegral.integral_sub (hint _ (by unfold integrand; fun_prop))
          (hint _ (by unfold integrand; fun_prop))]
    simp only [intervalIntegral.integral_const_mul]
  rw [hsplit]
  unfold lowBudget
  have hce4 : tailMoment (1/2) 0 4=closedEven (1/2) 2 :=
    closedEven_eq _ (by norm_num) 2
  have hce6 : tailMoment (1/2) 0 6=closedEven (1/2) 3 :=
    closedEven_eq _ (by norm_num) 3
  have hde4 : tailMoment d 0 4=closedEven d 2 := closedEven_eq d hd 2
  have hde6 : tailMoment d 0 6=closedEven d 3 := closedEven_eq d hd 3
  have hde8 : tailMoment d 0 8=closedEven d 4 := closedEven_eq d hd 4
  rw [hce4] at h4'
  rw [hce6] at h6'
  rw [hde4] at hd4'
  rw [hde6] at hd6'
  rw [hde8] at hd8'
  dsimp [e] at h4' ⊢
  linarith only [hmain',h4',h6',hd4',hd6',hd8']

/-- Direct signed low-arc integration. No low-arc integral hypothesis.
Only the actual pointwise comparison needs to be provided by the
source moment and angular transport. -/
theorem low_arc_payment (m k : ℕ) (z V q c2 c4 c6 d s0 : ℝ)
    (hV : 0 < V) (hq : 0 ≤ q) (hc2 : 0 ≤ c2) (hc4 : 0 ≤ c4) (hc6 : 0 ≤ c6)
    (hd : 0 < d) (hs0 : 0 < s0) (hs0a : s0 ≤ Real.sqrt V/4)
    (hphase : ∀ theta ∈ Icc (0:ℝ) (1/4),
      lowComparison q c2 c4 c6 d (Real.sqrt V*theta) ≤
        ExactFourier.phase (numB (2*m)) z k theta) :
    lowBudget V q c2 c4 c6 d s0 ≤
      V*Real.sqrt V*(∫ theta in (0:ℝ)..(1/4),
        2*(1-Real.cos theta)*ExactFourier.phase (numB (2*m)) z k theta) := by
  let f : ℝ → ℝ := lowLower V q c2 c4 c6 d
  let a : ℝ := 1/4
  have hf : Continuous f := by
    change Continuous (fun x : ℝ => lowLower V q c2 c4 c6 d x)
    unfold lowLower
    fun_prop
  have hcurve : Continuous (fun theta : ℝ =>
      2*(1-Real.cos theta)*ExactFourier.phase (numB (2*m)) z k theta) :=
    (continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul
      (ExactFourier.phase_continuous (numB (2*m)) z k)
  have hleft : Continuous (fun theta : ℝ => theta^2*f (Real.sqrt V*theta)) := by
    fun_prop
  have hlow : (∫ theta in (0:ℝ)..a, theta^2*f (Real.sqrt V*theta)) ≤
      ∫ theta in (0:ℝ)..a,
        2*(1-Real.cos theta)*ExactFourier.phase (numB (2*m)) z k theta :=
    intervalIntegral.integral_mono_on
    (show 0 ≤ a by norm_num [a])
    (hleft.intervalIntegrable _ _)
    (hcurve.intervalIntegrable _ _)
    (fun theta ht => low_pointwise V q c2 c4 c6 d theta _ hV hq hc2 hc4 hc6
      (hphase theta ht))
  have hn := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ V*Real.sqrt V)
  rw [scale_quad V 0 a hV f,mul_zero] at hn
  exact (low_normalized_integral V q c2 c4 c6 d (Real.sqrt V*a) s0
    hV hq hc2 hc4 hc6 hd hs0 (by dsimp [a]; linarith only [hs0a])).trans hn

/-- Analytic terminal transport for the large-tilt cells. The scalar
guard contains no Fourier integral, and the low comparison is pointwise
on the literal numerator, not an independently specified law. -/
theorem source_lc_of_polar_scalar (m k : ℕ) (z V q c2 c4 c6 d dh s0 : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1/3) (hN : 49 ≤ (m:ℝ)*z) (hk : 1 ≤ k)
    (hV : 0 < V) (hVu : V ≤ 5*((m:ℝ)*z))
    (hq : 0 ≤ q) (hc2 : 0 ≤ c2) (hc4 : 0 ≤ c4) (hc6 : 0 ≤ c6)
    (hd : 0 < d) (hdh : 0 < dh) (hs0 : 0 < s0) (hs0a : s0 ≤ Real.sqrt V/4)
    (hdec : dh*V ≤ (9/10)*((m:ℝ)*unitVar z-1))
    (hphase : ∀ theta ∈ Icc (0:ℝ) (1/4),
      lowComparison q c2 c4 c6 d (Real.sqrt V*theta) ≤
        ExactFourier.phase (numB (2*m)) z k theta)
    (hscalar : closedTail dh s0+1/50000 ≤ lowBudget V q c2 c4 c6 d s0) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) ≤
      (numB (2*m)).coeff k^2 := by
  have hlow := low_arc_payment m k z V q c2 c4 c6 d s0
    hV hq hc2 hc4 hc6 hd hs0 hs0a hphase
  have hout := outside_arc_payment m k z V dh s0 hz hz1 hN
    hV hVu hdh hs0 hs0a hdec
  have htail := closedTail_sound dh s0 hdh hs0
  let f : ℝ → ℝ := fun theta =>
    2*(1-Real.cos theta)*ExactFourier.phase (numB (2*m)) z k theta
  have hf : Continuous f := (continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul
    (ExactFourier.phase_continuous (numB (2*m)) z k)
  have hpt (theta : ℝ) (_ht : theta ∈ Icc (1/4:ℝ) Real.pi) :
      -absCurve m k z theta ≤ f theta := by
    dsimp [f,absCurve]
    have h := mul_le_mul_of_nonneg_left (neg_abs_le (ExactFourier.phase (numB (2*m)) z k theta))
      (show 0 ≤ 2*(1-Real.cos theta) by linarith only [Real.cos_le_one theta])
    linarith only [h]
  have hi : (∫ theta in (1/4:ℝ)..Real.pi, -absCurve m k z theta) ≤
      ∫ theta in (1/4:ℝ)..Real.pi, f theta :=
    intervalIntegral.integral_mono_on
    (show (1/4:ℝ) ≤ Real.pi by linarith only [Real.pi_gt_three])
    ((absCurve_continuous m k z).neg.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_neg] at hi
  have hi' := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ V*Real.sqrt V)
  have htotal : 0 ≤ V*Real.sqrt V*(∫ theta in (0:ℝ)..Real.pi, f theta) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (1/4)) (hf.intervalIntegrable (1/4) Real.pi),mul_add]
    dsimp [f] at *
    linarith only [hlow,hout,htail,hscalar,hi']
  have hpos : 0 < V*Real.sqrt V := by positivity
  have hI := nonneg_of_mul_nonneg_right htotal hpos
  have hdpth : m < 2^(Nat.log 2 m+1) := Nat.lt_pow_succ_log_self (by norm_num) m
  apply source_lc_of_joint_integral (Nat.log 2 m+1) m hdpth z hz k hk
  simp_rw [jointPhase_eq _ m hdpth z hz.le]
  exact hI

end
end Swarm.BBFM7.LiteralPolarIntegral

#print axioms Swarm.BBFM7.LiteralPolarIntegral.closedEven_eq
#print axioms Swarm.BBFM7.LiteralPolarIntegral.low_arc_payment
#print axioms Swarm.BBFM7.LiteralPolarIntegral.source_lc_of_polar_scalar
