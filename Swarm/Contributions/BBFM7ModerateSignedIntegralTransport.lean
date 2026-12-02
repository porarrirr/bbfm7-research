import Swarm.Contributions.BBFM7ModerateDirectedGaussian

/-! Sign-safe low-arc integration using the Gaussian payments of the
moderate ledger. The phase itself is not assumed nonnegative. -/
open MeasureTheory Set Filter
open scoped Interval
namespace Swarm.BBFM7.ModerateSignedIntegralTransport
open ModerateDirectedGaussian
noncomputable section

def g (d : ℝ) (n : ℕ) (s : ℝ) : ℝ := s^n*Real.exp (-d*s^2)
def I (d : ℝ) (n : ℕ) : ℝ := ∫ s in Ioi (0:ℝ), g d n s

lemma g_cont (d : ℝ) (n : ℕ) : Continuous (g d n) := by
  unfold g
  fun_prop

lemma g_integrable (d : ℝ) (n : ℕ) (hd : 0 < d) : Integrable (g d n) := by
  unfold g
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq hd (s := (n:ℝ))
      (by linarith only [Nat.cast_nonneg (α := ℝ) n])

lemma finite_moment_le (d b : ℝ) (n : ℕ) (hd : 0 < d) (hb : 0 ≤ b) :
    (∫ s in (0:ℝ)..b, g d n s) ≤ I d n := by
  have hi := g_integrable d n hd
  have hl := intervalIntegral_tendsto_integral_Ioi (0:ℝ) hi.integrableOn
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  unfold I
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop b] with B hB
  apply intervalIntegral.integral_mono_interval le_rfl hb hB
  · change ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) B), 0 ≤ g d n s
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ (fun s hs => mul_nonneg (pow_nonneg hs.1.le _) (Real.exp_pos _).le)
  · exact (g_cont d n).intervalIntegrable _ _

lemma main_moment_lower (b : ℝ) (hb : 0 < b) :
    I (1/2) 2 - Real.exp (-b^2/2)*(b+1/b) ≤
      ∫ s in (0:ℝ)..b, g (1/2) 2 s := by
  have hi := g_integrable (1/2) 2 (by norm_num)
  have hl := intervalIntegral_tendsto_integral_Ioi (0:ℝ) hi.integrableOn
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have h : I (1/2) 2 ≤ (∫ s in (0:ℝ)..b, g (1/2) 2 s)+
      Real.exp (-b^2/2)*(b+1/b) := by
    unfold I
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop b] with B hB
    have ht := gaussian_slab_mills (1/2) b B (by norm_num) hb hB
    have ht' : (∫ s in b..B, g (1/2) 2 s) ≤ Real.exp (-b^2/2)*(b+1/b) := by
      convert ht using 1
      · apply intervalIntegral.integral_congr
        intro s _
        unfold g
        ring_nf
      · ring_nf
    have hleft : IntervalIntegrable (g (1/2) 2) volume 0 b :=
      (g_cont (1/2) 2).intervalIntegrable _ _
    have hright : IntervalIntegrable (g (1/2) 2) volume b B :=
      (g_cont (1/2) 2).intervalIntegrable _ _
    have he := intervalIntegral.integral_add_adjacent_intervals hleft hright
    change (∫ s in (0:ℝ)..B, g (1/2) 2 s) ≤ _
    rw [← he]
    exact add_le_add (le_refl _) ht'
  linarith only [h]

lemma weight_bounds (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ 2*(1-Real.cos t) ∧
    2*(1-Real.cos t) ≤ t^2 ∧
    t^2-t^4/12 ≤ 2*(1-Real.cos t) := by
  refine ⟨by linarith only [Real.cos_le_one t], ?_, ?_⟩
  · linarith only [Real.one_sub_sq_div_two_le_cos (x := t)]
  · have hs := Real.sin_ge_sub_cube (x := t/2) (by linarith)
    have ht2 : t^2 ≤ 1 := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht1),ht1]
    have hp : 0 ≤ t/2-(t/2)^3/6 := by
      nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht2),ht]
    have hsq := (sq_le_sq₀ hp (hp.trans hs)).2 hs
    have hc : Real.cos t = 1-2*Real.sin (t/2)^2 := by
      rw [← Real.cos_two_mul_eq_one_sub]
      congr 1
      ring
    nlinarith only [hc,hsq,sq_nonneg (t^3)]

def W (V s : ℝ) : ℝ := V*2*(1-Real.cos (s/Real.sqrt V))

lemma normalized_weight (V s : ℝ) (hV : 0 < V)
    (hs : 0 ≤ s) (hs1 : s ≤ Real.sqrt V) :
    0 ≤ W V s ∧ W V s ≤ s^2 ∧ s^2-s^4/(12*V) ≤ W V s := by
  let t := s/Real.sqrt V
  have hr : 0 < Real.sqrt V := Real.sqrt_pos.2 hV
  have ht : 0 ≤ t := div_nonneg hs hr.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hr).2 (by simpa using hs1)
  have h := weight_bounds t ht ht1
  have h2 : V*t^2=s^2 := by
    dsimp [t]
    rw [div_pow,Real.sq_sqrt hV.le]
    field_simp
  have hroot4 : (Real.sqrt V)^4=V^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hV.le]
  have h4 : V*(t^4/12)=s^4/(12*V) := by
    dsimp [t]
    rw [div_pow,hroot4]
    field_simp
  have hw : W V s = V*(2*(1-Real.cos t)) := by unfold W t; ring
  rw [hw]
  refine ⟨mul_nonneg hV.le h.1, ?_, ?_⟩
  · rw [← h2]
    exact mul_le_mul_of_nonneg_left h.2.1 hV.le
  · have hh := mul_le_mul_of_nonneg_left h.2.2 hV.le
    rw [mul_sub,h2,h4] at hh
    exact hh

/-- Separate the reference and the nonnegative losses before using
upper and lower bounds on the curvature weight. -/
theorem signed_pointwise (V d C Q a p j s phase : ℝ)
    (hV : 0 < V) (hs : 0 ≤ s) (hs1 : s ≤ Real.sqrt V)
    (hC : 0 ≤ C) (hQ : 0 ≤ Q) (ha : 0 ≤ a) (hp : 0 ≤ p) (hj : 0 ≤ j)
    (hphase : Real.exp (-(1/2)*s^2)*(1-(C*s^2+Q*s^4))-
      Real.exp (-d*s^2)*(a*s^2+p*s^4+j*s^6) ≤ phase) :
    g (1/2) 2 s-(C+1/(12*V))*g (1/2) 4 s-Q*g (1/2) 6 s-
      a*g d 4 s-p*g d 6 s-j*g d 8 s ≤ W V s*phase := by
  have hw := normalized_weight V s hV hs hs1
  let G := Real.exp (-(1/2:ℝ)*s^2)
  let H := Real.exp (-d*s^2)
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have hH : 0 ≤ H := (Real.exp_pos _).le
  have hL : 0 ≤ C*s^2+Q*s^4 := by positivity
  have hP : 0 ≤ a*s^2+p*s^4+j*s^6 := by positivity
  have hph := mul_le_mul_of_nonneg_left hphase hw.1
  change W V s*(G*(1-(C*s^2+Q*s^4))-H*(a*s^2+p*s^4+j*s^6)) ≤ _ at hph
  have hmain := mul_le_mul_of_nonneg_right hw.2.2 hG
  have href := mul_le_mul_of_nonneg_right hw.2.1 (mul_nonneg hG hL)
  have herr := mul_le_mul_of_nonneg_right hw.2.1 (mul_nonneg hH hP)
  change s^2*G-(C+1/(12*V))*(s^4*G)-Q*(s^6*G)-
    a*(s^4*H)-p*(s^6*H)-j*(s^8*H) ≤ _
  have he : (s^4/(12*V))*G=(1/(12*V))*(s^4*G) := by ring
  rw [sub_mul,he] at hmain
  nlinarith only [hph,hmain,href,herr]

theorem signed_low_arc (V d C Q a p j b : ℝ) (phase : ℝ → ℝ)
    (hV : 0 < V) (hd : 0 < d) (hb : 0 < b) (hb1 : b ≤ Real.sqrt V)
    (hC : 0 ≤ C) (hQ : 0 ≤ Q) (ha : 0 ≤ a) (hp : 0 ≤ p) (hj : 0 ≤ j)
    (hcont : Continuous phase)
    (hphase : ∀ s ∈ Icc (0:ℝ) b,
      Real.exp (-(1/2)*s^2)*(1-(C*s^2+Q*s^4))-
        Real.exp (-d*s^2)*(a*s^2+p*s^4+j*s^6) ≤ phase s) :
    I (1/2) 2-(C+1/(12*V))*I (1/2) 4-Q*I (1/2) 6-
      a*I d 4-p*I d 6-j*I d 8-Real.exp (-b^2/2)*(b+1/b) ≤
        ∫ s in (0:ℝ)..b, W V s*phase s := by
  let f0 := g (1/2) 2
  let f1 := fun s => (C+1/(12*V))*g (1/2) 4 s
  let f2 := fun s => Q*g (1/2) 6 s
  let f3 := fun s => a*g d 4 s
  let f4 := fun s => p*g d 6 s
  let f5 := fun s => j*g d 8 s
  have h0 : IntervalIntegrable f0 volume 0 b := (g_cont _ _).intervalIntegrable _ _
  have h1 : IntervalIntegrable f1 volume 0 b :=
    (continuous_const.mul (g_cont _ _)).intervalIntegrable _ _
  have h2 : IntervalIntegrable f2 volume 0 b :=
    (continuous_const.mul (g_cont _ _)).intervalIntegrable _ _
  have h3 : IntervalIntegrable f3 volume 0 b :=
    (continuous_const.mul (g_cont _ _)).intervalIntegrable _ _
  have h4 : IntervalIntegrable f4 volume 0 b :=
    (continuous_const.mul (g_cont _ _)).intervalIntegrable _ _
  have h5 : IntervalIntegrable f5 volume 0 b :=
    (continuous_const.mul (g_cont _ _)).intervalIntegrable _ _
  have hh : IntervalIntegrable (fun s => W V s*phase s) volume 0 b := by
    have hw : Continuous (W V) := by unfold W; fun_prop
    exact (hw.mul hcont).intervalIntegrable _ _
  have h01 := h0.sub h1
  have h012 := h01.sub h2
  have h0123 := h012.sub h3
  have h01234 := h0123.sub h4
  have hmono := intervalIntegral.integral_mono_on hb.le (h01234.sub h5) hh
    (fun s hs => signed_pointwise V d C Q a p j s (phase s)
      hV hs.1 (hs.2.trans hb1) hC hQ ha hp hj (hphase s hs))
  rw [intervalIntegral.integral_sub h01234 h5,intervalIntegral.integral_sub h0123 h4,
    intervalIntegral.integral_sub h012 h3,intervalIntegral.integral_sub h01 h2,
    intervalIntegral.integral_sub h0 h1] at hmono
  dsimp only [f0,f1,f2,f3,f4,f5] at hmono
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  have hmain := main_moment_lower b hb
  have hA := mul_le_mul_of_nonneg_left (finite_moment_le (1/2) b 4 (by norm_num) hb.le)
    (show 0 ≤ C+1/(12*V) by positivity)
  have hB := mul_le_mul_of_nonneg_left (finite_moment_le (1/2) b 6 (by norm_num) hb.le) hQ
  have hE := mul_le_mul_of_nonneg_left (finite_moment_le d b 4 hd hb.le) ha
  have hF := mul_le_mul_of_nonneg_left (finite_moment_le d b 6 hd hb.le) hp
  have hJ := mul_le_mul_of_nonneg_left (finite_moment_le d b 8 hd hb.le) hj
  linarith only [hmono,hmain,hA,hB,hE,hF,hJ]

end
#print axioms signed_pointwise
#print axioms signed_low_arc
end Swarm.BBFM7.ModerateSignedIntegralTransport