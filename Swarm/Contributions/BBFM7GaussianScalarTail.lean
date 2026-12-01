import Swarm.Contributions.BBFM7ActualGaussianLowArc

/-! Closed positive scalar Gaussian tail payment. Integrating the
Gaussian derivative first gives a sharper bound than the tangent
exponential with a quadratic multiplier used in the cell notes. -/
open MeasureTheory Set Filter
open scoped Interval

namespace Swarm.BBFM7.ActualRescaledGaussian
open OuterFourierDamping
noncomputable section

lemma gauss_linear_tendsto_zero (d : ℝ) (hd : 0 < d) :
    Tendsto (fun s : ℝ => s*Real.exp (-d*s^2)) atTop (nhds 0) := by
  have hlim : Tendsto (fun s : ℝ => (1/d)*s⁻¹) atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (1/d)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  have hs0 : 0 < s := by linarith
  have hds : 0 < d*s^2 := by positivity
  have he : d*s^2 ≤ Real.exp (d*s^2) := by
    linarith only [Real.add_one_le_exp (d*s^2)]
  have hrec : Real.exp (-d*s^2)≤1/(d*s^2) := by
    rw [show -d*s^2=-(d*s^2) by ring,Real.exp_neg,one_div]
    exact inv_anti₀ hds he
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ s*(1/(d*s^2)) := mul_le_mul_of_nonneg_left hrec hs0.le
    _ = _ := by field_simp [hd.ne',hs0.ne']

lemma gauss_zero_tendsto_zero (d : ℝ) (hd : 0 < d) :
    Tendsto (fun s : ℝ => Real.exp (-d*s^2)) atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (gauss_linear_tendsto_zero d hd)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hs (Real.exp_pos (-d*s^2)).le

lemma tail_first (d b : ℝ) (hd : 0 < d) (hb : 0 ≤ b) :
    (∫ s in Ioi b, s*Real.exp (-d*s^2))=Real.exp (-d*b^2)/(2*d) := by
  let F := fun s : ℝ => -Real.exp (-d*s^2)/(2*d)
  have hderiv : ∀ s : ℝ, HasDerivAt F (s*Real.exp (-d*s^2)) s := by
    intro s
    have h1 := ((hasDerivAt_pow 2 s).const_mul (-d)).exp
    have h2 := h1.neg.div_const (2*d)
    exact h2.congr_deriv (by field_simp [hd.ne']; ring)
  have hlim : Tendsto F atTop (nhds 0) := by
    have he : F=fun s => (-1/(2*d))*Real.exp (-d*s^2) := by
      funext s; dsimp [F]; ring
    rw [he]
    simpa using (gauss_zero_tendsto_zero d hd).const_mul (-1/(2*d))
  have hint : IntegrableOn (fun s : ℝ => s*Real.exp (-d*s^2)) (Ioi b) := by
    simpa only [pow_one] using (gauss_moment_integrable hd 1).mono_set (Ioi_subset_Ioi hb)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s _ => hderiv s) hint hlim
  dsimp [F] at h
  linarith only [h]

lemma tail_second_identity (d b : ℝ) (hd : 0 < d) (hb : 0 ≤ b) :
    (∫ s in Ioi b,s^2*Real.exp (-d*s^2))=
      b*Real.exp (-d*b^2)/(2*d)+
        (1/(2*d))*(∫ s in Ioi b,Real.exp (-d*s^2)) := by
  let F := fun s : ℝ => -s*Real.exp (-d*s^2)/(2*d)
  let f := fun s : ℝ => s^2*Real.exp (-d*s^2)-(1/(2*d))*Real.exp (-d*s^2)
  have hderiv : ∀ s : ℝ, HasDerivAt F (f s) s := by
    intro s
    have h1 := (hasDerivAt_id s).neg
    have h2 := ((hasDerivAt_pow 2 s).const_mul (-d)).exp
    have h3 := (h1.mul h2).div_const (2*d)
    exact h3.congr_deriv (by dsimp [f]; field_simp [hd.ne']; ring)
  have hlim : Tendsto F atTop (nhds 0) := by
    have he : F=fun s => (-1/(2*d))*(s*Real.exp (-d*s^2)) := by
      funext s; dsimp [F]; ring
    rw [he]
    simpa using (gauss_linear_tendsto_zero d hd).const_mul (-1/(2*d))
  have h2 := (gauss_moment_integrable hd 2).mono_set (Ioi_subset_Ioi hb)
  have h0 : IntegrableOn (fun s : ℝ => Real.exp (-d*s^2)) (Ioi b) := by
    simpa only [pow_zero,one_mul] using
      (gauss_moment_integrable hd 0).mono_set (Ioi_subset_Ioi hb)
  have hf : IntegrableOn f (Ioi b) := h2.sub (h0.const_mul _)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s _ => hderiv s) hf hlim
  change (∫ s in Ioi b,s^2*Real.exp (-d*s^2)-
      (1/(2*d))*Real.exp (-d*s^2))=0-F b at h
  rw [integral_sub h2 (h0.const_mul _),integral_const_mul] at h
  dsimp [F] at h
  linarith only [h]

/-- Uniform, sharper tail formula at arbitrary positive cutoff.
No numerical certificate or unbounded integration remains here. -/
theorem gaussian_tail_closed (d b : ℝ) (hd : 0 < d) (hb : 0 < b) :
    (∫ s in Ioi b,s^2*Real.exp (-d*s^2))≤
      Real.exp (-d*b^2)*(b/(2*d)+1/(4*d^2*b)) := by
  have h0 : IntegrableOn (fun s : ℝ => Real.exp (-d*s^2)) (Ioi b) := by
    simpa only [pow_zero,one_mul] using
      (gauss_moment_integrable hd 0).mono_set (Ioi_subset_Ioi hb.le)
  have h1 : IntegrableOn (fun s : ℝ => s*Real.exp (-d*s^2)) (Ioi b) := by
    simpa only [pow_one] using
      (gauss_moment_integrable hd 1).mono_set (Ioi_subset_Ioi hb.le)
  have h := setIntegral_mono_on (h0.const_mul b) h1 measurableSet_Ioi
    (fun s hs => mul_le_mul_of_nonneg_right (mem_Ioi.mp hs).le (Real.exp_pos _).le)
  rw [integral_const_mul,tail_first d b hd hb.le] at h
  have hle : (∫ s in Ioi b,Real.exp (-d*s^2))≤Real.exp (-d*b^2)/(2*d*b) := by
    apply (le_div_iff₀ (show 0<2*d*b by positivity)).2
    have hh := mul_le_mul_of_nonneg_left h (show 0≤2*d by positivity)
    have he : (2*d)*(Real.exp (-d*b^2)/(2*d))=Real.exp (-d*b^2) := by
      field_simp [hd.ne']
    linarith only [hh,he]
  rw [tail_second_identity d b hd hb.le]
  calc
    _ ≤ b*Real.exp (-d*b^2)/(2*d)+(1/(2*d))*(Real.exp (-d*b^2)/(2*d*b)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hle (by positivity)) _
    _ = _ := by field_simp [hd.ne',hb.ne']; ring

/-- The full fourth Gaussian moment is already audited in #410.
This is its closed scalar form for the lattice loss. -/
lemma gaussian_fourth_closed (d : ℝ) (hd : 0 < d) :
    (∫ s in Ioi (0:ℝ),s^4*Real.exp (-d*s^2))=
      3*Real.sqrt (Real.pi/d)/(8*d^2) := by
  have h0 := gauss_moment_0 (d := d)
  have h2 := gauss_moment_step hd 0
  have h4 := gauss_moment_step hd 2
  rw [h4,h2,h0]
  field_simp [hd.ne']; ring

end
end Swarm.BBFM7.ActualRescaledGaussian

#print axioms Swarm.BBFM7.ActualRescaledGaussian.gaussian_tail_closed
#print axioms Swarm.BBFM7.ActualRescaledGaussian.gaussian_fourth_closed
