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
  rw [h]
  ring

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
  calc
    _ = ((∫ s in Ioi b,s^2*Real.exp (-d*s^2))-
        (1/(2*d))*(∫ s in Ioi b,Real.exp (-d*s^2)))+
        (1/(2*d))*(∫ s in Ioi b,Real.exp (-d*s^2)) := by ring
    _ = (0-F b)+(1/(2*d))*(∫ s in Ioi b,Real.exp (-d*s^2)) := by rw [h]
    _ = _ := by dsimp [F]; ring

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
      add_le_add_right (mul_le_mul_of_nonneg_left hle (by positivity))
        (b*Real.exp (-d*b^2)/(2*d))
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

def tailScalar (D b : ℝ) : ℝ :=
  Real.exp (-D*b^2)*(b/(2*D)+1/(4*D^2*b))

def latticeScalar (D V : ℝ) : ℝ :=
  (1/(12*V))*(3*Real.sqrt (Real.pi/D)/(8*D^2))

/-- The tangent-envelope formula used in the existing rational
moderate cells is larger, so those cells need not be recomputed
just to replace the Gaussian tail integral by the sharper one. -/
lemma tailScalar_le_tangent (D b : ℝ) (hD : 0 < D) (hb : 0 < b) :
    tailScalar D b ≤
      Real.exp (-D*b^2)*(b^2/(2*D*b)+
        2*b/(2*D*b)^2+2/(2*D*b)^3) := by
  unfold tailScalar
  have h : b^2/(2*D*b)+2*b/(2*D*b)^2+2/(2*D*b)^3 =
      b/(2*D)+1/(4*D^2*b)+1/(4*D^2*b)+2/(2*D*b)^3 := by
    field_simp [hD.ne',hb.ne']
    ring
  rw [h]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h1 : 0 ≤ 1/(4*D^2*b) := by positivity
  have h2 : 0 ≤ 2/(2*D*b)^3 := by positivity
  linarith only [h1,h2]

/-- Complete Gaussian contribution in the literal normalized low arc,
with no infinite integral in the lower bound. The remaining
source-dependent square is the actual finite jointExpect, not a
hypothesis. The existing cell ledger may use a smaller certified c. -/
theorem actual_gaussian_low_arc_closed (d m k : ℕ) (z a c : ℝ)
    (hd : 0 < d) (hm : 0 < m) (hz : 0 < z) (hz1 : z ≤ 1)
    (ha : 0 < a) (hc : 0 < c) (hc1 : c ≤ 1)
    (hres : (16/25)*c*SourcePathKernel.JointFourier.CenteredBits.refVariance d m z ≤
      ActualGaussianIntegral.varianceReserve d m z) :
    let V := SourcePathKernel.JointFourier.CenteredBits.refVariance d m z
    let D := gaussianDamp d m z
    Real.sqrt (Real.pi/2)/(c*Real.sqrt c)*gaussianBracket d m k z c -
      tailScalar D (Real.sqrt V*a) - latticeScalar D V ≤
      (V*Real.sqrt V)*
        (∫ t in (0:ℝ)..a,2*(1-Real.cos t)*
          SourcePathKernel.JointFourier.CenteredBits.mixGaussian d m z t k) := by
  dsimp only
  let V := SourcePathKernel.JointFourier.CenteredBits.refVariance d m z
  let D := gaussianDamp d m z
  let b := Real.sqrt V*a
  have hV : 0 < V := refVariance_pos' d m z hd hm hz hz1
  have hR := reserve_pos' d m z hd hm hz hz1
  have hD : 0 < D := by dsimp [D,gaussianDamp]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have ht : gaussianTail d m z a≤tailScalar D b :=
    gaussian_tail_closed D b hD hb
  have hl : latticeDefect d m z=latticeScalar D V := by
    unfold latticeDefect latticeScalar
    rw [gaussian_fourth_closed D hD]
  have h := actual_gaussian_low_arc d m k z a c hd hm hz hz1 ha.le hc hc1 hres
  rw [hl] at h
  linarith only [h,ht]

theorem actual_gaussian_low_arc_closed_automatic (d m k : ℕ) (z a : ℝ)
    (hd : 0 < d) (hm : 0 < m) (hz : 0 < z) (hz1 : z ≤ 1) (ha : 0 < a) :
    let V := SourcePathKernel.JointFourier.CenteredBits.refVariance d m z
    let D := gaussianDamp d m z
    let c := reserveScale d m z
    Real.sqrt (Real.pi/2)/(c*Real.sqrt c)*gaussianBracket d m k z c -
      tailScalar D (Real.sqrt V*a) - latticeScalar D V ≤
      (V*Real.sqrt V)*
        (∫ t in (0:ℝ)..a,2*(1-Real.cos t)*
          SourcePathKernel.JointFourier.CenteredBits.mixGaussian d m z t k) := by
  dsimp only
  obtain ⟨hc,hc1,hres⟩ := reserveScale_spec d m z hd hm hz hz1
  exact actual_gaussian_low_arc_closed d m k z a (reserveScale d m z)
    hd hm hz hz1 ha hc hc1 hres

end
end Swarm.BBFM7.ActualRescaledGaussian

#print axioms Swarm.BBFM7.ActualRescaledGaussian.gaussian_tail_closed
#print axioms Swarm.BBFM7.ActualRescaledGaussian.gaussian_fourth_closed

#print axioms Swarm.BBFM7.ActualRescaledGaussian.actual_gaussian_low_arc_closed_automatic
