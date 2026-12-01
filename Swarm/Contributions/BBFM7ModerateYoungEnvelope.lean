import Swarm.Contributions.BBFM7ModerateLiteralBudget

/-! A sharp two-moment payment for the literal signed mean deficit.
The monotone envelope is transported on the actual conditional law.
The new quadratic majorant is global on the real line, so there is no
hidden support restriction on the completed geometric comparison. -/

namespace Swarm.BBFM7.ModerateYoungEnvelope
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open RetainedFourier RetainedFourier.GoodPath
open SourcePathKernel.JointFourier.CenteredBits
open ModerateCarry ModerateLiteralBudget

noncomputable section

def quadA (t : ℝ) : ℝ := 1/2+t/4+1/(4*t)
def quadB (s t : ℝ) : ℝ := -(s+s/t)
def quadC (s t : ℝ) : ℝ := s^2/t
def majorant (s t y : ℝ) : ℝ :=
  quadA t*y^2+quadB s t*y+quadC s t

/-- A positive quadratic majorizes both zero and y(y-2s).
These two square identities are exact, for every real y. -/
theorem majorant_squares (s t y : ℝ) (ht : 0<t) :
    4*t*majorant s t y=((t+1)*y-2*s)^2 ∧
    4*t*(majorant s t y-y*(y-2*s))=((t-1)*y+2*s)^2 := by
  constructor <;> unfold majorant quadA quadB quadC <;>
    field_simp [ht.ne'] <;> ring

theorem majorant_bounds (s t y : ℝ) (ht : 0<t) :
    0≤majorant s t y ∧ y*(y-2*s)≤majorant s t y := by
  obtain ⟨h1,h2⟩ := majorant_squares s t y ht
  have hp : 0<4*t := by positivity
  constructor
  · by_contra! h
    have hn := mul_neg_of_pos_of_neg hp h
    rw [h1] at hn
    exact (not_lt_of_ge (sq_nonneg _)) hn
  · by_contra! h
    have hn := mul_neg_of_pos_of_neg hp (sub_neg.mpr h)
    rw [h2] at hn
    exact (not_lt_of_ge (sq_nonneg _)) hn

/-- Replace the old S²+(y-S)² payment by a tunable quadratic on a
whole interval of saddle shifts. No truncation or absolute-error
estimate is involved. -/
theorem envelope_interval_majorant (s S U t y : ℝ)
    (hs : 0≤s) (hsS : s≤S) (hSU : S≤U) (ht : 0<t) :
    envelope S y≤U^2+majorant s t y := by
  have hS : 0≤S := hs.trans hsS
  have hsq : S^2≤U^2 := pow_le_pow_left₀ hS hSU 2
  obtain ⟨h0,hq⟩ := majorant_bounds s t y ht
  unfold envelope
  apply max_le
  · linarith only [hsq,h0]
  · by_cases hy : y≤2*S
    · have hm : max 0 (y-S)≤S := max_le hS (by linarith)
      have hh := pow_le_pow_left₀ (le_max_left 0 (y-S)) hm 2
      linarith only [hh,hsq,h0]
    · have hy0 : 0≤y := by linarith
      have hyS : 0≤y-S := by linarith
      rw [max_eq_right hyS]
      have hprod := mul_nonneg (sub_nonneg.mpr hsS) hy0
      nlinarith only [hsq,hprod,hq]

lemma quadA_nonneg (t : ℝ) (ht : 0<t) : 0≤quadA t := by
  unfold quadA
  positivity

/-- Evaluate the new envelope against the same completed comparator
as #456, with outward adjoint coefficient and offset enclosures.
The mean is exact; only the variance is an upper bound. -/
theorem comparison_envelope (d : ℕ) (r : ℕ→ℝ) (K : ℕ→ℕ)
    (C : ℕ→ℝ) (x s S U t : ℝ)
    (hr : ∀ i, 0≤r i) (hr1 : ∀ i, r i<1)
    (hs : 0≤s) (hsS : s≤S) (hSU : S≤U) (ht : 0<t) :
    let mu := x+totalMean d r C
    let V := totalVar d r C
    eval d r K C x (envelope S) ≤
      U^2+quadA t*(mu^2+V)+quadB s t*mu+quadC s t := by
  dsimp only
  have he := eval_mono d r K C hr hr1 x x (envelope S)
    (fun y => quadA t*y^2+quadB s t*id y+(U^2+quadC s t))
    (fun y => by
      have h := envelope_interval_majorant s S U t (x+y) hs hsS hSU ht
      unfold majorant at h
      simp only [id_eq]
      linarith only [h])
  rw [eval_linear] at he
  have hq := eval_shifted_second d r K C x 0 hr hr1
  simp only [sub_zero] at hq
  have hm := eval_first d r K C x hr1
  have hq' := mul_le_mul_of_nonneg_left hq (quadA_nonneg t ht)
  rw [hm] at he
  linarith only [he,hq']

/-- Literal source signed prefix-square bound, including arbitrary
exhausting depth D and outward adjoint coefficient enclosures.
No independent actual lags, and no assumed source moment bound.
The remaining hypotheses are scalar interval/ratio/capacity bounds. -/
theorem literal_prefix_young (D d m : ℕ) (hD : d≤D)
    (z s S U t : ℝ) (hz : 0<z) (hz1 : z≤1)
    (hs : 0≤s) (hsS : s≤S) (hSU : S≤U) (ht : 0<t)
    (r : ℕ→ℝ) (K : ℕ→ℕ) (C : ℕ→ℝ) (x : ℝ)
    (hr : ∀ i, 0≤r i) (hr1 : ∀ i, r i<1)
    (hK : ∀ i<d, levelRow i m≤K i)
    (hR : ∀ i<d, rho (levelTilt i z)≤r i)
    (hc : ∀ i, coeffs d (lossCoeff z) i≤C i)
    (hx : carryBase d (lossCoeff z)≤x) :
    let mu := x+totalMean d r C
    let V := totalVar d r C
    jointExpect D m m 0 z (fun l => (meanLoss d z l-S)^2) ≤
      U^2+quadA t*(mu^2+V)+quadB s t*mu+quadC s t := by
  dsimp only
  simp only [← literal_score]
  rw [joint_prefix_score D d m m 0 hD le_rfl z hz.le (lossCoeff z)
    (fun y => (y-S)^2)]
  have hscore := joint_mono d m m 0 le_rfl z hz.le
    (fun l => (score d (lossCoeff z) l-S)^2)
    (fun l => envelope S (score d (lossCoeff z) l))
    (fun l => square_le_envelope S _ (hs.trans hsS)
      (score_nonneg d _ (lossCoeff_nonneg z hz hz1) l))
  have hP : ((m-m:ℕ):ℝ)≤((-1:ℝ)+1)/2 := by norm_num
  have hroot := actual_carry_eval d m m z le_rfl hz r K (lossCoeff z)
    hr hr1 (lossCoeff_nonneg z hz hz1) hK hR (-1) 0 hP
    (envelope S) (envelope_mono S)
  have hroot' : jointExpect d m m 0 z
      (fun l => envelope S (score d (lossCoeff z) l)) ≤
      eval d r K (coeffs d (lossCoeff z)) (carryBase d (lossCoeff z)) (envelope S) := by
    simpa only [zero_add,neg_add_cancel,zero_div,zero_mul,add_zero] using hroot
  have hc' := eval_coeff_mono d r K (coeffs d (lossCoeff z)) C
    (carryBase d (lossCoeff z)) x hx hr hr1 hc (envelope S) (envelope_mono S)
  exact hscore.trans (hroot'.trans (hc'.trans
    (comparison_envelope d r K C x s S U t hr hr1 hs hsS hSU ht)))

/-- The deterministic moment optimization behind the payment. For
positive upper second moments A,B, the optimal t is sqrt(B/A).
The identity explains why the new budget is the sharp Cauchy bound. -/
theorem young_optimal (A B t : ℝ) (hA : 0≤A) (hB : 0≤B) (ht : 0<t) :
    Real.sqrt (A*B)≤(t*A+B/t)/2 := by
  have hs : Real.sqrt (A*B)=Real.sqrt A*Real.sqrt B := Real.sqrt_mul hA B
  have h1 := Real.sq_sqrt hA
  have h2 := Real.sq_sqrt hB
  rw [hs]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
  apply (le_of_mul_le_mul_right _ ht)
  have he : (t*A+B/t)*t=t^2*A+B := by field_simp [ht.ne']; ring
  rw [he]
  nlinarith only [sq_nonneg (t*Real.sqrt A-Real.sqrt B),
    congrArg (fun u : ℝ => t^2*u) h1,h2]

#print axioms majorant_squares
#print axioms literal_prefix_young
#print axioms young_optimal

end
end Swarm.BBFM7.ModerateYoungEnvelope
