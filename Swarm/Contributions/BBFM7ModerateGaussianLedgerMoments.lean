import Swarm.Contributions.BBFM7ModerateLedgerRounding
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exact half-line Gaussian moments and directed bounds for the
unchanged Gaussian recurrence in the 460-cell ledger. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Swarm.BBFM7.SingleGeometricLedger
noncomputable section
set_option maxHeartbeats 4000000

def gaussianMoment (d : ℝ) (n : ℕ) : ℝ :=
  ∫ s in Ioi (0:ℝ), s^n * Real.exp (-d*s^2)

private lemma moment_integrable (d : ℝ) (n : ℕ) (hd : 0 < d) :
    Integrable (fun s : ℝ => s^n*Real.exp (-d*s^2)) := by
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq hd (s := (n:ℝ))
      (by linarith only [Nat.cast_nonneg (α := ℝ) n])

/-- Integration by parts on the full half-line. The boundary at infinity
vanishes by Gaussian decay, including every natural moment order. -/
theorem gaussianMoment_recurrence (d : ℝ) (n : ℕ) (hd : 0 < d) :
    gaussianMoment d (n+2) = ((n:ℝ)+1)/(2*d)*gaussianMoment d n := by
  let F : ℝ → ℝ := fun s => s^(n+1)*Real.exp (-d*s^2)
  let f : ℝ → ℝ := fun s => ((n:ℝ)+1)*(s^n*Real.exp (-d*s^2)) -
      (2*d)*(s^(n+2)*Real.exp (-d*s^2))
  have hder (s : ℝ) (_ : s ∈ Ici (0:ℝ)) : HasDerivAt F (f s) s := by
    have hsq : HasDerivAt (fun x : ℝ => -d*x^2) (-d*(2*s)) s :=
      ((hasDerivAt_pow 2 s).const_mul (-d)).congr_deriv (by ring)
    have he := hsq.exp
    have hp := hasDerivAt_pow (n+1) s
    apply (hp.mul he).congr_deriv
    simp only [f, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    ring
  have hfi : IntegrableOn f (Ioi (0:ℝ)) :=
    ((moment_integrable d n hd).const_mul ((n:ℝ)+1)).sub
      ((moment_integrable d (n+2) hd).const_mul (2*d)) |>.integrableOn
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hd ((n+1:ℕ):ℝ)
    have he : Tendsto (fun x : ℝ => Real.exp (-(1/2)*x)) atTop (𝓝 0) := by
      exact Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (by norm_num : -(1/2:ℝ)<0)).mpr tendsto_id)
    have hl := h.tendsto_zero_of_tendsto he
    simpa only [F, Real.rpow_natCast] using hl
  have hz := integral_Ioi_of_hasDerivAt_of_tendsto' hder hfi hlim
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hz
  unfold f at hz
  rw [integral_sub ((moment_integrable d n hd).const_mul _).integrableOn
      ((moment_integrable d (n+2) hd).const_mul _).integrableOn,
    integral_const_mul, integral_const_mul] at hz
  change ((n:ℝ)+1)*gaussianMoment d n - (2*d)*gaussianMoment d (n+2) = 0 at hz
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (show 2*d ≠ 0 by positivity)).2
  nlinarith only [hz]

theorem gaussianMoment_zero (d : ℝ) :
    gaussianMoment d 0 = Real.sqrt (Real.pi/d)/2 := by
  simp only [gaussianMoment, pow_zero, one_mul, integral_gaussian_Ioi]

private theorem gaussian_base_sound (d : ℚ) (hd : 0 < d) :
    gaussianMoment (d:ℝ) 0 ≤ (su ((22/7:ℚ)/(4*d)):ℝ) := by
  have hdr : 0 < (d:ℝ) := by exact_mod_cast hd
  have hpi : Real.pi ≤ (22/7:ℝ) := by linarith only [Real.pi_lt_d4]
  have h := (sqrt_enclosure ((22/7:ℚ)/(4*d)) (by positivity)).2.le
  push_cast at h
  have hdiv : Real.pi/(4*(d:ℝ)) ≤ (22/7:ℝ)/(4*(d:ℝ)) :=
    div_le_div_of_nonneg_right hpi (by positivity)
  have hs := (Real.sqrt_le_sqrt hdiv).trans h
  rw [gaussianMoment_zero]
  have he : Real.sqrt (Real.pi/(4*(d:ℝ))) = Real.sqrt (Real.pi/(d:ℝ))/2 := by
    rw [show Real.pi/(4*(d:ℝ)) = (Real.pi/(d:ℝ))/4 by ring,
      Real.sqrt_div (by positivity : 0 ≤ Real.pi/(d:ℝ))]
    norm_num
  rw [he] at hs
  exact hs

private def parametricGaussianI (u s : ℚ → ℚ) (d : ℚ) (r : ℕ) : ℚ :=
  (List.range (r/2)).foldl (fun v k => u (v*(2*(k:ℚ)+1)/(2*d)))
    (s ((22/7:ℚ)/(4*d)))

private theorem eval_zero (u s : ℚ → ℚ) (d : ℚ) :
    parametricGaussianI u s d 0 = s ((22/7:ℚ)/(4*d)) := by rfl

private theorem eval_step (u s : ℚ → ℚ) (d : ℚ) (n : ℕ) :
    parametricGaussianI u s d (2*n+2) =
      u (parametricGaussianI u s d (2*n)*(2*(n:ℚ)+1)/(2*d)) := by
  unfold parametricGaussianI
  rw [show (2*n+2)/2=n+1 by omega, show (2*n)/2=n by omega, List.range_succ]
  change (List.flatMap (fun k : ℕ => [(k:ℚ)]) (List.range n ++ [n])).foldl _ _ =
    u ((List.flatMap (fun k : ℕ => [(k:ℚ)]) (List.range n)).foldl _ _ * (2*(n:ℚ)+1)/(2*d))
  rw [List.flatMap_append, List.foldl_append]
  rfl

private theorem eval_sound (u s : ℚ → ℚ) (d : ℚ) (n : ℕ) (hd : 0 < d)
    (hu : ∀ x : ℚ, (x:ℝ) ≤ (u x:ℝ))
    (F : ℕ → ℝ)
    (hbase : F 0 ≤ (s ((22/7:ℚ)/(4*d)):ℝ))
    (hrec : ∀ n, F (n+2) = ((n:ℝ)+1)/(2*(d:ℝ))*F n) :
    F (2*n) ≤ (parametricGaussianI u s d (2*n):ℝ) := by
  have hdr : 0 < (d:ℝ) := by exact_mod_cast hd
  induction n with
  | zero => simpa only [Nat.mul_zero,eval_zero] using hbase
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega, hrec, eval_step]
    let q : ℚ := parametricGaussianI u s d (2*n)
    have hcoef : 0 ≤ (((2*n:ℕ):ℝ)+1)/(2*(d:ℝ)) := by positivity
    have h := mul_le_mul_of_nonneg_left ih hcoef
    let x : ℚ := q*(2*(n:ℚ)+1)/(2*d)
    have he : (((2*n:ℕ):ℝ)+1)/(2*(d:ℝ))*(q:ℝ) = (x:ℝ) := by
      dsimp [x]
      push_cast
      ring
    change _ ≤ (((2*n:ℕ):ℝ)+1)/(2*(d:ℝ))*(q:ℝ) at h
    exact h.trans (he.le.trans (hu x))

/-- Each iteration of the original evaluator rounds upward and multiplies
by exactly the Gaussian integration-by-parts factor. No new evaluator. -/
theorem gaussianI_even_sound (d : ℚ) (n : ℕ) (hd : 0 < d) :
    gaussianMoment (d:ℝ) (2*n) ≤ (gaussianI d (2*n):ℝ) :=
  eval_sound up su d n hd up_real (gaussianMoment (d:ℝ))
    (gaussian_base_sound d hd)
    (fun i => gaussianMoment_recurrence (d:ℝ) i (by exact_mod_cast hd))

/-- All even-order moments, in particular the literal orders 4,6,8. -/
theorem gaussianI_sound (d : ℚ) (r : ℕ) (hd : 0 < d) (hr : r%2=0) :
    gaussianMoment (d:ℝ) r ≤ (gaussianI d r:ℝ) := by
  have h : 2*(r/2)=r := by omega
  simpa only [h] using gaussianI_even_sound d (r/2) hd

/-- The exact main mass used as 5/4 in marginData is strictly larger. -/
theorem main_reference_mass :
    (5/4:ℝ) < gaussianMoment (1/2) 2 := by
  have he := gaussianMoment_recurrence (1/2) 0 (by norm_num)
  norm_num at he
  rw [he, gaussianMoment_zero]
  have hs : (5/2:ℝ) < Real.sqrt (Real.pi/(1/2)) := by
    rw [← Real.sqrt_sq (by norm_num : 0 ≤ (5/2:ℝ))]
    apply Real.sqrt_lt_sqrt (by positivity)
    linarith only [Real.pi_gt_d2]
  linarith only [hs]

end
#print axioms gaussianMoment_recurrence
#print axioms gaussianI_sound
#print axioms main_reference_mass
end Swarm.BBFM7.SingleGeometricLedger
