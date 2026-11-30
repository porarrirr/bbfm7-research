import BBFM.Binary.Results
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.UnitBinomialPosterior

variable {I : Type*} [Fintype I]

/-- Finite posterior expectations, with the weights normalized at a coefficient. -/
noncomputable def avg (w f : I → ℝ) : ℝ := ∑ i, w i * f i

lemma avg_add (w f g : I → ℝ) :
    avg w (fun i => f i + g i) = avg w f + avg w g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

lemma avg_sub (w f g : I → ℝ) :
    avg w (fun i => f i - g i) = avg w f - avg w g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

lemma avg_mul_const (w f : I → ℝ) (c : ℝ) :
    avg w (fun i => f i * c) = avg w f * c := by
  unfold avg
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma avg_const (w : I → ℝ) (c : ℝ) (hw : ∑ i, w i = 1) :
    avg w (fun _ => c) = c := by
  unfold avg
  rw [← Finset.sum_mul, hw, one_mul]

lemma avg_nonneg (w f : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ avg w f := by
  unfold avg
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hf i)

lemma avg_mono (w f g : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hfg : ∀ i, f i ≤ g i) : avg w f ≤ avg w g := by
  unfold avg
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfg i) (hw i)

/-- Finite Jensen for the square, proved by expanding a nonnegative variance. -/
lemma avg_sq_jensen (w f : I → ℝ) (hw : ∑ i, w i = 1)
    (hn : ∀ i, 0 ≤ w i) : (avg w f)^2 ≤ avg w (fun i => f i ^ 2) := by
  have hp := avg_nonneg w (fun i => (f i - avg w f)^2) hn (fun i => sq_nonneg _)
  have h : avg w (fun i => (f i - avg w f)^2) =
      avg w (fun i => f i ^ 2) - (avg w f)^2 := by
    calc
      _ = avg w (fun i => (f i)^2 - f i * (2 * avg w f) + (avg w f)^2) := by
        apply congrArg (avg w)
        funext i
        ring
      _ = _ := by
        rw [avg_add, avg_sub, avg_mul_const, avg_const w _ hw]
        ring
  linarith only [hp, h]

/-- The exact posterior covariance payment without square roots or probability
imports: Jensen on the sum controls the product of the neighboring means. -/
theorem posterior_covariance (w u v : I → ℝ)
    (hw : ∑ i, w i = 1) (hn : ∀ i, 0 ≤ w i) :
    2 * (avg w u * avg w v - avg w (fun i => u i * v i)) ≤
      avg w (fun i => (u i - 1)^2) + avg w (fun i => (v i - 1)^2) := by
  have hj := avg_sq_jensen w (fun i => u i + v i) hw hn
  rw [avg_add] at hj
  have hx : avg w (fun i => (u i + v i)^2) =
      avg w (fun i => (u i - 1)^2) + avg w (fun i => (v i - 1)^2) +
        avg w (fun i => u i * v i) * 2 + avg w u * 2 + avg w v * 2 - 2 := by
    calc
      _ = avg w (fun i =>
          (u i - 1)^2 + (v i - 1)^2 + (u i * v i) * 2 + u i * 2 + v i * 2 - 2) := by
        apply congrArg (avg w)
        funext i
        ring
      _ = _ := by
        rw [avg_sub, avg_add, avg_add, avg_add, avg_add,
          avg_mul_const, avg_mul_const, avg_mul_const, avg_const w _ hw]
  rw [hx] at hj
  nlinarith only [hj, sq_nonneg (avg w u - 1), sq_nonneg (avg w v - 1)]

/-- Final finite-posterior Turan payment. Here t is 1/N, e is the absolute
omitted mass divided by the retained middle probability. Both neighboring
ratios are evaluated using the same actual retained event. -/
theorem posterior_turan_with_rare_error (w u v : I → ℝ) (t e : ℝ)
    (hw : ∑ i, w i = 1) (hn : ∀ i, 0 ≤ w i)
    (ht : 0 ≤ t) (ht' : t ≤ 1/32)
    (he0 : 0 ≤ e) (he : e ≤ t/100)
    (hprod : ∀ i, u i * v i ≤ 1-(16/33)*t)
    (hu : avg w (fun i => (u i-1)^2) ≤ (1089/3136)*t)
    (hv : avg w (fun i => (v i-1)^2) ≤ (25/49)*t)
    (hs : avg w u + avg w v ≤ 9/4) :
    (avg w u+e)*(avg w v+e) ≤ 1-t/32 := by
  have hp := avg_mono w (fun i => u i * v i) (fun _ => 1-(16/33)*t) hn hprod
  rw [avg_const w _ hw] at hp
  have hc := posterior_covariance w u v hw hn
  have hcross := mul_le_mul hs he he0 (show (0 : ℝ) ≤ 9/4 by norm_num)
  have he' : e ≤ 1/3200 := by linarith only [he, ht']
  have he2 := mul_le_mul he he' he0 (show 0 ≤ t/100 by positivity)
  nlinarith only [hp, hc, hu, hv, hcross, he2, ht]

end Swarm.BBFM7.UnitBinomialPosterior

#print axioms Swarm.BBFM7.UnitBinomialPosterior.posterior_covariance
#print axioms Swarm.BBFM7.UnitBinomialPosterior.posterior_turan_with_rare_error
