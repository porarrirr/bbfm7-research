import Swarm.Contributions.BBFM7OuterDependentMoments
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
The positive variance displacement is a binary carry cost, not a sum of
independent lag moments. A geometric-variance potential telescopes it
on the literal conditional path law, with no interval table.
-/
open Finset Set MeasureTheory
open scoped BigOperators

namespace Swarm.BBFM7.BinaryCarryVariance

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open ReferenceVariance OuterReferenceMoments ActualGaussianIntegral

noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

def fv (t : ℝ) : ℝ := t^2 * v t

def potential (t : ℝ) : ℝ := t^2 * Real.exp t / (Real.exp t-1)^2

lemma fv_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ fv t :=
  mul_nonneg (sq_nonneg _) (v_nonneg t ht)

lemma potential_nonneg (t : ℝ) : 0 ≤ potential t := by
  unfold potential
  positivity

/-- The logistic variance is exactly a difference of geometric
variance potentials at consecutive dyadic scales. -/
theorem potential_step (t : ℝ) (ht : 0 < t) :
    fv t + potential (2*t) = potential t := by
  have ht1 : 1 < Real.exp t := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr ht
  have ht2 : 1 < Real.exp (2*t) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by positivity)
  have he : Real.exp (2*t) = (Real.exp t)^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hd1 : Real.exp t-1 ≠ 0 := sub_ne_zero.mpr ht1.ne'
  have hd2 : (Real.exp t)^2-1 ≠ 0 := by rw [← he]; exact sub_ne_zero.mpr ht2.ne'
  have hd3 : 1+Real.exp t ≠ 0 := by positivity
  unfold fv potential
  rw [v_formula, he]
  field_simp [hd1,hd2,hd3]
  ring

private lemma exp_pair_ge_two (x : ℝ) :
    2 ≤ Real.exp x + Real.exp (-x) := by
  have hprod : Real.exp (-x)*Real.exp x = 1 := by
    rw [← Real.exp_add]
    simp
  have hsq := sq_nonneg (Real.exp x-1)
  have hp : 0 ≤ (Real.exp x+Real.exp (-x)-2)*Real.exp x := by
    nlinarith only [hsq,hprod]
  have hn := nonneg_of_mul_nonneg_left hp (Real.exp_pos x)
  linarith only [hn]

private lemma exp_difference_ge (x : ℝ) (hx : 0 ≤ x) :
    2*x ≤ Real.exp x-Real.exp (-x) := by
  let f : ℝ → ℝ := fun y => Real.exp y-Real.exp (-y)-2*y
  have hd : ∀ y, HasDerivAt f (Real.exp y+Real.exp (-y)-2) y := by
    intro y
    have h := ((Real.hasDerivAt_exp y).sub
      ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y))).sub
      ((hasDerivAt_id y).const_mul 2)
    exact h.congr_deriv (by ring)
  have hm : MonotoneOn f (Ici (0:ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y _ => by
        rw [(hd y).deriv]
        linarith only [exp_pair_ge_two y])
  have hh := hm (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hx) hx
  have h0 : f 0 = 0 := by simp [f]
  rw [h0] at hh
  dsimp [f] at hh
  linarith only [hh]

/-- The scaled geometric variance is at most one, globally. -/
theorem potential_le_one (t : ℝ) (ht : 0 < t) :
    potential t ≤ 1 := by
  have hprod : Real.exp (-(t/2))*Real.exp (t/2)=1 := by
    rw [← Real.exp_add]
    rw [show -(t/2)+t/2=0 by ring,Real.exp_zero]
  have hsq : Real.exp (t/2)*Real.exp (t/2)=Real.exp t := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_right (exp_difference_ge (t/2) (by positivity))
    (Real.exp_pos (t/2)).le
  have hpay : t*Real.exp (t/2) ≤ Real.exp t-1 := by
    nlinarith only [h,hprod,hsq]
  have h1 : 1 < Real.exp t := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr ht
  have hs := pow_le_pow_left₀ (show 0 ≤ t*Real.exp (t/2) by positivity) hpay 2
  unfold potential
  apply (div_le_iff₀ (show 0 < (Real.exp t-1)^2 by positivity)).2
  calc
    t^2*Real.exp t = (t*Real.exp (t/2))^2 := by rw [← hsq]; ring
    _ ≤ (Real.exp t-1)^2 := hs
    _ = _ := by ring

/-- The real normalized shift, recursively on the actual ordered lag path. -/
def carryShift : ℕ → ℝ → (ℕ → ℕ) → ℝ
  | 0, _, _ => 0
  | d+1, t, lag => (fv (2*t)-2*fv t)*(lag 0:ℝ)+
      carryShift d (2*t) (fun i => lag (i+1))

lemma carryShift_sum (d : ℕ) (t : ℝ) (lag : ℕ → ℕ) :
    carryShift d t lag = ∑ i ∈ range d,
      (fv (2*(t*(2:ℝ)^i))-2*fv (t*(2:ℝ)^i))*(lag i:ℝ) := by
  induction d generalizing t lag with
  | zero => simp [carryShift]
  | succ d ih =>
    rw [carryShift, ih, Finset.sum_range_succ']
    have he : (∑ i ∈ range d,
        (fv (2*((2*t)*(2:ℝ)^i))-2*fv ((2*t)*(2:ℝ)^i))*(lag (i+1):ℝ)) =
      ∑ i ∈ range d,
        (fv (2*(t*(2:ℝ)^(i+1)))-2*fv (t*(2:ℝ)^(i+1)))*(lag (i+1):ℝ) := by
      apply sum_congr rfl
      intro i _
      rw [show (2*t)*(2:ℝ)^i=t*(2:ℝ)^(i+1) by rw [pow_succ]; ring]
    rw [he]
    simp only [pow_zero,mul_one]
    ring

/-- Exact identity with the verified literal source moment, not a new
random variable or a different polynomial. -/
theorem carryShift_eq (d : ℕ) (t : ℝ) (lag : ℕ → ℕ) :
    carryShift d t lag = t^2*varShift d (Real.exp (-t)) lag := by
  rw [carryShift_sum,varShift,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have hi : levelTilt i (Real.exp (-t)) = Real.exp (-(t*(2:ℝ)^i)) := by
    rw [levelTilt_exp_neg, D_eq]
  have hi2 : (levelTilt i (Real.exp (-t)))^2 =
      Real.exp (-(2*(t*(2:ℝ)^i))) := by
    rw [hi,pow_two,← Real.exp_add]
    congr 1
    ring
  rw [hi2,hi,variance_probability_exp_neg,variance_probability_exp_neg]
  unfold fv
  ring

/-- Retain the lower endpoint of the actual conditional support. The
older conditional_mono forgets this endpoint, losing the carry constraint. -/
lemma conditional_mono_support (m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f g : ℕ → ℝ) (h : ∀ l, m-a ≤ l → l ≤ m → f l ≤ g l) :
    conditional m a b z f ≤ conditional m a b z g := by
  unfold conditional
  apply div_le_div_of_nonneg_right _ (normalizer_pos m a b ha z hz).le
  unfold weighted
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (h (m-a+i) (by omega) (by omega))
    (excessWeight_nonneg m a b z hz i)

/-- The complete path's positive normalized variance shift pays only
one binary carry per level. The negative root term is retained so that
the inductive inequality closes at the literal child cutoff. -/
theorem joint_carryShift_le (d m a b : ℕ) (ha : a ≤ m) (hm : m < 2^d)
    (t : ℝ) (ht : 0 < t) :
    jointExpect d m a b (Real.exp (-t)) (carryShift d t) ≤
      potential (2*t)-2*fv t*((m-a:ℕ):ℝ) := by
  induction d generalizing m a b t with
  | zero =>
    have hm0 : m=0 := by simpa using hm
    have ha0 : a=0 := by omega
    subst m
    subst a
    simpa [jointExpect,carryShift] using potential_nonneg (2*t)
  | succ d ih =>
    have hmchild : m/2 < 2^d := by rw [pow_succ] at hm; omega
    let z := Real.exp (-t)
    let C := potential (2*t)-2*fv t*((m-a:ℕ):ℝ)
    have hz : 0 ≤ z := Real.exp_nonneg _
    have htilt : z^2=Real.exp (-(2*t)) := by
      dsimp [z]
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    have hstep := potential_step (2*t) (by positivity)
    have hF1 := fv_nonneg t ht.le
    have hF2 := fv_nonneg (2*t) (by positivity)
    have hpoint : ∀ l, m-a ≤ l → l ≤ m →
        jointExpect d (m/2) ((m-l)/2) 0 (z^2)
          (fun tail => carryShift (d+1) t (consLag l tail)) ≤ C := by
      intro l hlo hhi
      have hc : (m-l)/2 ≤ m/2 := by omega
      have hchild := ih (m/2) ((m-l)/2) 0 hc hmchild (2*t) (by positivity)
      have hfun : (fun tail => carryShift (d+1) t (consLag l tail)) =
          (fun tail => (fv (2*t)-2*fv t)*(l:ℝ)+carryShift d (2*t) tail) := by
        funext tail
        rfl
      rw [hfun, joint_add d (m/2) ((m-l)/2) 0 hc (z^2) (sq_nonneg z),
        joint_const d (m/2) ((m-l)/2) 0 hc (z^2) (sq_nonneg z), htilt]
      have hb : l ≤ 2*(m/2-(m-l)/2)+1 := by omega
      have hbR : (l:ℝ) ≤ 2*((m/2-(m-l)/2:ℕ):ℝ)+1 := by exact_mod_cast hb
      have hloR : ((m-a:ℕ):ℝ) ≤ (l:ℝ) := by exact_mod_cast hlo
      have hpay := mul_le_mul_of_nonneg_left hbR hF2
      have hroot := mul_le_mul_of_nonneg_left hloR (show 0 ≤ 2*fv t by positivity)
      dsimp [C]
      linarith only [hchild,hpay,hroot,hstep]
    have hh := conditional_mono_support m a b ha z hz
      (fun l => jointExpect d (m/2) ((m-l)/2) 0 (z^2)
        (fun tail => carryShift (d+1) t (consLag l tail)))
      (fun _ => C) hpoint
    rw [conditional_const m a b ha z hz C] at hh
    exact hh

/-- The actual unbounded-depth source variance increase has a uniform
upper bound 1/t², without a lag moment, interval or independence premise. -/
theorem joint_scaled_varShift_le_one (d m : ℕ) (hm : m < 2^d)
    (t : ℝ) (ht : 0 < t) :
    jointExpect d m m 0 (Real.exp (-t))
      (fun lag => t^2*varShift d (Real.exp (-t)) lag) ≤ 1 := by
  have h := joint_carryShift_le d m m 0 le_rfl hm t ht
  have he : carryShift d t =
      (fun lag => t^2*varShift d (Real.exp (-t)) lag) := by
    funext lag
    exact carryShift_eq d t lag
  rw [he] at h
  have hp := potential_le_one (2*t) (by positivity)
  have hp' : potential (2*t)-2*fv t*((m-m:ℕ):ℝ) ≤ 1 := by
    rw [Nat.sub_self,Nat.cast_zero,mul_zero,sub_zero]
    exact hp
  exact h.trans hp'

theorem actual_scaled_varShift_le_one (m : ℕ) (t : ℝ) (ht : 0 < t) :
    jointExpect (Nat.log 2 m+1) m m 0 (Real.exp (-t))
      (fun lag => t^2*varShift (Nat.log 2 m+1) (Real.exp (-t)) lag) ≤ 1 :=
  joint_scaled_varShift_le_one _ m (Nat.lt_pow_succ_log_self (by norm_num) m) t ht

/-- Direct application to the existing signed Gaussian score. Only the
displacement bound remains; the positive variance-shift table is gone. -/
theorem gaussianScore_lower (d m k : ℕ) (t V A : ℝ)
    (hm : m < 2^d) (ht : 0 < t) (hV : 0 < V)
    (hk : (k:ℝ) = refMean d m (Real.exp (-t))-4/t)
    (hA : jointExpect d m m 0 (Real.exp (-t))
      (fun lag => (t*meanLoss d (Real.exp (-t)) lag-4)^2) ≤ A^2) :
    1-(3/2:ℝ)/(t^2*V)-(13/5:ℝ)*A^2/(t^2*V) ≤
      gaussianScore d m (Real.exp (-t)) V k := by
  let z := Real.exp (-t)
  let f := fun lag => t^2*varShift d z lag
  let g := fun lag => (t*meanLoss d z lag-4)^2
  have hz : 0 ≤ z := Real.exp_nonneg _
  have hf : jointExpect d m m 0 z f ≤ 1 :=
    joint_scaled_varShift_le_one d m hm t ht
  have hg : jointExpect d m m 0 z g ≤ A^2 := hA
  have hnorm (lag : ℕ → ℕ) :
      ((refMean d m z-(k:ℝ)-meanLoss d z lag)/Real.sqrt V)^2 =
        g lag/(t^2*V) := by
    have hk' : (k:ℝ)=refMean d m z-4/t := hk
    rw [hk',div_pow,Real.sq_sqrt hV.le]
    dsimp [g]
    field_simp [ht.ne',hV.ne']
    ring
  unfold gaussianScore
  change _ ≤ jointExpect d m m 0 z _
  have he : (fun lag => 1-(3/2:ℝ)*(varShift d z lag/V)-
      (13/5:ℝ)*((refMean d m z-(k:ℝ)-meanLoss d z lag)/Real.sqrt V)^2) =
      (fun lag => (-(3/2:ℝ)/(t^2*V))*f lag+
        (-(13/5:ℝ)/(t^2*V))*g lag+1) := by
    funext lag
    rw [hnorm]
    dsimp [f]
    field_simp [ht.ne',hV.ne']
    ring
  rw [he,joint_linear d m m 0 le_rfl z hz f g _ _ _]
  have hc1 : (-(3/2:ℝ)/(t^2*V)) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · norm_num
    · positivity
  have hc2 : (-(13/5:ℝ)/(t^2*V)) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg
    · norm_num
    · positivity
  have h1 := mul_le_mul_of_nonpos_left hf hc1
  have h2 := mul_le_mul_of_nonpos_left hg hc2
  ring_nf at h1 h2 ⊢
  linarith only [h1,h2]

/-- Actual Gaussian integral lower bound using the new analytic
variance upper payment. The lower reserve and signed displacement
are the distinct remaining certificate inputs. -/
theorem actual_gaussian_lower (d m k : ℕ) (t V A : ℝ)
    (hm : m < 2^d) (ht : 0 < t) (hV : 0 < V)
    (hVref : V = refVariance d m (Real.exp (-t)))
    (hk : (k:ℝ) = refMean d m (Real.exp (-t))-4/t)
    (hreserve : (16/25:ℝ)*V ≤ varianceReserve d m (Real.exp (-t)))
    (hA : jointExpect d m m 0 (Real.exp (-t))
      (fun lag => (t*meanLoss d (Real.exp (-t)) lag-4)^2) ≤ A^2) :
    Real.sqrt (Real.pi/2)*(1-(3/2:ℝ)/(t^2*V)-(13/5:ℝ)*A^2/(t^2*V)) ≤
      ∫ s : ℝ in Ioi 0, normalizedCurve d m (Real.exp (-t)) V k s := by
  exact (mul_le_mul_of_nonneg_left
    (gaussianScore_lower d m k t V A hm ht hV hk hA)
    (Real.sqrt_nonneg _)).trans
      (actual_gaussian_integral_lower d m (Real.exp (-t)) V k
        (Real.exp_nonneg _) hV hVref hreserve)

end
end Swarm.BBFM7.BinaryCarryVariance

#print axioms Swarm.BBFM7.BinaryCarryVariance.potential_step
#print axioms Swarm.BBFM7.BinaryCarryVariance.actual_scaled_varShift_le_one
#print axioms Swarm.BBFM7.BinaryCarryVariance.actual_gaussian_lower
