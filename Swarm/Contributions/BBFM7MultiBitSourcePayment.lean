import Swarm.Contributions.BBFM7MultiBitCompletion

/-! Direct transport from the comparison recurrence to literal meanLoss.
The adverse first moment is paid by the very same positive-part square.
No separate first-moment replay, independent-lag premise or fine/coarse
covariance premise. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.MultiBitMoments
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open OuterDependentMoments
noncomputable section
set_option maxHeartbeats 2000000

def scoreCoeff (z : ℝ) (i : ℕ) : ℝ :=
  2*(2:ℝ)^i*(probability (levelTilt i z)-probability ((levelTilt i z)^2))

lemma score_nonneg (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (i : ℕ) :
    0 ≤ scoreCoeff z i := by
  have ht := levelTilt_range i z hz hz1
  have hsq : (levelTilt i z)^2 ≤ levelTilt i z := by
    nlinarith only [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)]
  unfold scoreCoeff
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (ActualSignedArc128.prob_mono' _ _ (sq_nonneg _) hsq))

theorem lagPay_sum (h : ℕ) (C : ℕ → ℝ) (l : ℕ → ℕ) :
    lagPay h C l = ∑ i ∈ range h, C i*(l i:ℝ) := by
  induction h generalizing C l with
  | zero => simp [lagPay]
  | succ h ih =>
    rw [lagPay, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    ring

/-- Prefix payoffs have exactly the same marginal distribution at every
larger path depth. No independence and no upper bound on t. -/
theorem joint_prefix_pay (h t m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (C : ℕ → ℝ) (f : ℝ → ℝ) :
    jointExpect (h+t) m a b z (fun l => f (lagPay h C l)) =
      jointExpect h m a b z (fun l => f (lagPay h C l)) := by
  induction h generalizing m a b z C f with
  | zero =>
    simp only [zero_add, lagPay]
    rw [joint_const t m a b ha z hz, jointExpect]
  | succ h ih =>
    rw [show h+1+t=h+t+1 by omega, jointExpect, jointExpect]
    congr 1
    funext l
    change jointExpect (h+t) (m/2) ((m-l)/2) 0 (z^2)
      (fun tail => f (C 0*(l:ℝ)+lagPay h (fun i => C (i+1)) tail)) =
      jointExpect h (m/2) ((m-l)/2) 0 (z^2)
      (fun tail => f (C 0*(l:ℝ)+lagPay h (fun i => C (i+1)) tail))
    exact ih (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z)
      (fun i => C (i+1)) (fun x => f (C 0*(l:ℝ)+x))

theorem literal_fine_square (h t m U : ℕ) (z s : ℝ)
    (D : ℕ → ℕ) (r : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (hm : m ≤ U) (hz : 0 < z) (hz1 : z ≤ 1)
    (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1)
    (hratio : ∀ i j, rho (levelTilt j (levelTilt i z)) ≤ r i j)
    (hC : ∀ i, 0 ≤ C i)
    (hCoeff : ∀ i < h, scoreCoeff z i ≤ C i) :
    jointExpect (h+t) m m 0 z (fun l => (max 0 (meanLoss h z l-s))^2) ≤
      rewardVar h U (fun i => surv (D i+1) (r i)) C+
        (max 0 (rewardMean h U (fun i => surv (D i+1) (r i)) C-s))^2 := by
  have hle : ∀ l : ℕ → ℕ, meanLoss h z l ≤ lagPay h C l := by
    intro l
    rw [lagPay_sum, meanLoss]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (hCoeff i (mem_range.mp hi)) (Nat.cast_nonneg _)
  have hp := joint_mono (h+t) m m 0 le_rfl z hz.le _ _
    (fun l => positive_sq_monotone s (hle l))
  change jointExpect (h+t) m m 0 z (fun l => (max 0 (meanLoss h z l-s))^2) ≤
    jointExpect (h+t) m m 0 z (fun l => (max 0 (lagPay h C l-s))^2) at hp
  rw [joint_prefix_pay h t m m 0 le_rfl z hz.le C (fun x => (max 0 (x-s))^2)] at hp
  exact hp.trans (actual_positive_sq h m U z s D r C hm hz hr hratio hC)

/-- A single layer has three simultaneous norm payments: scaled second
moment, capacity times scaled first moment, and deterministic capacity.
The two stochastic bounds come from the audited actual marginals. -/
def layerNorm (m : ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  let p := probability (levelTilt i z)
  let w := (2:ℝ)^i
  let B := scoreCoeff z i
  min (B/p*Real.sqrt 3)
    (min (B/p*Real.sqrt ((3/2)*p*(m:ℝ)/w)) (B*(m:ℝ)/w))

lemma layerNorm_nonneg (m : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (i : ℕ) :
    0 ≤ layerNorm m z i := by
  have hp : 0 < probability (levelTilt i z) :=
    AggregateLoss.prob_pos _ (levelTilt_range i z hz hz1).1
  have hB := score_nonneg z hz hz1 i
  unfold layerNorm
  exact le_min (mul_nonneg (div_nonneg hB hp.le) (Real.sqrt_nonneg _))
    (le_min (mul_nonneg (div_nonneg hB hp.le) (Real.sqrt_nonneg _))
      (div_nonneg (mul_nonneg hB (Nat.cast_nonneg _)) (by positivity)))

theorem literal_layer_norm (d m i : ℕ) (hi : i < d)
    (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    Real.sqrt (jointExpect d m m 0 z
      (fun l => (scoreCoeff z i*(l i:ℝ))^2)) ≤ layerNorm m z i := by
  let p := probability (levelTilt i z)
  let w := (2:ℝ)^i
  let B := scoreCoeff z i
  have hp : 0 < p := AggregateLoss.prob_pos _ (levelTilt_range i z hz hz1).1
  have hw : 0 < w := by dsimp [w]; positivity
  have hB : 0 ≤ B := score_nonneg z hz hz1 i
  have hlag : ∀ l, CapOK d m l → (l i:ℝ) ≤ (m:ℝ)/w := by
    intro l hl
    apply (le_div_iff₀ hw).2
    have hn := (Nat.mul_le_mul_right (2^i) (hl i hi)).trans (Nat.div_mul_le_self m (2^i))
    dsimp [w]
    exact_mod_cast hn
  have hm := AllTiltDisplacement.actual_scaled_lag_moments i m 0 z hz hz1
  have hfirst : jointExpect d m m 0 z (fun l => p*(l i:ℝ)) ≤ 3/2 := by
    rw [joint_marginal d i m m 0 hi le_rfl z hz.le (fun n => p*(n:ℝ))]
    exact hm.1
  have hsecond : jointExpect d m m 0 z (fun l => (p*(l i:ℝ))^2) ≤ 3 := by
    rw [joint_marginal d i m m 0 hi le_rfl z hz.le (fun n => (p*(n:ℝ))^2)]
    exact hm.2
  have hcap2 : jointExpect d m m 0 z (fun l => (p*(l i:ℝ))^2) ≤
      (3/2)*p*(m:ℝ)/w := by
    have hpt := joint_mono_cap d m m 0 le_rfl z hz.le
      (fun l => (p*(l i:ℝ))^2)
      (fun l => (p*(m:ℝ)/w)*(p*(l i:ℝ))) (by
        intro l hl
        have hc := mul_le_mul_of_nonneg_left (hlag l hl) hp.le
        have hc' : p*(l i:ℝ) ≤ p*(m:ℝ)/w := by simpa only [mul_div_assoc] using hc
        simpa only [pow_two] using mul_le_mul_of_nonneg_right hc'
          (mul_nonneg hp.le (Nat.cast_nonneg (l i))))
    rw [joint_scale d m m 0 le_rfl z hz.le] at hpt
    calc
      _ ≤ (p*(m:ℝ)/w)*jointExpect d m m 0 z (fun l => p*(l i:ℝ)) := hpt
      _ ≤ (p*(m:ℝ)/w)*(3/2) := mul_le_mul_of_nonneg_left hfirst (by positivity)
      _ = _ := by ring
  have he : (fun l : ℕ → ℕ => (B*(l i:ℝ))^2) =
      (fun l => (B/p)^2*(p*(l i:ℝ))^2) := by
    funext l
    field_simp [hp.ne'] <;> ring
  have hnorm : Real.sqrt (jointExpect d m m 0 z (fun l => (B*(l i:ℝ))^2)) =
      B/p*Real.sqrt (jointExpect d m m 0 z (fun l => (p*(l i:ℝ))^2)) := by
    rw [he, joint_scale d m m 0 le_rfl z hz.le, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (div_nonneg hB hp.le)]
  have hcap : Real.sqrt (jointExpect d m m 0 z (fun l => (B*(l i:ℝ))^2)) ≤ B*(m:ℝ)/w := by
    have hc : 0 ≤ B*(m:ℝ)/w := by positivity
    have h := joint_mono_cap d m m 0 le_rfl z hz.le
      (fun l => (B*(l i:ℝ))^2) (fun _ => (B*(m:ℝ)/w)^2) (by
        intro l hl
        have hh := mul_le_mul_of_nonneg_left (hlag l hl) hB
        exact pow_le_pow_left₀ (mul_nonneg hB (Nat.cast_nonneg _))
          (by simpa only [mul_div_assoc] using hh) 2)
    rw [joint_const d m m 0 le_rfl z hz.le] at h
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hc)
  change Real.sqrt (jointExpect d m m 0 z (fun l => (B*(l i:ℝ))^2)) ≤
    min (B/p*Real.sqrt 3) (min (B/p*Real.sqrt ((3/2)*p*(m:ℝ)/w)) (B*(m:ℝ)/w))
  exact le_min (hnorm.le.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsecond)
      (div_nonneg hB hp.le)))
    (le_min (hnorm.le.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcap2)
      (div_nonneg hB hp.le))) hcap)

def tailLoss (h t : ℕ) (z : ℝ) (l : ℕ → ℕ) : ℝ :=
  ∑ j ∈ range t, scoreCoeff z (h+j)*(l (h+j):ℝ)

def tailNorm (m h t : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ range t, layerNorm m z (h+j)

lemma literal_loss_split (h t : ℕ) (z : ℝ) (l : ℕ → ℕ) :
    meanLoss (h+t) z l = meanLoss h z l+tailLoss h t z l := by
  unfold meanLoss tailLoss scoreCoeff
  rw [Finset.sum_range_add]

theorem literal_tail_norm (m h t : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    Real.sqrt (jointExpect (h+t) m m 0 z (fun l => (tailLoss h t z l)^2)) ≤
      tailNorm m h t z := by
  let f := fun j l => scoreCoeff z (h+j)*(l (h+j):ℝ)
  have hL := joint_minkowski_finset (range t) (h+t) m m 0 le_rfl z hz.le f
  refine hL.trans ?_
  unfold tailNorm
  apply Finset.sum_le_sum
  intro j hj
  have hjt := mem_range.mp hj
  exact literal_layer_norm (h+t) m (h+j) (by omega) z hz hz1

private theorem joint_norm_add (d m : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (f g : (ℕ → ℕ) → ℝ) :
    Real.sqrt (jointExpect d m m 0 z (fun l => (f l+g l)^2)) ≤
      Real.sqrt (jointExpect d m m 0 z (fun l => (f l)^2))+
      Real.sqrt (jointExpect d m m 0 z (fun l => (g l)^2)) := by
  have h := joint_minkowski_finset (range 2) d m m 0 le_rfl z hz
    (fun i l => if i=0 then f l else g l)
  simpa [Finset.sum_range_succ] using h

/-- The sole probabilistic budget needed by the signed reference-polar
ledger: the full positive-part L2 norm. The first positive moment and
the adverse polar quadratic then follow for free under the actual law. -/
theorem full_signed_of_fine (m h t : ℕ) (z s F : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hs : 0 ≤ s)
    (hf : jointExpect (h+t) m m 0 z (fun l => (max 0 (meanLoss h z l-s))^2) ≤ F) :
    let L := Real.sqrt F+tailNorm m h t z
    jointExpect (h+t) m m 0 z (fun l => max 0 (meanLoss (h+t) z l-s)) ≤ L ∧
    jointExpect (h+t) m m 0 z (fun l =>
      max 0 (meanLoss (h+t) z l*(meanLoss (h+t) z l-2*s))) ≤ L^2 := by
  let d := h+t
  let X := fun l => max 0 (meanLoss h z l-s)
  let Y := tailLoss h t z
  let Z := fun l => max 0 (meanLoss d z l-s)
  let L := Real.sqrt F+tailNorm m h t z
  have hY : ∀ l, 0 ≤ Y l := by
    intro l
    unfold Y tailLoss
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (score_nonneg z hz hz1 _)
      (Nat.cast_nonneg _))
  have hpoint : ∀ l, Z l ≤ X l+Y l := by
    intro l
    change max 0 (meanLoss (h+t) z l-s) ≤ X l+Y l
    rw [literal_loss_split]
    apply max_le
    · exact add_nonneg (le_max_left _ _) (hY l)
    · dsimp [X,Y]
      have hh := le_max_right (0:ℝ) (meanLoss h z l-s)
      linarith only [hh]
  have hZ2 := joint_mono d m m 0 le_rfl z hz.le
    (fun l => (Z l)^2) (fun l => (X l+Y l)^2)
    (fun l => pow_le_pow_left₀ (le_max_left _ _) (hpoint l) 2)
  have hn : Real.sqrt (jointExpect d m m 0 z (fun l => (Z l)^2)) ≤ L :=
    (Real.sqrt_le_sqrt hZ2).trans ((joint_norm_add d m z hz.le X Y).trans
      (add_le_add (Real.sqrt_le_sqrt hf) (literal_tail_norm m h t z hz hz1)))
  have hZnonneg := joint_nonneg_all d m m 0 le_rfl z hz.le (fun l => (Z l)^2)
    (fun l => sq_nonneg _)
  have hZsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
  rw [Real.sq_sqrt hZnonneg] at hZsq
  constructor
  · exact (joint_expect_le_sqrt_sq d m m 0 le_rfl z hz.le Z).trans hn
  · exact (joint_mono d m m 0 le_rfl z hz.le _ _
      (fun l => adverse_le_positive_sq _ s
        (ActualSignedArc128.meanLoss_nonneg d z hz hz1 l) hs)).trans hZsq

/-- Source payoff for every actual m≤U and every depth, with the finite
comparison moments computed from the deterministic outward ratios. -/
theorem actual_signed_capped (m h t U : ℕ) (z s : ℝ)
    (D : ℕ → ℕ) (r : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (hm : m ≤ U) (hz : 0 < z) (hz1 : z ≤ 1) (hs : 0 ≤ s)
    (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1)
    (hratio : ∀ i j, rho (levelTilt j (levelTilt i z)) ≤ r i j)
    (hC : ∀ i, 0 ≤ C i) (hCoeff : ∀ i < h, scoreCoeff z i ≤ C i) :
    let T := fun i => surv (D i+1) (r i)
    let L := Real.sqrt (rewardVar h U T C+(max 0 (rewardMean h U T C-s))^2)+tailNorm m h t z
    jointExpect (h+t) m m 0 z (fun l => max 0 (meanLoss (h+t) z l-s)) ≤ L ∧
    jointExpect (h+t) m m 0 z (fun l =>
      max 0 (meanLoss (h+t) z l*(meanLoss (h+t) z l-2*s))) ≤ L^2 :=
  full_signed_of_fine m h t z s _ hz hz1 hs
    (literal_fine_square h t m U z s D r C hm hz hz1 hr hratio hC hCoeff)

/-- Unbounded row endpoint: no U, no supplied stochastic moment, and
no first-part budget. Only deterministic survival ratios, coefficient
bounds and positivity of geometric denominators. -/
theorem actual_signed_unbounded (m h t : ℕ) (z s : ℝ)
    (D : ℕ → ℕ) (r : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hs : 0 ≤ s)
    (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1)
    (hratio : ∀ i j, rho (levelTilt j (levelTilt i z)) ≤ r i j)
    (hC : ∀ i, 0 ≤ C i) (hCoeff : ∀ i < h, scoreCoeff z i ≤ C i)
    (hg : ∀ i < h, surv (D i+1) (r i) (2^D i) < 1) :
    let M := fun i => completedMean (D i) (D i+1) (r i)
    let V := fun i => completedVar (D i) (D i+1) (r i)
    let L := Real.sqrt (varBound h C V+(max 0 (meanBound h C M-s))^2)+tailNorm m h t z
    jointExpect (h+t) m m 0 z (fun l => max 0 (meanLoss (h+t) z l-s)) ≤ L ∧
    jointExpect (h+t) m m 0 z (fun l =>
      max 0 (meanLoss (h+t) z l*(meanLoss (h+t) z l-2*s))) ≤ L^2 := by
  let T := fun i => surv (D i+1) (r i)
  let M := fun i => completedMean (D i) (D i+1) (r i)
  let V := fun i => completedVar (D i) (D i+1) (r i)
  have hM : ∀ i < h, ∀ K, capMean (T i) K ≤ M i := by
    intro i hi K
    exact (cap_le_completed (D i) (D i+1) K (r i) le_rfl (hr i) (hg i hi)).1
  have hV : ∀ i < h, ∀ K, capVar (T i) K ≤ V i := by
    intro i hi K
    exact (cap_le_completed (D i) (D i+1) K (r i) le_rfl (hr i) (hg i hi)).2
  obtain ⟨hm,hv⟩ := reward_le_bounds h m T C M V hC hM hV
  have hf := literal_fine_square h t m m z s D r C le_rfl hz hz1 hr hratio hC hCoeff
  have hf' := hf.trans (add_le_add hv (positive_sq_monotone s hm))
  exact full_signed_of_fine m h t z s _ hz hz1 hs hf'

end
#print axioms joint_prefix_pay
#print axioms literal_layer_norm
#print axioms actual_signed_capped
#print axioms actual_signed_unbounded
end Swarm.BBFM7.MultiBitMoments
