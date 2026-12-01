import Swarm.Contributions.BBFM7AggregateLoss
import Swarm.Contributions.BBFM7AllTiltDisplacement

/-! Joint displacement bridge for the outer saddle (#143, #263).
The actual joint law is #240; the marginal budgets are #292.
All estimates below are finite, with no independence assumption. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.SourcePathKernel
open JointMoments SmallTilt
namespace JointDisplacement
open JointMoments.AggregateLoss (jointExpect joint_mono joint_const joint_linear
  joint_add joint_scale joint_sum joint_marginal)

noncomputable section

variable (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)

lemma joint_square_nonneg (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f : (ℕ → ℕ) → ℝ) :
    0 ≤ jointExpect d m a b z (fun l => (f l)^2) := by
  have h := joint_mono d m a b ha z hz (fun _ => 0)
    (fun l => (f l)^2) (fun l => sq_nonneg (f l))
  rw [joint_const d m a b ha z hz] at h
  exact h

/-- Finite Cauchy-Schwarz for the actual recursively normalized law,
including a vanishing second moment. -/
theorem joint_cauchy (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f g : (ℕ → ℕ) → ℝ) :
    (jointExpect d m a b z (fun l => f l*g l))^2 ≤
      jointExpect d m a b z (fun l => (f l)^2) *
        jointExpect d m a b z (fun l => (g l)^2) := by
  let E := jointExpect d m a b z
  let F := E (fun l => (f l)^2)
  let G := E (fun l => (g l)^2)
  let C := E (fun l => f l*g l)
  have hG : 0 ≤ G := joint_square_nonneg d m a b ha z hz g
  have hpoly (t : ℝ) : 0 ≤ F-2*t*C+t^2*G := by
    have h := joint_square_nonneg d m a b ha z hz (fun l => f l-t*g l)
    have he : (fun l => (f l-t*g l)^2) =
        (fun l => (1*(f l)^2+(-2*t)*(f l*g l)+0)+t^2*(g l)^2) := by
      funext l
      ring
    rw [he, joint_add d m a b ha z hz,
      joint_linear d m a b ha z hz, joint_scale d m a b ha z hz] at h
    change 0 ≤ 1*F+(-2*t)*C+0+t^2*G at h
    linarith only [h]
  change C^2 ≤ F*G
  by_cases hp : 0 < G
  · have hh := mul_nonneg (hpoly (C/G)) hp.le
    have he : (F-2*(C/G)*C+(C/G)^2*G)*G = F*G-C^2 := by
      field_simp [ne_of_gt hp]
      ring
    rw [he] at hh
    nlinarith only [hh]
  · have hzero : G = 0 := le_antisymm (le_of_not_gt hp) hG
    rw [hzero, mul_zero]
    by_cases hc : C = 0
    · simp [hc]
    · have hh := hpoly ((F+1)/(2*C))
      rw [hzero, mul_zero, add_zero] at hh
      have he : F-2*((F+1)/(2*C))*C = -1 := by
        field_simp [hc]
        ring
      rw [he] at hh
      norm_num at hh

theorem joint_square_add (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f g : (ℕ → ℕ) → ℝ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : jointExpect d m a b z (fun l => (f l)^2) ≤ A^2)
    (hg : jointExpect d m a b z (fun l => (g l)^2) ≤ B^2) :
    jointExpect d m a b z (fun l => (f l+g l)^2) ≤ (A+B)^2 := by
  let E := jointExpect d m a b z
  let F := E (fun l => (f l)^2)
  let G := E (fun l => (g l)^2)
  let C := E (fun l => f l*g l)
  change F ≤ A^2 at hf
  change G ≤ B^2 at hg
  have hG : 0 ≤ G := joint_square_nonneg d m a b ha z hz g
  have hCS : C^2 ≤ F*G := joint_cauchy d m a b ha z hz f g
  have hm : F*G ≤ A^2*B^2 := mul_le_mul hf hg hG (sq_nonneg A)
  have hc : C ≤ A*B := by
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn)
      (show 0 < C+A*B by linarith [mul_nonneg hA hB])
    nlinarith only [hp,hCS,hm]
  have he : (fun l => (f l+g l)^2) =
      (fun l => (1*(f l)^2+2*(f l*g l)+0)+(g l)^2) := by
    funext l
    ring
  rw [he, joint_add d m a b ha z hz, joint_linear d m a b ha z hz]
  change 1*F+2*C+0+G ≤ (A+B)^2
  nlinarith only [hf,hg,hc]

/-- Arbitrary finite sum, with a deterministic offset. -/
theorem joint_square_sum (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (s : Finset ℕ)
    (f : ℕ → (ℕ → ℕ) → ℝ) (M : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hM : ∀ i ∈ s, 0 ≤ M i)
    (hf : ∀ i ∈ s, jointExpect d m a b z (fun l => (f i l)^2) ≤ (M i)^2) :
    jointExpect d m a b z (fun l => (c+∑ i ∈ s, f i l)^2) ≤
      (c+∑ i ∈ s, M i)^2 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,add_zero]
    rw [joint_const d m a b ha z hz]
  | @insert i s hi ih =>
    have ht := ih (fun j hj => hM j (Finset.mem_insert_of_mem hj))
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hs : 0 ≤ c+∑ j ∈ s, M j :=
      add_nonneg hc (Finset.sum_nonneg (fun j hj => hM j (Finset.mem_insert_of_mem hj)))
    have hh := joint_square_add d m a b ha z hz (f i)
      (fun l => c+∑ j ∈ s, f j l) (M i) (c+∑ j ∈ s, M j)
      (hM i (Finset.mem_insert_self i s)) hs
      (hf i (Finset.mem_insert_self i s)) ht
    simp only [Finset.sum_insert hi]
    simpa only [add_assoc,add_comm,add_left_comm] using hh

/-- The literal marginal square norm for one level of the joint law. -/
def marginalNorm (i m b : ℕ) (z : ℝ) : ℝ :=
  Real.sqrt (pathExpect i m m b z
    (fun l => (SmallTilt.prob (levelTilt i z)*(l:ℝ))^2))

lemma marginalNorm_sq (d i m b : ℕ) (hi : i < d) (z : ℝ) (hz : 0 ≤ z) :
    jointExpect d m m b z (fun l => (SmallTilt.prob (levelTilt i z)*(l i:ℝ))^2) =
      (marginalNorm i m b z)^2 := by
  have hn := joint_square_nonneg d m m b le_rfl z hz
    (fun l => SmallTilt.prob (levelTilt i z)*(l i:ℝ))
  rw [joint_marginal d i m m b hi le_rfl z hz
    (fun l => (SmallTilt.prob (levelTilt i z)*(l:ℝ))^2)] at hn ⊢
  exact (Real.sq_sqrt hn).symm

/-- Weighted lag sum on the actual path law. In particular the weights
2*w_i bound the exact nonnegative replacement mean deficit. -/
theorem actual_weighted_square (d m b : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (u : ℕ → ℝ) (hu : ∀ i ∈ range d, 0 ≤ u i) (c : ℝ) (hc : 0 ≤ c) :
    jointExpect d m m b z
      (fun l => (c+∑ i ∈ range d, u i*(SmallTilt.prob (levelTilt i z)*(l i:ℝ)))^2)
        ≤ (c+∑ i ∈ range d, u i*marginalNorm i m b z)^2 := by
  apply joint_square_sum d m m b le_rfl z hz (range d)
    (fun i l => u i*(SmallTilt.prob (levelTilt i z)*(l i:ℝ)))
    (fun i => u i*marginalNorm i m b z) c hc
  · intro i hi
    exact mul_nonneg (hu i hi) (Real.sqrt_nonneg _)
  · intro i hi
    have he : (fun l : ℕ → ℕ => (u i*(SmallTilt.prob (levelTilt i z)*(l i:ℝ)))^2) =
        (fun l : ℕ → ℕ => (u i)^2*(SmallTilt.prob (levelTilt i z)*(l i:ℝ))^2) := by
      funext l
      ring
    rw [he, joint_scale d m m b le_rfl z hz,
      marginalNorm_sq d i m b (Finset.mem_range.mp hi) z hz]
    rw [mul_pow]

/-- Exact reference minus conditional mean, after q root unit deletions. -/
def meanDeficit (d q : ℕ) (z : ℝ) (l : ℕ → ℕ) : ℝ :=
  (q:ℝ)*SmallTilt.prob z +
    ∑ i ∈ range d, 2*(2:ℝ)^i*
      (SmallTilt.prob (levelTilt i z)-SmallTilt.prob ((levelTilt i z)^2))*(l i:ℝ)

/-- The actual signed variance displacement (conditional minus reference). -/
def Q (z : ℝ) : ℝ := SmallTilt.prob z*(1-SmallTilt.prob z)

def varianceDisplacement (d q : ℕ) (z : ℝ) (l : ℕ → ℕ) : ℝ :=
  (∑ i ∈ range d, ((2:ℝ)^i)^2*(4*Q ((levelTilt i z)^2)-2*Q (levelTilt i z))*(l i:ℝ))
    -(q:ℝ)*Q z

theorem actual_mean_deficit_square (d m b q : ℕ) (z : ℝ)
    (hz : 0 < z) (hhi : z ≤ 1) :
    jointExpect d m m b z (fun l => (meanDeficit d q z l)^2) ≤
      ((q:ℝ)*SmallTilt.prob z+∑ i ∈ range d, 2*(2:ℝ)^i*marginalNorm i m b z)^2 := by
  let c := (q:ℝ)*SmallTilt.prob z
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg q) (SmallTilt.prob_nonneg z hz.le)
  have h := actual_weighted_square d m b z hz.le (fun i => 2*(2:ℝ)^i)
    (fun _ _ => by positivity) c hc
  apply le_trans (joint_mono d m m b le_rfl z hz.le _ _ ?_) h
  intro l
  have hp (i : ℕ) : 0 < levelTilt i z ∧ levelTilt i z ≤ 1 :=
    AllTiltDisplacement.tilt_all i z hz hhi
  have hl : 0 ≤ meanDeficit d q z l := by
    unfold meanDeficit
    apply add_nonneg hc
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr (AllTiltDisplacement.prob_child_le _ (hp i).1 (hp i).2)))
      (Nat.cast_nonneg _)
  have hb : meanDeficit d q z l ≤
      c+∑ i ∈ range d, 2*(2:ℝ)^i*(SmallTilt.prob (levelTilt i z)*(l i:ℝ)) := by
    unfold meanDeficit
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro i _
    have h' := mul_le_mul_of_nonneg_right
      (sub_le_self (SmallTilt.prob (levelTilt i z))
        (SmallTilt.prob_nonneg ((levelTilt i z)^2) (sq_nonneg (levelTilt i z))))
      (Nat.cast_nonneg (l i))
    have h'' := mul_le_mul_of_nonneg_left h' (show 0 ≤ 2*(2:ℝ)^i by positivity)
    simpa only [mul_assoc] using h''
  nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (add_nonneg hl (hl.trans hb))]

lemma Q_bounds (z : ℝ) (hz : 0 < z) (hhi : z ≤ 1) :
    0 ≤ Q z ∧ Q z ≤ SmallTilt.prob z ∧ Q z ≤ 1/4 := by
  have hp := SmallTilt.prob_nonneg z hz.le
  have hh := AllTiltDisplacement.prob_half z hz hhi
  unfold Q
  exact ⟨mul_nonneg hp (by linarith), by nlinarith [sq_nonneg (SmallTilt.prob z)],
    by nlinarith [sq_nonneg (SmallTilt.prob z-1/2)]⟩

lemma variance_coeff_bound (z : ℝ) (hz : 0 < z) (hhi : z ≤ 1) :
    |4*Q (z^2)-2*Q z| ≤ 4*SmallTilt.prob z := by
  have hp := SmallTilt.prob_nonneg z hz.le
  have hq := Q_bounds z hz hhi
  have hsq : z^2 ≤ 1 := by nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hhi)]
  have hq' := Q_bounds (z^2) (sq_pos_of_pos hz) hsq
  have hchild := AllTiltDisplacement.prob_child_le z hz hhi
  exact abs_le.mpr ⟨by linarith [hq.1,hq.2.1,hq'.1],
    by linarith [hq.1,hq'.2.1,hchild]⟩

theorem actual_variance_displacement_abs (d m b q : ℕ) (z : ℝ)
    (hz : 0 < z) (hhi : z ≤ 1) :
    jointExpect d m m b z (fun l => |varianceDisplacement d q z l|) ≤
      (q:ℝ)/4+∑ i ∈ range d, 4*((2:ℝ)^i)^2*
        pathExpect i m m b z (fun l => SmallTilt.prob (levelTilt i z)*(l:ℝ)) := by
  let f : ℕ → (ℕ → ℕ) → ℝ := fun i l =>
    4*((2:ℝ)^i)^2*(SmallTilt.prob (levelTilt i z)*(l i:ℝ))
  have hp (i : ℕ) := AllTiltDisplacement.tilt_all i z hz hhi
  have hpt (l : ℕ → ℕ) : |varianceDisplacement d q z l| ≤
      (q:ℝ)/4+∑ i ∈ range d, f i l := by
    unfold varianceDisplacement
    have hsum : |∑ i ∈ range d, ((2:ℝ)^i)^2*
        (4*Q ((levelTilt i z)^2)-2*Q (levelTilt i z))*(l i:ℝ)| ≤
        ∑ i ∈ range d, f i l := by
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      apply Finset.sum_le_sum
      intro i _
      have hw : |((2:ℝ)^i)^2| = ((2:ℝ)^i)^2 := abs_of_nonneg (sq_nonneg ((2:ℝ)^i))
      have hx : |(l i:ℝ)| = (l i:ℝ) := abs_of_nonneg (Nat.cast_nonneg (l i))
      rw [abs_mul,abs_mul,hw,hx]
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (variance_coeff_bound _ (hp i).1 (hp i).2)
          (sq_nonneg ((2:ℝ)^i))) (Nat.cast_nonneg (l i))
      dsimp [f]
      convert h using 1
      ring
    have hq := Q_bounds z hz hhi
    have hd : |(q:ℝ)*Q z| ≤ (q:ℝ)/4 := by
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg q) hq.1)]
      have hq4 : (q:ℝ)*(1/4) = (q:ℝ)/4 := by ring
      rw [← hq4]
      exact mul_le_mul_of_nonneg_left hq.2.2 (Nat.cast_nonneg q)
    calc
      _ ≤ |∑ i ∈ range d, ((2:ℝ)^i)^2*
          (4*Q ((levelTilt i z)^2)-2*Q (levelTilt i z))*(l i:ℝ)|+|(q:ℝ)*Q z| :=
        by
          simpa only [sub_eq_add_neg, abs_neg] using
            (abs_add_le (∑ i ∈ range d, ((2:ℝ)^i)^2*
              (4*Q ((levelTilt i z)^2)-2*Q (levelTilt i z))*(l i:ℝ)) (-((q:ℝ)*Q z)))
      _ ≤ _ := by linarith
  have h := joint_mono d m m b le_rfl z hz.le _ _ hpt
  rw [joint_add d m m b le_rfl z hz.le, joint_const d m m b le_rfl z hz.le,
    joint_sum d m m b le_rfl z hz.le] at h
  apply h.trans
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i hi
  dsimp [f]
  rw [joint_scale d m m b le_rfl z hz.le,
    joint_marginal d i m m b (Finset.mem_range.mp hi) le_rfl z hz.le
      (fun l => SmallTilt.prob (levelTilt i z)*(l:ℝ))]

/- The split is the actual finite low/high dyadic stride partition.
The following endpoint combines the verified #292 bounds rather than
postulating a joint moment. -/
theorem actual_split_mean (d h m b q : ℕ) (lambda : ℝ) (hl : 0 < lambda)
    (hcut : Real.exp (-lambda*(2:ℝ)^d) ≤ 1/4) :
    jointExpect (d+h) m m b (Real.exp (-lambda))
      (fun l => (meanDeficit (d+h) q (Real.exp (-lambda)) l)^2) ≤
    ((q:ℝ)*SmallTilt.prob (Real.exp (-lambda))+
      (7/4)*(∑ i ∈ range d, (2:ℝ)^i)+(53/4)/lambda+
      4*(m:ℝ)*Real.exp (-lambda*(2:ℝ)^d))^2 := by
  have hz := Real.exp_pos (-lambda)
  have hhi : Real.exp (-lambda) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hm := actual_mean_deficit_square (d+h) m b q _ hz hhi
  apply hm.trans
  have hc : 0 ≤ (q:ℝ)*SmallTilt.prob (Real.exp (-lambda)) :=
    mul_nonneg (Nat.cast_nonneg q) (SmallTilt.prob_nonneg _ hz.le)
  have hleft : 0 ≤ (q:ℝ)*SmallTilt.prob (Real.exp (-lambda))+
      ∑ i ∈ range (d+h), 2*(2:ℝ)^i*marginalNorm i m b (Real.exp (-lambda)) :=
    add_nonneg hc (Finset.sum_nonneg (fun i _ =>
      mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
  have hright : 0 ≤ (q:ℝ)*SmallTilt.prob (Real.exp (-lambda))+
      (7/4)*(∑ i ∈ range d, (2:ℝ)^i)+(53/4)/lambda+
      4*(m:ℝ)*Real.exp (-lambda*(2:ℝ)^d) := by
    apply add_nonneg (add_nonneg (add_nonneg hc (by positivity)) (by positivity)) (by positivity)
  have hbound : (q:ℝ)*SmallTilt.prob (Real.exp (-lambda))+
      ∑ i ∈ range (d+h), 2*(2:ℝ)^i*marginalNorm i m b (Real.exp (-lambda)) ≤
      (q:ℝ)*SmallTilt.prob (Real.exp (-lambda))+
      (7/4)*(∑ i ∈ range d, (2:ℝ)^i)+(53/4)/lambda+
      4*(m:ℝ)*Real.exp (-lambda*(2:ℝ)^d) := by
    rw [Finset.sum_range_add]
    have hlow := AllTiltDisplacement.actual_low_mean_budget d m b lambda hl
    have hhigh := AllTiltDisplacement.actual_high_mean_budget d h m b lambda hl hcut
    unfold marginalNorm
    linarith only [hlow,hhigh]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hbound) (add_nonneg hleft hright)]

theorem actual_split_variance (d h m b q : ℕ) (lambda : ℝ) (hl : 0 < lambda)
    (hcut : Real.exp (-lambda*(2:ℝ)^d) ≤ 1/4) :
    jointExpect (d+h) m m b (Real.exp (-lambda))
      (fun l => |varianceDisplacement (d+h) q (Real.exp (-lambda)) l|) ≤
    (q:ℝ)/4+6*(∑ i ∈ range d, ((2:ℝ)^i)^2)+
      8*(m:ℝ)*(2:ℝ)^d*Real.exp (-lambda*(2:ℝ)^d) := by
  have hz := Real.exp_pos (-lambda)
  have hhi : Real.exp (-lambda) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hm := actual_variance_displacement_abs (d+h) m b q _ hz hhi
  apply hm.trans
  rw [Finset.sum_range_add]
  have hlow := AllTiltDisplacement.actual_low_variance_budget d m b _ hz hhi
  have hhigh := AllTiltDisplacement.actual_high_variance_budget d h m b lambda hl hcut
  linarith only [hlow,hhigh]

#print axioms joint_cauchy
#print axioms actual_mean_deficit_square
#print axioms actual_variance_displacement_abs
#print axioms actual_split_mean
#print axioms actual_split_variance

end
end JointDisplacement
end Swarm.BBFM7.SourcePathKernel
