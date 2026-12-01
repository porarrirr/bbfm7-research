import Swarm.Contributions.BBFM7JointDisplacement

/-! Integrate pointwise retained-product error over the actual finite
path law, paying a single bad-event probability. No independence. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.SourcePathKernel
open JointMoments
open JointMoments.AggregateLoss
  (jointExpect consLag joint_mono joint_const joint_linear joint_add joint_scale)
namespace JointDisplacement
noncomputable section

/-- The actual conditional transition has support in this interval,
including the literal positive-core root cutoff. -/
lemma conditional_mono_interval (m a b : ℕ) (ha : a ≤ m) (hb : b ≤ a)
    (z : ℝ) (hz : 0 ≤ z) (f g : ℕ → ℝ)
    (h : ∀ l, m-a ≤ l → l ≤ m-b → f l ≤ g l) :
    conditional m a b z f ≤ conditional m a b z g := by
  unfold conditional
  apply div_le_div_of_nonneg_right _ (normalizer_pos m a b ha z hz).le
  unfold weighted
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (h (m-a+i) (by omega) (by omega))
    (excessWeight_nonneg m a b z hz i)

def Admissible : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → Prop
  | 0, _, _, _, _ => True
  | d+1, m, a, b, l =>
      m-a ≤ l 0 ∧ l 0 ≤ m-b ∧
        Admissible d (m/2) ((m-l 0)/2) 0 (fun i => l (i+1))

/-- A pointwise bound need hold only on actual supported paths, not on
arbitrary functions from natural numbers to natural numbers. -/
theorem joint_mono_admissible (d m a b : ℕ) (ha : a ≤ m) (hb : b ≤ a)
    (z : ℝ) (hz : 0 ≤ z) (f g : (ℕ → ℕ) → ℝ)
    (h : ∀ l, Admissible d m a b l → f l ≤ g l) :
    jointExpect d m a b z f ≤ jointExpect d m a b z g := by
  induction d generalizing m a b z f g with
  | zero => exact h _ trivial
  | succ d ih =>
    simp only [jointExpect]
    apply conditional_mono_interval m a b ha hb z hz
    intro l hl hr
    apply ih (m/2) ((m-l)/2) 0 (by omega) (Nat.zero_le _) (z^2) (sq_nonneg z)
    intro t ht
    exact h (consLag l t) ⟨hl,hr,ht⟩

lemma joint_abs_bound (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f : (ℕ → ℕ) → ℝ) :
    |jointExpect d m a b z f| ≤ jointExpect d m a b z (fun l => |f l|) := by
  have hlo := joint_mono d m a b ha z hz (fun l => (-1)*|f l|) f
    (fun l => by linarith [neg_abs_le (f l)])
  rw [joint_scale d m a b ha z hz] at hlo
  have hhi := joint_mono d m a b ha z hz f (fun l => |f l|)
    (fun l => le_abs_self (f l))
  exact abs_le.mpr ⟨by linarith only [hlo], hhi⟩

/-- The common retained-two damping D multiplies the WHOLE quadratic
budget, including the phase/cubic cross term. Only the bad probability
is paid separately. Phase and variance may depend on every lag. -/
theorem joint_fourier_error_payment (d m a b : ℕ) (ha : a ≤ m) (hb : b ≤ a)
    (z : ℝ) (hz : 0 ≤ z)
    (err phase vdiff : (ℕ → ℕ) → ℝ)
    (bad : (ℕ → ℕ) → Prop) [DecidablePred bad]
    (D U T A B K P : ℝ)
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hT : 0 ≤ T) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hp : jointExpect d m a b z (fun l => (phase l)^2) ≤ A^2)
    (hv : jointExpect d m a b z (fun l => |vdiff l|) ≤ B)
    (hprob : jointExpect d m a b z (fun l => if bad l then 1 else 0) ≤ P)
    (hgood : ∀ l, Admissible d m a b l → ¬ bad l →
      |err l| ≤ D*(U+(|phase l|+T)^2/2+|vdiff l|/2))
    (hbad : ∀ l, Admissible d m a b l → bad l → |err l| ≤ K) :
    |jointExpect d m a b z err| ≤ D*(U+(A+T)^2/2+B/2)+K*P := by
  have hp' : jointExpect d m a b z (fun l => |phase l|^2) ≤ A^2 := by
    simpa only [sq_abs] using hp
  have ht : jointExpect d m a b z (fun _ => T^2) ≤ T^2 := by
    rw [joint_const d m a b ha z hz]
  have hphase := joint_square_add d m a b ha z hz
    (fun l => |phase l|) (fun _ => T) A T hA hT hp' ht
  let e : (ℕ → ℕ) → ℝ := fun l =>
    D*(U+(|phase l|+T)^2/2+|vdiff l|/2)+K*(if bad l then 1 else 0)
  have hpoint : ∀ l, Admissible d m a b l → |err l| ≤ e l := by
    intro l hl
    by_cases h : bad l
    · have hh := hbad l hl h
      have hn : 0 ≤ D*(U+(|phase l|+T)^2/2+|vdiff l|/2) :=
        mul_nonneg hD (add_nonneg (add_nonneg hU (by positivity)) (by positivity))
      dsimp [e]
      rw [if_pos h,mul_one]
      linarith only [hh,hn]
    · simpa only [e,if_neg h,mul_zero,add_zero] using hgood l hl h
  have hj := joint_mono_admissible d m a b ha hb z hz _ _ hpoint
  have he : e = (fun l => D*((1/2)*(|phase l|+T)^2+(1/2)*|vdiff l|+U)+
      K*(if bad l then 1 else 0)) := by
    funext l
    dsimp [e]
    ring
  rw [he, joint_add d m a b ha z hz, joint_scale d m a b ha z hz D,
    joint_scale d m a b ha z hz K, joint_linear d m a b ha z hz] at hj
  have hs : (1/2)*jointExpect d m a b z (fun l => (|phase l|+T)^2)+
      (1/2)*jointExpect d m a b z (fun l => |vdiff l|)+U ≤
      U+(A+T)^2/2+B/2 := by linarith only [hphase,hv]
  exact (joint_abs_bound d m a b ha z hz err).trans
    (hj.trans (add_le_add (mul_le_mul_of_nonneg_left hs hD)
      (mul_le_mul_of_nonneg_left hprob hK)))

#print axioms joint_mono_admissible
#print axioms joint_fourier_error_payment

end
end JointDisplacement
end Swarm.BBFM7.SourcePathKernel
