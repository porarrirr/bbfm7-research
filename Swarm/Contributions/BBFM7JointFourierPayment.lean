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

/-- Deterministic split budget from #292, for the actual full joint
mean deficit, rather than an assumed phase moment. -/
def splitMeanBudget (d m q : ℕ) (lambda : ℝ) : ℝ :=
  (q:ℝ)*SmallTilt.prob (Real.exp (-lambda))+
    (7/4)*(∑ i ∈ range d, (2:ℝ)^i)+(53/4)/lambda+
    4*(m:ℝ)*Real.exp (-lambda*(2:ℝ)^d)

def splitVarianceBudget (d m q : ℕ) (lambda : ℝ) : ℝ :=
  (q:ℝ)/4+6*(∑ i ∈ range d, ((2:ℝ)^i)^2)+
    8*(m:ℝ)*(2:ℝ)^d*Real.exp (-lambda*(2:ℝ)^d)

def reserveBad (n : ℕ) (z V : ℝ) (w : ℕ → ℝ) (l : ℕ → ℕ) : Prop :=
  V/8 ≤ 2*∑ i ∈ range n, w i^2*
    JointMoments.AggregateLoss.prob (levelTilt i z)*(l i:ℝ)

/-- Source-specific averaging endpoint for the #143 low arc. The
stochastic phase, variance and bad-path payments are all conclusions
of the literal path law; only deterministic split/cutoff conditions
and the pointwise Fourier bounds remain as premises. -/
theorem actual_split_fourier_payment (d h m b q : ℕ) (hb : b ≤ m)
    (lambda : ℝ) (hl : 0 < lambda)
    (hcut : Real.exp (-lambda*(2:ℝ)^d) ≤ 1/4)
    (w : ℕ → ℝ) (hS : 0 < ∑ i ∈ range (d+h), w i^2)
    (V theta D U T K : ℝ) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (hT : 0 ≤ T) (hK : 0 ≤ K)
    (err : (ℕ → ℕ) → ℝ)
    (hgood : ∀ l, Admissible (d+h) m m b l →
      ¬ reserveBad (d+h) (Real.exp (-lambda)) V w l →
      |err l| ≤ D*(U+(|theta*meanDeficit (d+h) q (Real.exp (-lambda)) l|+T)^2/2+
        |theta^2*varianceDisplacement (d+h) q (Real.exp (-lambda)) l|/2))
    (hbad : ∀ l, Admissible (d+h) m m b l →
      reserveBad (d+h) (Real.exp (-lambda)) V w l → |err l| ≤ K) :
    |jointExpect (d+h) m m b (Real.exp (-lambda)) err| ≤
      D*(U+(|theta|*splitMeanBudget d m q lambda+T)^2/2+
        theta^2*splitVarianceBudget d m q lambda/2)+
      K*(3*Real.exp (-V/(32*(∑ i ∈ range (d+h), w i^2)))) := by
  classical
  let z := Real.exp (-lambda)
  let M := splitMeanBudget d m q lambda
  let B := splitVarianceBudget d m q lambda
  have hz : 0 < z := Real.exp_pos _
  have hhi : z ≤ 1 := by
    dsimp [z]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hM : 0 ≤ M := by
    dsimp [M,splitMeanBudget]
    exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (Nat.cast_nonneg q) (SmallTilt.prob_nonneg _ hz.le))
      (by positivity)) (by positivity)) (by positivity)
  have hm := actual_split_mean d h m b q lambda hl hcut
  change jointExpect (d+h) m m b z (fun l => (meanDeficit (d+h) q z l)^2) ≤ M^2 at hm
  have hv := actual_split_variance d h m b q lambda hl hcut
  change jointExpect (d+h) m m b z (fun l => |varianceDisplacement (d+h) q z l|) ≤ B at hv
  have hp : jointExpect (d+h) m m b z (fun l => (theta*meanDeficit (d+h) q z l)^2) ≤
      (|theta|*M)^2 := by
    have he : (fun l => (theta*meanDeficit (d+h) q z l)^2) =
        (fun l => theta^2*(meanDeficit (d+h) q z l)^2) := by
      funext l
      ring
    rw [he,joint_scale (d+h) m m b le_rfl z hz.le,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg theta)
  have hv' : jointExpect (d+h) m m b z (fun l => |theta^2*varianceDisplacement (d+h) q z l|) ≤
      theta^2*B := by
    have he : (fun l => |theta^2*varianceDisplacement (d+h) q z l|) =
        (fun l => theta^2*|varianceDisplacement (d+h) q z l|) := by
      funext l
      rw [abs_mul,abs_of_nonneg (sq_nonneg theta)]
    rw [he,joint_scale (d+h) m m b le_rfl z hz.le]
    exact mul_le_mul_of_nonneg_left hv (sq_nonneg theta)
  have hprob := JointMoments.AggregateLoss.actual_retained_bad_probability
    (d+h) m b z V hz hhi w hS
  have hpay := joint_fourier_error_payment (d+h) m m b le_rfl hb z hz.le err
    (fun l => theta*meanDeficit (d+h) q z l)
    (fun l => theta^2*varianceDisplacement (d+h) q z l)
    (reserveBad (d+h) z V w) D U T (|theta|*M) (theta^2*B) K
    (3*Real.exp (-V/(32*(∑ i ∈ range (d+h), w i^2))))
    hD hU hT (mul_nonneg (abs_nonneg theta) hM) hK hp hv' (by
      simpa only [reserveBad] using hprob) hgood hbad
  exact hpay

#print axioms actual_split_fourier_payment

#print axioms joint_mono_admissible
#print axioms joint_fourier_error_payment

end
end JointDisplacement
end Swarm.BBFM7.SourcePathKernel
