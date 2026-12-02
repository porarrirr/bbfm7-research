import Swarm.Contributions.BBFM7ExactExcessDecoder

/-! Uniform fine-prefix lag tails for the actual source path law.
The finite conditional likelihood ratio gives a one-step survival
recurrence. The shifted geometric envelope is invariant under it.
No infinite path measure or independence of actual lags is used. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.FineLagStationary

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open ExcessDecoder

noncomputable section

def tailTest (n p : ℕ) : ℝ := if n ≤ p then 1 else 0

def fineBound (n : ℕ) : ℝ := (3/4:ℝ)^(n-2)

def qTest (n p : ℕ) : ℝ := (8/15:ℝ)^(n-(p+1)/2)

private lemma pow_base_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    x^n ≤ y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ]
    exact mul_le_mul ih hxy hx (pow_nonneg (hx.trans hxy) n)

private lemma pow_exp_anti (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (a b : ℕ) (hab : a ≤ b) : q^b ≤ q^a := by
  have hp (k : ℕ) : q^k ≤ 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      calc
        _ ≤ 1*q := mul_le_mul_of_nonneg_right ih hq0
        _ ≤ 1 := by simpa only [one_mul] using hq1
  rw [show b = a+(b-a) by omega, pow_add]
  calc
    _ ≤ q^a*1 := mul_le_mul_of_nonneg_left (hp _) (pow_nonneg hq0 _)
    _ = _ := mul_one _

/-- Exact tail of the conditional excess, including arbitrary finite
capacity. The verified shift estimate applies after zero padding. -/
theorem conditional_tail_le (m a : ℕ) (ha : a ≤ m) (z : ℝ)
    (hz : 0 < z) (n : ℕ) :
    conditional m a 0 z (tailTest n) ≤ rho z^(n-(m-a)) := by
  let w := excessWeight m a 0 z
  let h := n-(m-a)
  have hzero (i : ℕ) (hi : a-0+1 ≤ i) : w i = 0 := by
    unfold w excessWeight
    exact ite_eq_right (by omega)
  have hshift := shift_test w (a-0+1) hzero h (fun _ => 1)
  have hnum :
      weighted w (fun i => tailTest n (m-a+i)) (a-0+1) =
      weighted w (shifted h (fun _ => 1)) (a-0+1) := by
    unfold weighted
    apply Finset.sum_congr rfl
    intro i _
    have he : (n ≤ m-a+i) ↔ h ≤ i := by
      dsimp [h]
      omega
    simp only [tailTest, shifted, he]
  unfold conditional
  change weighted w (fun i => tailTest n (m-a+i)) (a-0+1) /
    weighted w (fun _ => 1) (a-0+1) ≤ rho z^h
  rw [hnum, hshift]
  apply (div_le_iff₀ (normalizer_pos m a 0 ha z hz.le)).2
  simpa only [w, weighted, mul_one] using actual_excess_tail m a 0 ha z hz h

theorem child_tail_le (m p : ℕ) (hp : p ≤ m) (z : ℝ) (hz : 0 < z)
    (hr : rho z ≤ 8/15) (n : ℕ) :
    conditional (m/2) ((m-p)/2) 0 z (tailTest n) ≤ qTest n p := by
  have h := conditional_tail_le (m/2) ((m-p)/2) (by omega) z hz n
  have hd : m/2-(m-p)/2 ≤ (p+1)/2 := by omega
  unfold qTest
  exact h.trans ((pow_base_mono (rho_nonneg z) hr _).trans
    (pow_exp_anti (8/15) (by norm_num) (by norm_num) _ _ (by omega)))

/-- Appending one transition to the true marginal law. -/
theorem pathExpect_next (d m a b : ℕ) (z : ℝ) (f : ℕ → ℝ) :
    pathExpect (d+1) m a b z f =
      pathExpect d m a b z (fun p =>
        conditional (levelRow d m/2) ((levelRow d m-p)/2) 0
          ((levelTilt d z)^2) f) := by
  induction d generalizing m a b z with
  | zero => rfl
  | succ d ih =>
    simp only [pathExpect]
    apply congrArg (conditional m a b z)
    funext l
    exact ih (m/2) ((m-l)/2) 0 (z^2)

lemma path_mono_cap (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f g : ℕ → ℝ) (h : ∀ p ≤ levelRow d m, f p ≤ g p) :
    pathExpect d m a b z f ≤ pathExpect d m a b z g := by
  induction d generalizing m a b z with
  | zero => exact conditional_mono m a b ha z hz f g h
  | succ d ih =>
    simp only [pathExpect]
    apply conditional_mono m a b ha z hz
    intro p _
    exact ih (m/2) ((m-p)/2) 0 (by omega) (z^2) (sq_nonneg z) h

lemma path_const (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (C : ℝ) : pathExpect d m a b z (fun _ => C) = C := by
  calc
    _ = jointExpect (d+1) m a b z (fun _ => C) :=
      (joint_marginal (d+1) d m a b (by omega) ha z hz (fun _ => C)).symm
    _ = C := joint_const (d+1) m a b ha z hz C

lemma path_linear (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f g : ℕ → ℝ) (A B C : ℝ) :
    pathExpect d m a b z (fun p => A*f p+B*g p+C) =
      A*pathExpect d m a b z f+B*pathExpect d m a b z g+C := by
  rw [← joint_marginal (d+1) d m a b (by omega) ha z hz
      (fun p => A*f p+B*g p+C)]
  rw [joint_linear (d+1) m a b ha z hz (fun l => f (l d)) (fun l => g (l d)) A B C]
  rw [joint_marginal (d+1) d m a b (by omega) ha z hz f,
    joint_marginal (d+1) d m a b (by omega) ha z hz g]

/-- A geometric excess survives one more unit either via its ratio
or because the integer carry already reaches the new threshold. -/
lemma qTest_rec (n p : ℕ) :
    qTest (n+1) p = (8/15:ℝ)*qTest n p+(1-8/15)*tailTest (2*n+1) p := by
  by_cases h : 2*n+1 ≤ p
  · have h0 : n-(p+1)/2 = 0 := by omega
    have h1 : n+1-(p+1)/2 = 0 := by omega
    norm_num [qTest, tailTest, h, h0, h1]
  · have he : n+1-(p+1)/2 = (n-(p+1)/2)+1 := by omega
    rw [qTest, he, pow_succ]
    simp only [qTest, tailTest, ite_eq_right h, mul_zero, add_zero]
    ring

def stationaryRec : ℕ → ℝ
  | 0 => 1
  | n+1 => (8/15:ℝ)*stationaryRec n+(1-8/15)*fineBound (2*n+1)

lemma fineBound_nonneg (n : ℕ) : 0 ≤ fineBound n := by
  unfold fineBound
  positivity

/-- A scalar exact invariant, valid at every threshold, not only
the thresholds sampled by the external diagnostic. -/
theorem stationaryRec_le (n : ℕ) : stationaryRec n ≤ fineBound n := by
  induction n with
  | zero => norm_num [stationaryRec, fineBound]
  | succ n ih =>
    by_cases hn : n ≤ 2
    · interval_cases n <;> norm_num [stationaryRec, fineBound]
    · have he : fineBound (2*n+1) = fineBound n*(3/4:ℝ)^(n+1) := by
        unfold fineBound
        rw [show 2*n+1-2 = (n-2)+(n+1) by omega, pow_add]
      have he' : fineBound (n+1) = fineBound n*(3/4:ℝ) := by
        unfold fineBound
        rw [show n+1-2 = (n-2)+1 by omega, pow_succ]
      have hp : (3/4:ℝ)^(n+1) ≤ (3/4:ℝ)^4 :=
        pow_exp_anti (3/4) (by norm_num) (by norm_num) 4 (n+1) (by omega)
      have hh := mul_le_mul_of_nonneg_left hp (fineBound_nonneg n)
      rw [stationaryRec, he, he']
      nlinarith only [ih, hh, fineBound_nonneg n]

lemma path_qTest_le (d m : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (htail : ∀ n, pathExpect d m m 0 z (tailTest n) ≤ fineBound n)
    (n : ℕ) : pathExpect d m m 0 z (qTest n) ≤ stationaryRec n := by
  induction n with
  | zero =>
    have hq : qTest 0 = fun _ => (1:ℝ) := by
      funext p
      unfold qTest
      rw [show 0-(p+1)/2 = 0 by omega]
      simp
    rw [hq, stationaryRec, path_const d m m 0 le_rfl z hz 1]
  | succ n ih =>
    have he : qTest (n+1) = (fun p =>
      (8/15:ℝ)*qTest n p+(1-8/15)*tailTest (2*n+1) p) := funext (qTest_rec n)
    have he' := path_linear d m m 0 le_rfl z hz (qTest n)
      (tailTest (2*n+1)) (8/15) (1-8/15) 0
    simp only [add_zero] at he'
    rw [he, he', stationaryRec]
    linarith only [ih, htail (2*n+1)]

/-- Uniform fine-prefix tail for the literal q=0 source law. The depth
and row are arbitrary. This is a stochastic domination statement by
2 + geometric(3/4), not an independence or stationary-source premise. -/
theorem fine_lag_tail (d m : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hfine : ∀ i ≤ d, rho (levelTilt i z) ≤ 8/15) (n : ℕ) :
    pathExpect d m m 0 z (tailTest n) ≤ fineBound n := by
  induction d generalizing n with
  | zero =>
    change conditional m m 0 z (tailTest n) ≤ fineBound n
    have h := conditional_tail_le m m le_rfl z hz n
    simp only [Nat.sub_self, Nat.sub_zero] at h
    have hr : rho z ≤ 8/15 := hfine 0 le_rfl
    exact h.trans ((pow_base_mono (rho_nonneg z) hr n).trans
      ((pow_base_mono (by norm_num : 0 ≤ (8/15:ℝ))
        (by norm_num : (8/15:ℝ) ≤ 3/4) n).trans
        (pow_exp_anti (3/4) (by norm_num) (by norm_num) (n-2) n (by omega))))
  | succ d ih =>
    have htail : ∀ k, pathExpect d m m 0 z (tailTest k) ≤ fineBound k :=
      fun k => ih (fun i hi => hfine i (by omega)) k
    have hr := hfine (d+1) le_rfl
    rw [levelTilt_step] at hr
    have hz' := sq_pos_of_pos (levelTilt_range d z hz hz1).1
    rw [pathExpect_next]
    have h : pathExpect d m m 0 z (fun p =>
        conditional (levelRow d m/2) ((levelRow d m-p)/2) 0
          ((levelTilt d z)^2) (tailTest n)) ≤ pathExpect d m m 0 z (qTest n) := by
      apply path_mono_cap d m m 0 le_rfl z hz.le
      intro p hp
      exact child_tail_le (levelRow d m) p hp ((levelTilt d z)^2) hz' hr n
    exact h.trans ((path_qTest_le d m z hz.le htail n).trans (stationaryRec_le n))

/-- In particular, a fine prefix with tilt at least 3/5 at every
present level has the same uniform survival envelope. -/
theorem fine_lag_tail_of_tilt (d m : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hfine : ∀ i ≤ d, 3/5 ≤ levelTilt i z) (n : ℕ) :
    pathExpect d m m 0 z (tailTest n) ≤ (3/4:ℝ)^(n-2) :=
  fine_lag_tail d m z hz hz1
    (fun i hi => rho_fine_upper (levelTilt i z) (hfine i hi)
      (levelTilt_range i z hz hz1).2) n

#print axioms conditional_tail_le
#print axioms stationaryRec_le
#print axioms fine_lag_tail
#print axioms fine_lag_tail_of_tilt

end
end Swarm.BBFM7.FineLagStationary
