import Swarm.Contributions.BBFM7JointLagMoments
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! All-tilt exponential lag control and aggregate variance loss.
The expectations below use the literal conditional source-block weights
of JointLagMoments, not independent geometric variables. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.SourcePathKernel.AggregateReserve
open JointMoments

noncomputable def prob (z : ℝ) : ℝ := z/(1+z)

lemma prob_nonneg (z : ℝ) (hz : 0 ≤ z) : 0 ≤ prob z := by
  unfold prob
  positivity

lemma prob_half (z : ℝ) (hz : 0 ≤ z) (h1 : z ≤ 1) : prob z ≤ 1/2 := by
  unfold prob
  apply (div_le_iff₀ (show 0 < 1+z by linarith)).2
  linarith

lemma prob_mono (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    prob x ≤ prob y := by
  have hy : 0 ≤ y := hx.trans hxy
  unfold prob
  apply (div_le_div_iff₀ (show 0 < 1+x by linarith)
    (show 0 < 1+y by linarith)).2
  nlinarith only [hxy]

lemma rho_le_one_sub_prob (z : ℝ) (hz : 0 < z) (h1 : z ≤ 1) :
    rho z ≤ 1-prob z := by
  have he : 1-prob z = 1/(1+z) := by
    unfold prob
    field_simp [show 1+z ≠ 0 by linarith] <;> ring
  rw [he]
  unfold rho
  apply (div_le_div_iff₀ (show 0 < (1+z)^2 by positivity)
    (show 0 < 1+z by linarith)).2
  have h : 0 ≤ (1-z)*z*(1+z) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) hz.le) (by linarith)
  nlinarith only [h]

lemma exp_mul_payment (x : ℝ) : (1-x)*Real.exp x ≤ 1 := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg, ← one_div] at h
  apply (le_div_iff₀ (Real.exp_pos x)).1
  linarith only [h]

lemma rho_exp_payment (z : ℝ) (hz : 0 < z) (h1 : z ≤ 1) :
    2*rho z*Real.exp (prob z/2) ≤ 1+rho z := by
  have hr := rho_le_one_sub_prob z hz h1
  have hr1 := (rho_lt_one z hz).le
  have hp := prob_nonneg z hz.le
  have hx : 2*rho z ≤ (1+rho z)*(1-prob z/2) := by
    nlinarith only [hr, mul_nonneg (sub_nonneg.mpr hr1) hp]
  have hleft := mul_le_mul_of_nonneg_right hx (Real.exp_nonneg _)
  have hright := mul_le_mul_of_nonneg_left (exp_mul_payment (prob z/2))
    (show 0 ≤ 1+rho z by linarith only [rho_nonneg z])
  nlinarith only [hleft, hright]

/-- The excess MGF bound is derived from actual_excess_mgf, with no
external probability premise and with every positive tilt z ≤ 1. -/
theorem conditional_exp_bound (m a b : ℕ) (ha : a ≤ m)
    (z : ℝ) (hz : 0 < z) (h1 : z ≤ 1) :
    conditional m a b z (fun l => Real.exp (prob z*(l:ℝ)/2)) ≤
      2*Real.exp (prob z*((m-a:ℕ):ℝ)/2) := by
  let w := excessWeight m a b z
  let n := a-b+1
  let W := weighted w (fun _ => 1) n
  let v := Real.exp (prob z/2)
  let M := weighted w (fun i => v^i) n
  have hW : 0 < W := normalizer_pos m a b ha z hz.le
  have hv : 1 ≤ v := by
    dsimp [v]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith only [prob_nonneg z hz.le])
  have hM : 0 ≤ M := by
    unfold M weighted
    exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (excessWeight_nonneg m a b z hz.le i)
        (pow_nonneg (by linarith only [hv]) _))
  have h := actual_excess_mgf m a b ha z v hz hv
  change (1-rho z*v)*M ≤ (1-rho z)*W at h
  have hr : 2*rho z*v ≤ 1+rho z := rho_exp_payment z hz h1
  have hh : (1-rho z)*M ≤ 2*((1-rho z*v)*M) := by
    nlinarith only [mul_nonneg (show 0 ≤ 1+rho z-2*rho z*v by linarith) hM]
  have hMW : M ≤ 2*W := by
    have hc := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ) by norm_num)
    have hprod : (1-rho z)*M ≤ (1-rho z)*(2*W) := by nlinarith only [hh,hc]
    exact le_of_mul_le_mul_left hprod (sub_pos.mpr (rho_lt_one z hz))
  have he : (fun i : ℕ => Real.exp (prob z*((m-a+i:ℕ):ℝ)/2)) =
      (fun i : ℕ => Real.exp (prob z*((m-a:ℕ):ℝ)/2)*v^i) := by
    funext i
    dsimp [v]
    rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_add]
    congr 1
    ring
  change weighted w (fun i => Real.exp (prob z*((m-a+i:ℕ):ℝ)/2)) n / W ≤ _
  rw [he, weighted_scale]
  apply (div_le_iff₀ hW).2
  have hh' := mul_le_mul_of_nonneg_left hMW
    (Real.exp_nonneg (prob z*((m-a:ℕ):ℝ)/2))
  change Real.exp (prob z*((m-a:ℕ):ℝ)/2)*M ≤ _
  nlinarith only [hh']

lemma half_exp_affine (x : ℝ) :
    Real.exp (x/2) ≤ (Real.exp x+25/4)/5 := by
  have he : Real.exp (x/2)^2 = Real.exp x := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  nlinarith only [sq_nonneg (Real.exp (x/2)-5/2), he]

lemma exp_eighth : Real.exp (1/8) ≤ 8/7 := by
  linarith only [exp_mul_payment (1/8)]

theorem child_exp_bound (m l : ℕ) (hl : l ≤ m)
    (z : ℝ) (hz : 0 < z) (h1 : z ≤ 1) :
    conditional (m/2) ((m-l)/2) 0 (z^2)
      (fun j => Real.exp (prob (z^2)*(j:ℝ)/2)) ≤
      (16/35)*Real.exp (prob z*(l:ℝ)/2)+20/7 := by
  have hz2 : 0 < z^2 := by positivity
  have hsq : z^2 ≤ z := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr h1)]
  have hp := prob_mono (z^2) z hz2.le hsq
  have hmin : 2*((m/2-(m-l)/2:ℕ):ℝ) ≤ (l:ℝ)+1 := by
    exact_mod_cast (show 2*(m/2-(m-l)/2) ≤ l+1 by omega)
  have hp0 := prob_nonneg (z^2) hz2.le
  have hm : prob (z^2)*((m/2-(m-l)/2:ℕ):ℝ)/2 ≤ prob z*(l:ℝ)/4+1/8 := by
    have hA := mul_le_mul_of_nonneg_left hmin hp0
    have hB := mul_le_mul_of_nonneg_right hp (show 0 ≤ (l:ℝ) by positivity)
    nlinarith only [hA,hB,prob_half (z^2) hz2.le (hsq.trans h1)]
  calc
    _ ≤ 2*Real.exp (prob (z^2)*((m/2-(m-l)/2:ℕ):ℝ)/2) :=
      conditional_exp_bound _ _ _ (by omega) _ hz2 (hsq.trans h1)
    _ ≤ 2*Real.exp (prob z*(l:ℝ)/4+1/8) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm) (by norm_num)
    _ ≤ (16/7)*Real.exp (prob z*(l:ℝ)/4) := by
      rw [Real.exp_add]
      have hh := mul_le_mul_of_nonneg_left exp_eighth
        (Real.exp_nonneg (prob z*(l:ℝ)/4))
      linarith only [hh]
    _ ≤ _ := by
      have hh := half_exp_affine (prob z*(l:ℝ)/2)
      rw [show prob z*(l:ℝ)/2/2 = prob z*(l:ℝ)/4 by ring] at hh
      linarith only [hh]

lemma levelTilt_sq (d : ℕ) (z : ℝ) :
    levelTilt (d+1) z = (levelTilt d z)^2 := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih => exact ih (z^2)

lemma levelTilt_bounds (d : ℕ) (z : ℝ) (hz : 0 < z) (h1 : z ≤ 1) :
    0 < levelTilt d z ∧ levelTilt d z ≤ 1 := by
  induction d with
  | zero => exact ⟨hz,h1⟩
  | succ d ih =>
    rw [levelTilt_sq]
    exact ⟨pow_pos ih.1 _, by
      nlinarith only [ih.2, mul_nonneg ih.1.le (sub_nonneg.mpr ih.2)]⟩

/-- Uniform scaled MGF for the actual marginal at arbitrary depth.
The same proof works for the source (b=0) and core (b=1). -/
theorem actual_scaled_exp (d m b : ℕ) (z : ℝ)
    (hz : 0 < z) (h1 : z ≤ 1) :
    pathExpect d m m b z (fun l => Real.exp (prob (levelTilt d z)*(l:ℝ)/2)) ≤ 6 := by
  induction d with
  | zero =>
    have h := conditional_exp_bound m m b le_rfl z hz h1
    simpa [pathExpect,levelTilt] using h.trans (by norm_num)
  | succ d ih =>
    rw [levelTilt_sq, path_append]
    have ht := levelTilt_bounds d z hz h1
    let f : ℕ → ℝ := fun l => Real.exp (prob (levelTilt d z)*(l:ℝ)/2)
    have h := path_mono d m m b le_rfl z hz.le
      (fun l => conditional (levelRow d m/2) ((levelRow d m-l)/2) 0
        ((levelTilt d z)^2) (fun j => Real.exp (prob ((levelTilt d z)^2)*(j:ℝ)/2)))
      (fun l => 0*f l+(16/35)*f l+20/7) (by
        intro l hl
        simpa [f] using child_exp_bound (levelRow d m) l hl
          (levelTilt d z) ht.1 ht.2)
    rw [path_linear d m m b le_rfl z hz.le f f 0 (16/35) (20/7)] at h
    change pathExpect d m m b z f ≤ 6 at ih
    linarith only [h,ih]

/-! Extend the already verified marginal recursion to a test on the
complete finite path. A path has d+1 coordinates; the unused tail of
the function is ignored by all the tests below. -/
def prepend (l : ℕ) (xs : ℕ → ℕ) : ℕ → ℕ
  | 0 => l
  | i+1 => xs i

noncomputable def joint : ℕ → ℕ → ℕ → ℕ → ℝ → ((ℕ → ℕ) → ℝ) → ℝ
  | 0,m,a,b,z,F => conditional m a b z (fun l => F (fun _ => l))
  | d+1,m,a,b,z,F => conditional m a b z (fun l =>
      joint d (m/2) ((m-l)/2) 0 (z^2) (fun xs => F (prepend l xs)))

lemma joint_mono (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (F G : (ℕ → ℕ) → ℝ) (h : ∀ xs, F xs ≤ G xs) :
    joint d m a b z F ≤ joint d m a b z G := by
  induction d generalizing m a b z F G with
  | zero =>
    simp only [joint]
    exact conditional_mono m a b ha z hz _ _ (fun l _ => h _)
  | succ d ih =>
    simp only [joint]
    apply conditional_mono m a b ha z hz
    intro l _
    exact ih (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z) _ _ (fun xs => h _)

lemma joint_linear (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (F G : (ℕ → ℕ) → ℝ) (A B C : ℝ) :
    joint d m a b z (fun xs => A*F xs+B*G xs+C) =
      A*joint d m a b z F+B*joint d m a b z G+C := by
  induction d generalizing m a b z F G with
  | zero =>
    simp only [joint]
    exact conditional_linear m a b ha z hz _ _ A B C
  | succ d ih =>
    simp only [joint]
    have he : (fun l => joint d (m/2) ((m-l)/2) 0 (z^2)
        (fun xs => A*F (prepend l xs)+B*G (prepend l xs)+C)) =
        (fun l => A*joint d (m/2) ((m-l)/2) 0 (z^2) (fun xs => F (prepend l xs))+
          B*joint d (m/2) ((m-l)/2) 0 (z^2) (fun xs => G (prepend l xs))+C) := by
      funext l
      exact ih (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z) _ _
    rw [he,conditional_linear m a b ha z hz]

lemma joint_const (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (C : ℝ) : joint d m a b z (fun _ => C) = C := by
  simpa only [zero_mul,zero_add] using
    joint_linear d m a b ha z hz (fun _ => 0) (fun _ => 0) 0 0 C

lemma joint_scale (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (F : (ℕ → ℕ) → ℝ) (A : ℝ) :
    joint d m a b z (fun xs => A*F xs) = A*joint d m a b z F := by
  simpa only [zero_mul,add_zero] using
    joint_linear d m a b ha z hz F (fun _ => 0) A 0 0

lemma joint_add (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (F G : (ℕ → ℕ) → ℝ) :
    joint d m a b z (fun xs => F xs+G xs) =
      joint d m a b z F+joint d m a b z G := by
  simpa only [one_mul,add_zero] using joint_linear d m a b ha z hz F G 1 1 0

lemma joint_sum (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (s : Finset ℕ) (F : ℕ → (ℕ → ℕ) → ℝ) :
    joint d m a b z (fun xs => ∑ i ∈ s, F i xs) =
      ∑ i ∈ s, joint d m a b z (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [joint_const d m a b ha z hz]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [joint_add d m a b ha z hz, ih]

/-- The joint law has precisely the existing literal marginal laws. -/
theorem joint_marginal (d i m a b : ℕ) (hi : i ≤ d) (ha : a ≤ m)
    (z : ℝ) (hz : 0 ≤ z) (f : ℕ → ℝ) :
    joint d m a b z (fun xs => f (xs i)) = pathExpect i m a b z f := by
  induction d generalizing i m a b z with
  | zero =>
    have he : i = 0 := by omega
    subst i
    rfl
  | succ d ih =>
    cases i with
    | zero =>
      simp only [joint,pathExpect,prepend]
      apply congrArg (conditional m a b z)
      funext l
      exact joint_const d (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z) (f l)
    | succ i =>
      simp only [joint,pathExpect,prepend]
      apply congrArg (conditional m a b z)
      funext l
      exact ih i (m/2) ((m-l)/2) 0 (by omega) (by omega) (z^2) (sq_nonneg z)

theorem aggregate_mgf (d m b : ℕ) (z : ℝ) (hz : 0 < z) (h1 : z ≤ 1)
    (s : Finset ℕ) (c : ℕ → ℝ)
    (hs : ∀ i ∈ s, i ≤ d) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hC : (∑ i ∈ s, c i) = 1) :
    joint d m m b z (fun xs =>
      Real.exp (∑ i ∈ s, c i*(prob (levelTilt i z)*(xs i:ℝ)/2))) ≤ 6 := by
  let F : ℕ → (ℕ → ℕ) → ℝ :=
    fun i xs => Real.exp (prob (levelTilt i z)*(xs i:ℝ)/2)
  have h := joint_mono d m m b le_rfl z hz.le
    (fun xs => Real.exp (∑ i ∈ s, c i*(prob (levelTilt i z)*(xs i:ℝ)/2)))
    (fun xs => ∑ i ∈ s, c i*F i xs) (by
      intro xs
      simpa only [smul_eq_mul,F] using
        (Real.convexOn_exp.map_sum_le (t := s) (w := c)
          (p := fun i => prob (levelTilt i z)*(xs i:ℝ)/2)
          hc hC (fun _ _ => Set.mem_univ _)))
  rw [joint_sum d m m b le_rfl z hz.le] at h
  calc
    _ ≤ ∑ i ∈ s, joint d m m b z (fun xs => c i*F i xs) := h
    _ ≤ ∑ i ∈ s, c i*6 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [joint_scale d m m b le_rfl z hz.le]
      dsimp [F]
      rw [joint_marginal d i m m b (hs i hi) le_rfl z hz.le]
      exact mul_le_mul_of_nonneg_left (actual_scaled_exp i m b z hz h1) (hc i hi)
    _ = 6 := by rw [← Finset.sum_mul,hC,one_mul]

/-- Markov's inequality on the literal joint expectation, with no
independence assumption and no measure-theoretic auxiliary distribution. -/
theorem aggregate_tail (d m b : ℕ) (z : ℝ) (hz : 0 < z) (h1 : z ≤ 1)
    (s : Finset ℕ) (c : ℕ → ℝ)
    (hs : ∀ i ∈ s, i ≤ d) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hC : (∑ i ∈ s, c i) = 1) (T : ℝ) :
    joint d m m b z (fun xs =>
      if T < ∑ i ∈ s, c i*(prob (levelTilt i z)*(xs i:ℝ)/2)
      then 1 else 0) ≤ 6*Real.exp (-T) := by
  let F : (ℕ → ℕ) → ℝ := fun xs =>
    Real.exp (∑ i ∈ s, c i*(prob (levelTilt i z)*(xs i:ℝ)/2))
  have h := joint_mono d m m b le_rfl z hz.le
    (fun xs => if T < ∑ i ∈ s, c i*(prob (levelTilt i z)*(xs i:ℝ)/2) then 1 else 0)
    (fun xs => Real.exp (-T)*F xs) (by
      intro xs
      split_ifs with hh
      · dsimp [F]
        rw [← Real.exp_add, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith only [hh])
      · dsimp [F]
        positivity)
  rw [joint_scale d m m b le_rfl z hz.le] at h
  exact h.trans (by
    have hh := mul_le_mul_of_nonneg_left (aggregate_mgf d m b z hz h1 s c hs hc hC)
      (Real.exp_nonneg (-T))
    change Real.exp (-T)*joint d m m b z F ≤ Real.exp (-T)*6 at hh
    simpa only [mul_comm (Real.exp (-T)) 6] using hh)

#print axioms actual_scaled_exp
#print axioms joint_marginal
#print axioms aggregate_tail

end Swarm.BBFM7.SourcePathKernel.AggregateReserve
