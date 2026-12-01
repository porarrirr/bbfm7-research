import Swarm.Contributions.BBFM7SourceFourierTail

/-!
Uncut root damping. The actual root prefix law has a geometric
one-step mass inequality for every truncated cutoff, so an exact
weighted-prefix induction replaces the good/bad split.
-/

open Polynomial Finset BinaryResearch
open scoped BigOperators
open Swarm.BBFM7.LiteralDyadicPaths Swarm.BBFM7.SourceFourierTail

namespace Swarm.BBFM7.UncutRootDamping

noncomputable section

theorem weighted_prefix (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (r b C : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hC : 1 ≤ C)
    (hpay : b+(C-b)*r ≤ C*b) (n : ℕ)
    (hp : ∀ k ≤ n, (∑ i ∈ range k, f i) ≤ r*∑ i ∈ range (k+1), f i) :
    (∑ i ∈ range (n+1), b^i*f i) ≤ C*b^n*∑ i ∈ range (n+1), f i := by
  induction n with
  | zero =>
    simpa using mul_le_mul_of_nonneg_right hC (hf 0)
  | succ n ih =>
    have hprev := ih (fun k hk => hp k (by omega))
    have hstep := hp (n+1) le_rfl
    rw [sum_range_succ f (n+1)] at hstep
    have hCb : 0 ≤ C-b := by linarith
    have hW : 0 ≤ (∑ i ∈ range (n+1), f i)+f (n+1) :=
      add_nonneg (sum_nonneg (fun i _ => hf i)) (hf _)
    rw [sum_range_succ (fun i => b^i*f i) (n+1), sum_range_succ f (n+1)]
    calc
      _ ≤ C*b^n*(∑ i ∈ range (n+1), f i)+b^(n+1)*f (n+1) :=
        add_le_add_right hprev _
      _ = b^n*(b*((∑ i ∈ range (n+1), f i)+f (n+1))+
          (C-b)*(∑ i ∈ range (n+1), f i)) := by rw [pow_succ]; ring
      _ ≤ b^n*(b*((∑ i ∈ range (n+1), f i)+f (n+1))+
          (C-b)*(r*((∑ i ∈ range (n+1), f i)+f (n+1)))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_left hstep hCb) _) (pow_nonneg hb _)
      _ = b^n*((b+(C-b)*r)*((∑ i ∈ range (n+1), f i)+f (n+1))) := by ring
      _ ≤ b^n*((C*b)*((∑ i ∈ range (n+1), f i)+f (n+1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpay hW) (pow_nonneg hb _)
      _ = _ := by rw [pow_succ]; ring

/-- Every prefix cutoff of the literal root law obeys the same
one-step inequality, not only the full root distribution. -/
theorem root_prefix_ratio (z : ℝ) (hz : 0 ≤ z) (d m lo q : ℕ)
    (hq : q ≤ 2*lo) (k : ℕ) (hk : lo+k ≤ m)
    (hf : ∀ i, 0 ≤ realTerm z d m lo q i) :
    (∑ i ∈ range k, realTerm z d m lo q i) ≤
      tiltRatio z 1*∑ i ∈ range (k+1), realTerm z d m lo q i := by
  cases k with
  | zero =>
    simp only [sum_range_zero]
    exact mul_nonneg (tiltRatio_nonneg z hz 1) (sum_nonneg (fun i _ => hf i))
  | succ k =>
    let a := lo+k+1
    have ham : a ≤ m := by dsimp [a]; omega
    have ha1 : 1 ≤ a := by dsimp [a]; omega
    have halo : lo ≤ a-1 := by dsimp [a]; omega
    have h := conditional_lag_tail (tiltRatio z) (tiltRatio_nonneg z hz)
      d m lo a 1 1 ham halo ha1
    simp only [Nat.mul_one, pow_one] at h
    have h1 := real_cut_mass z hz d m lo q (a-1) (by omega) hq
    have h2 := real_cut_mass z hz d m lo q a ham hq
    have hn1 : a-1+1-lo = k+1 := by dsimp [a]; omega
    have hn2 : a+1-lo = k+1+1 := by dsimp [a]; omega
    rw [hn1] at h1
    rw [hn2] at h2
    change (∑ i ∈ range (k+1), realTerm z d m lo q i) ≤
      tiltRatio z 1*∑ i ∈ range (k+1+1), realTerm z d m lo q i
    rw [h1, h2]
    calc
      _ ≤ rootBase z d m q *
          (tiltRatio z 1 *
            layerMass (tiltRatio z 1) (fun b => mass (tiltRatio z) d (m/2) b 2) m lo a) :=
        mul_le_mul_of_nonneg_left h (rootBase_nonneg z hz d m q)
      _ = _ := by ring

def unitVariance (z : ℝ) : ℝ := z/(1+z)^2

lemma unitVariance_nonneg (z : ℝ) (hz : 0 ≤ z) : 0 ≤ unitVariance z := by
  unfold unitVariance
  positivity

lemma unitVariance_le_quarter (z : ℝ) (hz : 0 ≤ z) : unitVariance z ≤ 1/4 := by
  unfold unitVariance
  apply (div_le_iff₀ (show 0 < (1+z)^2 by positivity)).2
  nlinarith only [sq_nonneg (z-1)]

lemma variance_identity (z : ℝ) (hz : 0 ≤ z) :
    unitVariance z*(1+z)^2 = z := by
  unfold unitVariance
  exact div_mul_cancel₀ _ (by positivity)

lemma ratio_identity (z : ℝ) (hz : 0 ≤ z) : tiltRatio z 1 = 1-2*unitVariance z := by
  unfold tiltRatio unitVariance
  simp only [pow_one, Nat.mul_one]
  have h : (1+z)^2 ≠ 0 := by positivity
  field_simp
  <;> ring

lemma prefix_payment (v M : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1/4)
    (hM : 0 ≤ M) (hM1 : M ≤ 3/2) :
    (1-v*M)+((1+2*M)-(1-v*M))*(1-2*v) ≤ (1+2*M)*(1-v*M) := by
  have h : 0 ≤ v*M*(3-2*M+2*v) :=
    mul_nonneg (mul_nonneg hv hM) (by linarith)
  nlinarith only [h]

/-- Direct source/core Fourier modulus with a single exponential,
all root paths included. M may be chosen separately at each angle. -/
theorem family_uncut (d m lo q : ℕ) (hlo : lo ≤ m) (hq : q ≤ 2*lo)
    (t : ℂ) (z M : ℝ) (ht : ‖t‖ = z)
    (hM : 0 ≤ M) (hM1 : M ≤ 3/2) (hre : M*z ≤ 2*(z-t.re)) :
    ‖evalC t (family d m lo q)‖ ≤
      (1+2*M)*(1-unitVariance z*M)^(m-lo)*evalR z (family d m lo q) := by
  have hz : 0 ≤ z := ht ▸ norm_nonneg t
  let v := unitVariance z
  let b := 1-v*M
  let C := 1+2*M
  let r := tiltRatio z 1
  let f := realTerm z d m lo q
  have hv : 0 ≤ v := unitVariance_nonneg z hz
  have hv1 : v ≤ 1/4 := unitVariance_le_quarter z hz
  have hb : 0 ≤ b := by
    dsimp [b]
    have h := mul_le_mul hv1 hM1 hM (by norm_num : (0:ℝ) ≤ 1/4)
    nlinarith only [h]
  have hb1 : b ≤ 1 := by dsimp [b]; nlinarith only [mul_nonneg hv hM]
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hr : r = 1-2*v := ratio_identity z hz
  have hpay : b+(C-b)*r ≤ C*b := by
    rw [hr]
    exact prefix_payment v M hv hv1 hM hM1
  have hsquare : ‖1+t‖^2 ≤ b*(1+z)^2 := by
    have hvz : v*(1+z)^2 = z := variance_identity z hz
    have he : b*(1+z)^2 = (1+z)^2-M*z := by
      dsimp [b]
      calc
        _ = (1+z)^2-M*(v*(1+z)^2) := by ring
        _ = _ := by rw [hvz]
    rw [he, norm_add_one_sq t z ht]
    nlinarith only [hre]
  let a := Real.sqrt b
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a^2 = b := Real.sq_sqrt hb
  have ha1 : a ≤ 1 := (sq_le_sq₀ ha0 (by norm_num)).mp (by rw [ha2]; simpa using hb1)
  have hunit : ‖1+t‖ ≤ a*(1+z) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha0 (by positivity))).mp
    rw [mul_pow, ha2]
    exact hsquare
  have hf : ∀ i, 0 ≤ f i := fun i => (norm_nonneg _).trans (term_plain t z ht d m lo q i)
  have hterm (i : ℕ) : ‖complexTerm t d m lo q i‖ ≤ b^i*f i := by
    have hpow : a^(2*(lo+i)-q) ≤ b^i := by
      have he : 2*(lo+i)-q = 2*i+(2*lo-q) := by omega
      rw [he, pow_add, pow_mul, ha2]
      have h1 : a^(2*lo-q) ≤ 1 := by
        simpa using pow_le_pow_left₀ ha0 ha1 (2*lo-q)
      simpa using mul_le_mul_of_nonneg_left h1 (pow_nonneg hb i)
    exact (term_norm_bound t z ht d m lo q i a ha0 hunit).trans
      (mul_le_mul_of_nonneg_right hpow (hf i))
  have hprefix : ∀ k ≤ m-lo, (∑ i ∈ range k, f i) ≤ r*∑ i ∈ range (k+1), f i :=
    fun k hk => root_prefix_ratio z hz d m lo q hq k (by omega) hf
  have hsum := weighted_prefix f hf r b C hb hb1 hC hpay (m-lo) hprefix
  rw [eval_family_C, eval_family_R, show m+1-lo=m-lo+1 by omega]
  calc
    _ ≤ ∑ i ∈ range (m-lo+1), ‖complexTerm t d m lo q i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (m-lo+1), b^i*f i := sum_le_sum (fun i _ => hterm i)
    _ ≤ _ := hsum

/-- With effective unit variance at least 36, absorb the full
geometric prefactor and the root deletion into 1/16 of the exponent. -/
theorem family_uncut_exp (d m lo q : ℕ) (hlo : lo ≤ m) (hlo1 : lo ≤ 1)
    (hq : q ≤ 2*lo) (t : ℂ) (z M : ℝ) (ht : ‖t‖ = z)
    (hM : 0 ≤ M) (hM1 : M ≤ 3/2) (hre : M*z ≤ 2*(z-t.re))
    (hN : 36 ≤ (m:ℝ)*unitVariance z) :
    ‖evalC t (family d m lo q)‖ ≤
      Real.exp (-(15/16:ℝ)*(m:ℝ)*unitVariance z*M)*evalR z (family d m lo q) := by
  have hz : 0 ≤ z := ht ▸ norm_nonneg t
  let v := unitVariance z
  have hv : 0 ≤ v := unitVariance_nonneg z hz
  have hv1 : v ≤ 1/4 := unitVariance_le_quarter z hz
  have hmv : 36 ≤ (m:ℝ)*v := hN
  have hl : (lo:ℝ) ≤ 1 := by exact_mod_cast hlo1
  have hcost : (lo:ℝ)*v+2 ≤ (m:ℝ)*v/16 := by
    have hh := mul_le_mul_of_nonneg_right hl hv
    linarith only [hh, hv1, hmv]
  have hb0 : 0 ≤ 1-v*M := by
    have h := mul_le_mul hv1 hM1 hM (by norm_num : (0:ℝ) ≤ 1/4)
    linarith only [h]
  have hb : 1-v*M ≤ Real.exp (-v*M) := by
    linarith only [Real.add_one_le_exp (-v*M)]
  have hC : 1+2*M ≤ Real.exp (2*M) := by linarith only [Real.add_one_le_exp (2*M)]
  have hf : 0 ≤ evalR z (family d m lo q) := by
    rw [eval_family_R]
    exact sum_nonneg (fun i _ => (norm_nonneg _).trans (term_plain t z ht d m lo q i))
  have hscalar : (1+2*M)*(1-v*M)^(m-lo) ≤ Real.exp (-(15/16:ℝ)*(m:ℝ)*v*M) := by
    calc
      _ ≤ Real.exp (2*M)*(Real.exp (-v*M))^(m-lo) :=
        mul_le_mul hC (pow_le_pow_left₀ hb0 hb _) (pow_nonneg hb0 _) (Real.exp_pos _).le
      _ = Real.exp (2*M+((m:ℝ)-(lo:ℝ))*(-v*M)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hlo]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right hcost hM
        nlinarith only [h]
  exact (family_uncut d m lo q hlo hq t z M ht hM hM1 hre).trans
    (mul_le_mul_of_nonneg_right hscalar hf)

/-- Uniform upper arc: no exceptional mass, and exponent 1/20. -/
theorem family_upper_arc (d m lo q : ℕ) (hm : 2048 ≤ m)
    (hlo : lo ≤ 1) (hq : q ≤ 2*lo) (t : ℂ) (z : ℝ) (ht : ‖t‖ = z)
    (hz : 3/4 ≤ z) (hz1 : z ≤ 1) (hre : t.re ≤ (8/9)*z) :
    ‖evalC t (family d m lo q)‖ ≤
      Real.exp (-(m:ℝ)/20)*evalR z (family d m lo q) := by
  have hz0 : 0 ≤ z := by linarith
  have hv : (6/25:ℝ) ≤ unitVariance z := by
    unfold unitVariance
    apply (le_div_iff₀ (show 0 < (1+z)^2 by positivity)).2
    have h := mul_nonneg (show 0 ≤ 3*z-2 by linarith) (show 0 ≤ 3-2*z by linarith)
    nlinarith only [h]
  have hmr : (2048:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) ≤ m := by positivity
  have hmv := mul_le_mul_of_nonneg_left hv hm0
  have hN : 36 ≤ (m:ℝ)*unitVariance z := by linarith only [hmr, hmv]
  have hM : (2/9:ℝ)*z ≤ 2*(z-t.re) := by linarith
  have h := family_uncut_exp d m lo q (by omega) hlo hq t z (2/9) ht
    (by norm_num) (by norm_num) hM hN
  have hf : 0 ≤ evalR z (family d m lo q) := by
    rw [eval_family_R]
    exact sum_nonneg (fun i _ => (norm_nonneg _).trans (term_plain t z ht d m lo q i))
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ hf
  apply Real.exp_le_exp.mpr
  linarith only [hmv]

theorem source_upper_arc (d m : ℕ) (hm : 2048 ≤ m) (hd : m < 2^(d+1))
    (t : ℂ) (z : ℝ) (ht : ‖t‖ = z) (hz : 3/4 ≤ z) (hz1 : z ≤ 1)
    (hre : t.re ≤ (8/9)*z) :
    ‖evalC t (numB (2*m))‖ ≤ Real.exp (-(m:ℝ)/20)*evalR z (numB (2*m)) := by
  have h := family_upper_arc d m 0 0 hm (by decide) (by decide) t z ht hz hz1 hre
  rwa [family_source, paths_eq_numB (d+1) m hd] at h

end

#print axioms weighted_prefix
#print axioms root_prefix_ratio
#print axioms family_uncut
#print axioms family_uncut_exp
#print axioms source_upper_arc

end Swarm.BBFM7.UncutRootDamping
