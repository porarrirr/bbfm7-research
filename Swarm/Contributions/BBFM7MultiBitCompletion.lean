import Swarm.Contributions.BBFM7MultiBitReward

/-! Exact finite aligned-block completion. All-cap variance control is
proved by finite identities and monotonicity, not by differentiating
an infinite series or comparing variances of different laws. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.MultiBitMoments
noncomputable section

private lemma aligned_mass_step (k d n : ℕ) (r : ℕ → ℝ) (hd : d ≤ k+1) :
    massSum d r (2^k*(n+1)) =
      massSum d r (2^k*n)+(surv d r (2^k))^n*massSum d r (2^k) := by
  rw [Nat.mul_succ]
  unfold massSum
  rw [Finset.sum_range_add]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [surv_add_block k d r n j (Finset.mem_range.mp hj), surv_mul_block k d r n hd]

private lemma aligned_first_step (k d n : ℕ) (r : ℕ → ℝ) (hd : d ≤ k+1) :
    firstSum d r (2^k*(n+1)) =
      firstSum d r (2^k*n)+(surv d r (2^k))^n*
        (firstSum d r (2^k)+((2^k*n:ℕ):ℝ)*massSum d r (2^k)) := by
  rw [Nat.mul_succ]
  unfold firstSum massSum
  rw [Finset.sum_range_add]
  congr 1
  calc
    _ = ∑ j ∈ range (2^k), (surv d r (2^k))^n*
        ((j:ℝ)*surv d r j+((2^k*n:ℕ):ℝ)*surv d r j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Nat.cast_add, surv_add_block k d r n j (Finset.mem_range.mp hj),
        surv_mul_block k d r n hd]
      ring
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The scalar geometric completion of mass and first weighted mass. -/
def completedMass (k d : ℕ) (r : ℕ → ℝ) : ℝ :=
  massSum d r (2^k)/(1-surv d r (2^k))

def completedFirst (k d : ℕ) (r : ℕ → ℝ) : ℝ :=
  firstSum d r (2^k)/(1-surv d r (2^k))+
    ((2^k:ℕ):ℝ)*massSum d r (2^k)*surv d r (2^k)/(1-surv d r (2^k))^2

def completedMean (k d : ℕ) (r : ℕ → ℝ) : ℝ := completedMass k d r-1

def completedVar (k d : ℕ) (r : ℕ → ℝ) : ℝ :=
  2*completedFirst k d r-completedMass k d r+1-(completedMean k d r)^2

/-- The omitted entire tail after n complete blocks is exactly two
finite algebraic terms, valid even at n=0. -/
theorem aligned_completion (k d n : ℕ) (r : ℕ → ℝ) (hd : d ≤ k+1)
    (hq : surv d r (2^k) < 1) :
    massSum d r (2^k*n) =
      completedMass k d r-(surv d r (2^k))^n*completedMass k d r ∧
    firstSum d r (2^k*n) =
      completedFirst k d r-(surv d r (2^k))^n*
        (completedFirst k d r+((2^k*n:ℕ):ℝ)*completedMass k d r) := by
  let q := surv d r (2^k)
  let A := completedMass k d r
  let H := completedFirst k d r
  let b := ((2^k:ℕ):ℝ)
  have hn : 1-q ≠ 0 := by dsimp [q]; linarith
  have hA : massSum d r (2^k) = A-q*A := by
    change massSum d r (2^k) = A-q*A
    dsimp only [A, completedMass, q] at *
    field_simp [hn] <;> ring
  have hH : firstSum d r (2^k) = H-q*(H+b*A) := by
    dsimp only [H, completedFirst, b, A, completedMass, q] at *
    field_simp [hn] <;> ring
  induction n with
  | zero =>
    simp [massSum, firstSum]
  | succ n ih =>
    obtain ⟨ihA, ihH⟩ := ih
    constructor
    · rw [aligned_mass_step k d n r hd, ihA, hA, pow_succ]
      change A-q^n*A+q^n*(A-q*A) = A-q^n*q*A
      ring
    · rw [aligned_first_step k d n r hd, ihH, hH, hA, pow_succ]
      push_cast
      change H-q^n*(H+b*(n:ℝ)*A)+q^n*
        (H-q*(H+b*A)+b*(n:ℝ)*(A-q*A)) =
          H-q^n*q*(H+b*((n:ℝ)+1)*A)
      ring

private lemma capMean_mono_all (T : ℕ → ℝ) (hT : T 0 = 1)
    (hn : ∀ i, 0 ≤ T i) : Monotone (capMean T) := by
  apply monotone_nat_of_le_succ
  intro K
  rw [capMean_succ T hT]
  linarith only [hn (K+1)]

private lemma capVar_mono_all (T : ℕ → ℝ) (hT : T 0 = 1)
    (ha : Antitone T) (hn : ∀ i, 0 ≤ T i) : Monotone (capVar T) := by
  apply monotone_nat_of_le_succ
  exact capVar_step T hT ha hn

/-- Every finite cap of the *same* survival law is bounded by the
completed mean and variance. This eliminates an upper row bound.
The auxiliary aligned cap is chosen by Archimedeanness; no convergence
or infinite expectations are involved. -/
theorem cap_le_completed (k d K : ℕ) (r : ℕ → ℝ)
    (hd : d ≤ k+1) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hq : surv d r (2^k) < 1) :
    capMean (surv d r) K ≤ completedMean k d r ∧
    capVar (surv d r) K ≤ completedVar k d r := by
  let T := surv d r
  let q := T (2^k)
  let A := completedMass k d r
  let H := completedFirst k d r
  have hT0 : T 0 = 1 := surv_zero d r
  have hTn : ∀ i, 0 ≤ T i := surv_nonneg d r (fun i => (hr i).1)
  have hTa : Antitone T := surv_antitone d r hr
  have hq0 : 0 ≤ q := hTn _
  have hden : 0 < 1-q := by change 0 < 1-surv d r (2^k); linarith
  have hS : 0 ≤ massSum d r (2^k) := Finset.sum_nonneg (fun i _ => hTn i)
  have hF : 0 ≤ firstSum d r (2^k) := Finset.sum_nonneg
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hTn i))
  have hA : 0 ≤ A := div_nonneg hS hden.le
  have hH : 0 ≤ H := by
    change 0 ≤ firstSum d r (2^k)/(1-q)+
      ((2^k:ℕ):ℝ)*massSum d r (2^k)*q/(1-q)^2
    exact add_nonneg (div_nonneg hF hden.le)
      (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hS) hq0) (sq_nonneg _))
  obtain ⟨n, hn⟩ := exists_nat_gt ((K:ℝ)+A+1)
  let N := 2^k*n
  have hb : 1 ≤ (2:ℕ)^k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hnN : n ≤ N := by
    simpa only [one_mul] using Nat.mul_le_mul_right n hb
  have hcast : (n:ℝ) ≤ (N:ℝ) := by exact_mod_cast hnN
  have hKN : K+1 ≤ N := by
    exact_mod_cast (show (K:ℝ)+1 ≤ (N:ℝ) by linarith only [hn,hA,hcast])
  have hNK : K ≤ N-1 := by omega
  have hNe : N-1+1 = N := by omega
  have hNbig : 0 ≤ 2*(N:ℝ)-1-2*(A-1) := by linarith only [hn,hcast,Nat.cast_nonneg (R:=ℝ) K]
  have hqpow : 0 ≤ q^n := pow_nonneg hq0 _
  obtain ⟨hmass, hfirst⟩ := aligned_completion k d n r hd hq
  have hm : capMean T (N-1) = A-q^n*A-1 := by
    rw [capMean_mass T hT0, hNe]
    exact congrArg (fun x : ℝ => x-1) hmass
  have hs : capSecond T (N-1) = 2*(H-q^n*(H+(N:ℝ)*A))-(A-q^n*A)+1 := by
    rw [capSecond_mass T hT0, hNe]
    change 2*firstSum d r N-massSum d r N+1 = _
    rw [hfirst, hmass]
  have hV : capVar T (N-1) ≤ completedVar k d r := by
    unfold capVar
    rw [hs, hm]
    change 2*(H-q^n*(H+(N:ℝ)*A))-(A-q^n*A)+1-(A-q^n*A-1)^2 ≤
      2*H-A+1-(A-1)^2
    have he :
        (2*H-A+1-(A-1)^2)-
        (2*(H-q^n*(H+(N:ℝ)*A))-(A-q^n*A)+1-(A-q^n*A-1)^2) =
        q^n*(2*H+A*(2*(N:ℝ)-1-2*(A-1))+q^n*A^2) := by ring
    have hp : 0 ≤ q^n*(2*H+A*(2*(N:ℝ)-1-2*(A-1))+q^n*A^2) :=
      mul_nonneg hqpow (add_nonneg
        (add_nonneg (mul_nonneg (by norm_num) hH) (mul_nonneg hA hNbig))
        (mul_nonneg hqpow (sq_nonneg A)))
    linarith only [he,hp]
  constructor
  · apply (capMean_mono_all T hT0 hTn hNK).trans
    rw [hm]
    change A-q^n*A-1 ≤ A-1
    linarith only [mul_nonneg hqpow hA]
  · exact (capVar_mono_all T hT0 hTa hTn hNK).trans hV

/-- Uniform row-independent reward budget obtained by inserting the
completed first and second moments in the affine recursion. -/
def meanBound : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | d+1, C, M => meanBound d (fun i => C (i+1)) (fun i => M (i+1))+
    slope d (fun i => C (i+1))/2+slope (d+1) C*M 0

def varBound : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | d+1, C, V => varBound d (fun i => C (i+1)) (fun i => V (i+1))+
    slope (d+1) C^2*V 0

lemma slope_nonnegative (d : ℕ) (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) :
    0 ≤ slope d C := by
  induction d generalizing C with
  | zero => simp [slope]
  | succ d ih =>
    exact add_nonneg (hC 0) (div_nonneg (ih _ (fun i => hC (i+1))) (by norm_num))

theorem reward_le_bounds (d U : ℕ) (T : ℕ → ℕ → ℝ) (C M V : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ C i)
    (hM : ∀ i < d, ∀ K, capMean (T i) K ≤ M i)
    (hV : ∀ i < d, ∀ K, capVar (T i) K ≤ V i) :
    rewardMean d U T C ≤ meanBound d C M ∧ rewardVar d U T C ≤ varBound d C V := by
  induction d generalizing U T C M V with
  | zero => simp [rewardMean, meanBound, rewardVar, varBound]
  | succ d ih =>
    obtain ⟨hm,hv⟩ := ih (U/2) (fun i => T (i+1)) (fun i => C (i+1))
      (fun i => M (i+1)) (fun i => V (i+1)) (fun i => hC (i+1))
      (fun i hi K => hM (i+1) (by omega) K) (fun i hi K => hV (i+1) (by omega) K)
    constructor
    · simp only [rewardMean, meanBound]
      exact add_le_add (add_le_add hm le_rfl)
        (mul_le_mul_of_nonneg_left (hM 0 (by omega) U) (slope_nonnegative _ _ hC))
    · simp only [rewardVar, varBound]
      exact add_le_add hv (mul_le_mul_of_nonneg_left (hV 0 (by omega) U) (sq_nonneg _))

end
#print axioms aligned_completion
#print axioms cap_le_completed
#print axioms reward_le_bounds
end Swarm.BBFM7.MultiBitMoments
