import Swarm.Contributions.BBFM7MultiBitLaw

/-! Exact dyadic block sums for survival probabilities. The work per
finite cap is logarithmic in that cap; no parity-class table is needed. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.MultiBitMoments
noncomputable section

theorem surv_add_block (k d : ℕ) (r : ℕ → ℝ) (q j : ℕ)
    (hj : j < 2^k) :
    surv d r (2^k*q+j) = surv d r (2^k*q)*surv d r j := by
  induction k generalizing d r q j with
  | zero =>
    norm_num at hj
    have hj0 : j = 0 := by omega
    subst j
    simp [surv_zero]
  | succ k ih =>
    cases d with
    | zero => simp [surv]
    | succ d =>
      have hb : 2^(k+1)*q = 2*(2^k*q) := by rw [pow_succ]; ring
      have hdiv : (2^(k+1)*q+j)/2 = 2^k*q+j/2 := by rw [hb]; omega
      have hdiv' : (2^(k+1)*q)/2 = 2^k*q := by rw [hb]; omega
      have hj' : j/2 < 2^k := by rw [pow_succ] at hj; omega
      simp only [surv]
      rw [pow_add, hdiv, hdiv', ih d (fun i => r (i+1)) q (j/2) hj']
      ring

def massSum (d : ℕ) (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ h ∈ range n, surv d r h

def firstSum (d : ℕ) (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ h ∈ range n, (h:ℝ)*surv d r h

theorem mass_split (k d : ℕ) (r : ℕ → ℝ) (n : ℕ) (hn : n ≤ 2^k) :
    massSum d r (2^k+n) =
      massSum d r (2^k)+surv d r (2^k)*massSum d r n := by
  unfold massSum
  rw [Finset.sum_range_add]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < 2^k := (Finset.mem_range.mp hj).trans_le hn
  simpa only [mul_one] using surv_add_block k d r 1 j hj'

theorem first_split (k d : ℕ) (r : ℕ → ℝ) (n : ℕ) (hn : n ≤ 2^k) :
    firstSum d r (2^k+n) =
      firstSum d r (2^k)+surv d r (2^k)*
        (firstSum d r n+((2^k:ℕ):ℝ)*massSum d r n) := by
  unfold firstSum massSum
  rw [Finset.sum_range_add]
  congr 1
  calc
    _ = ∑ j ∈ range n, surv d r (2^k)*
        ((j:ℝ)*surv d r j+((2^k:ℕ):ℝ)*surv d r j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hs : surv d r (2^k+j) = surv d r (2^k)*surv d r j := by
        simpa only [mul_one] using surv_add_block k d r 1 j
          ((Finset.mem_range.mp hj).trans_le hn)
      rw [Nat.cast_add, hs]
      ring
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Doubling the exact survival block updates just two scalars. -/
theorem block_step (k d : ℕ) (r : ℕ → ℝ) :
    massSum d r (2^(k+1)) =
      (1+surv d r (2^k))*massSum d r (2^k) ∧
    firstSum d r (2^(k+1)) =
      firstSum d r (2^k)+surv d r (2^k)*
        (firstSum d r (2^k)+((2^k:ℕ):ℝ)*massSum d r (2^k)) := by
  have he : 2^(k+1) = 2^k+2^k := by rw [pow_succ]; omega
  constructor
  · rw [he, mass_split k d r (2^k) le_rfl]
    ring
  · rw [he]
    exact first_split k d r (2^k) le_rfl

/-- Above the final retained scale, complete survival blocks are geometric. -/
theorem surv_mul_block (k d : ℕ) (r : ℕ → ℝ) (q : ℕ) (hd : d ≤ k+1) :
    surv d r (2^k*q) = surv d r (2^k)^q := by
  induction k generalizing d r with
  | zero =>
    cases d with
    | zero => simp [surv]
    | succ d =>
      have h : d = 0 := by omega
      subst d
      simp [surv]
  | succ k ih =>
    cases d with
    | zero => simp [surv]
    | succ d =>
      have hbase : 2^(k+1) = 2*2^k := by rw [pow_succ]; ring
      have h1 : 2^(k+1)/2 = 2^k := by rw [hbase]; omega
      have h2 : (2^(k+1)*q)/2 = 2^k*q := by
        rw [hbase, mul_assoc]
        omega
      simp only [surv]
      rw [h1, h2, ih d (fun i => r (i+1)) (by omega), pow_mul, mul_pow]

def capMean (T : ℕ → ℝ) (K : ℕ) : ℝ := capAvg T K (fun j => (j:ℝ))
def capSecond (T : ℕ → ℝ) (K : ℕ) : ℝ := capAvg T K (fun j => (j:ℝ)^2)
def capVar (T : ℕ → ℝ) (K : ℕ) : ℝ := capSecond T K-(capMean T K)^2

lemma capMean_tail (T : ℕ → ℝ) (hT : T 0 = 1) (K : ℕ) :
    capMean T K = ∑ j ∈ range K, T (j+1) := by
  unfold capMean
  rw [capAvg_eq T hT]
  simp only [Nat.cast_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

lemma capSecond_tail (T : ℕ → ℝ) (hT : T 0 = 1) (K : ℕ) :
    capSecond T K = ∑ j ∈ range K, (2*(j:ℝ)+1)*T (j+1) := by
  unfold capSecond
  rw [capAvg_eq T hT]
  simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

lemma capMean_succ (T : ℕ → ℝ) (hT : T 0 = 1) (K : ℕ) :
    capMean T (K+1) = capMean T K+T (K+1) := by
  rw [capMean_tail T hT, capMean_tail T hT, Finset.sum_range_succ]

lemma capSecond_succ (T : ℕ → ℝ) (hT : T 0 = 1) (K : ℕ) :
    capSecond T (K+1) = capSecond T K+(2*(K:ℝ)+1)*T (K+1) := by
  rw [capSecond_tail T hT, capSecond_tail T hT, Finset.sum_range_succ]

theorem capMean_mass (T : ℕ → ℝ) (hT : T 0 = 1) (K : ℕ) :
    capMean T K = (∑ h ∈ range (K+1), T h)-1 := by
  induction K with
  | zero => simp [capMean, capAvg, hT]
  | succ K ih =>
    rw [capMean_succ T hT, ih]
    simp only [Finset.sum_range_succ]
    ring

theorem capSecond_mass (T : ℕ → ℝ) (hT : T 0 = 1) (K : ℕ) :
    capSecond T K = 2*(∑ h ∈ range (K+1), (h:ℝ)*T h)-
      (∑ h ∈ range (K+1), T h)+1 := by
  induction K with
  | zero => simp [capSecond, capAvg, hT]
  | succ K ih =>
    rw [capSecond_succ T hT, ih]
    simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    ring

lemma capMean_le_K (T : ℕ → ℝ) (hT : T 0 = 1) (ha : Antitone T) (K : ℕ) :
    capMean T K ≤ (K:ℝ) := by
  rw [capMean_tail T hT]
  calc
    _ ≤ ∑ j ∈ range K, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [hT] using ha (Nat.zero_le (j+1))
    _ = _ := by simp

/-- A larger cap increases the variance of this same survival law.
This is needed for a valid passage from finite capacities to an uncapped
comparison; it does not compare variances of unrelated stochastically
ordered laws. -/
theorem capVar_step (T : ℕ → ℝ) (hT : T 0 = 1) (ha : Antitone T)
    (hn : ∀ i, 0 ≤ T i) (K : ℕ) :
    capVar T K ≤ capVar T (K+1) := by
  have hm := capMean_le_K T hT ha K
  have h1 : T (K+1) ≤ 1 := by simpa only [hT] using ha (Nat.zero_le (K+1))
  have hh := mul_nonneg (hn (K+1))
    (show 0 ≤ 2*(K:ℝ)+1-2*capMean T K-T (K+1) by linarith)
  simp only [capVar]
  rw [capMean_succ T hT, capSecond_succ T hT]
  nlinarith only [hh]

end
#print axioms surv_add_block
#print axioms block_step
#print axioms surv_mul_block
#print axioms capSecond_mass
#print axioms capVar_step
end Swarm.BBFM7.MultiBitMoments
