import Swarm.Contributions.BBFM7BlockContraction

/-!
First-moment control of the lag in the actual recurrence mixture.
Only the coefficientwise two-step contraction and monotonicity are used.
-/

open Finset Polynomial BinaryResearch BinaryShape
open Swarm.BBFM7.BlockContraction

namespace Swarm.BBFM7.BlockLag

lemma sum_range_lag (f : ℕ → ℤ) (m : ℕ) :
    (∑ j ∈ range m, ∑ i ∈ range (j+1), f i) =
      ∑ i ∈ range m, ((m : ℤ)-(i : ℤ))*f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    have he : (∑ i ∈ range m, (((m+1 : ℕ) : ℤ)-(i : ℤ))*f i) =
        (∑ i ∈ range m, ((m : ℤ)-(i : ℤ))*f i) + ∑ i ∈ range m, f i := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      push_cast
      ring
    rw [sum_range_succ (f := fun i => (((m+1 : ℕ) : ℤ)-(i : ℤ))*f i)]
    rw [he]
    push_cast
    ring

/-- Geometric-tail estimate with at most eight initial blocks not subject to the contraction. -/
theorem lag_bound (m : ℕ) (k : ℤ) (f : ℕ → ℤ)
    (hk : 0 ≤ k) (hf : ∀ i, 0 ≤ f i)
    (hmono : ∀ i j, i ≤ j → j < m → f i ≤ f j)
    (hstep : ∀ i, 6 ≤ i → i+2 < m →
      ((m : ℤ)+2*k)*f i ≤ ((m : ℤ)+k)*f (i+2)) :
    k*(∑ i ∈ range m, ((m : ℤ)-(i : ℤ))*f i) ≤
      (2*(m : ℤ)+8*k)*(∑ i ∈ range m, f i) := by
  cases m with
  | zero => simp
  | succ n =>
    have hbound (j : ℕ) (hj : j < n+1) :
        k*(∑ i ∈ range (j+1), f i) ≤ (2*((n+1 : ℕ) : ℤ)+8*k)*f j := by
      -- For a finite sequence prove the same prefix estimate by strong
      -- induction; no extrapolation past the last actual block is needed.
      induction j using Nat.strong_induction_on with
      | h j ih =>
        by_cases hs : j ≤ 7
        · have hsum : (∑ i ∈ range (j+1), f i) ≤ ∑ _i ∈ range (j+1), f j := by
            apply sum_le_sum
            intro i hi
            exact hmono i j (by have := mem_range.mp hi; omega) hj
          have hsum' : (∑ i ∈ range (j+1), f i) ≤ 8*f j := by
            apply hsum.trans
            simp only [sum_const, card_range, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by omega : ((j+1 : ℕ) : ℤ) ≤ 8) (hf j)
          have h := mul_le_mul_of_nonneg_left hsum' hk
          have hn : 0 ≤ ((n+1 : ℕ) : ℤ)*f j := mul_nonneg (by positivity) (hf j)
          nlinarith only [h,hn]
        · have hj2 : j-2+2=j := by omega
          have hb := ih (j-2) (by omega) (by omega)
          have ht := hstep (j-2) (by omega) (by omega)
          rw [hj2] at ht
          have hn := sub_nonneg.mpr (hmono (j-2) j (by omega) hj)
          have htail : 2*k*f j ≤ (2*((n+1 : ℕ) : ℤ)+8*k)*(f j-f (j-2)) := by
            nlinarith only [ht,mul_nonneg hk hn]
          have hmid := mul_le_mul_of_nonneg_left (hmono (j-1) j (by omega) hj) hk
          have hsum : (∑ i ∈ range (j+1), f i) =
              (∑ i ∈ range (j-2+1), f i)+f (j-1)+f j := by
            rw [sum_range_succ]
            have he : (∑ i ∈ range j, f i) =
                (∑ i ∈ range (j-2+1), f i)+f (j-1) := by
              have hj' : j-1+1=j := by omega
              calc
                _ = ∑ i ∈ range (j-1+1), f i := by rw [hj']
                _ = _ := by rw [sum_range_succ, show j-2+1=j-1 by omega]
            rw [he]
          rw [hsum]
          nlinarith only [hb,htail,hmid]
    rw [← sum_range_lag, mul_sum, mul_sum]
    exact sum_le_sum fun j hj => hbound j (mem_range.mp hj)

/-- Directly on the recurrence blocks: the weighted mass of the deficit
m-i is small compared with the full geometric summand. -/
theorem source_block_lag (m k : ℕ) (hk : 1 ≤ k) (hkc : k ≤ center (2*m))
    (hpc : ∀ i : ℕ, 6 ≤ i → i < m → Even i →
      PowerConcave (2*(i : ℤ)-1) (numB i)) :
    (k : ℤ)*(∑ i ∈ range m, ((m : ℤ)-(i : ℤ))*(sourceBlock m i).coeff k) ≤
      (2*(m : ℤ)+8*(k : ℤ))*(∑ i ∈ range m, (sourceBlock m i).coeff k) := by
  apply lag_bound m (k : ℤ) (fun i => (sourceBlock m i).coeff k) (by positivity)
    (sourceBlock_nonneg m · k)
  · intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      exact (ih (by omega)).trans (sourceBlock_mono m j (by omega) k)
  · intro i hi him
    rcases Nat.even_or_odd' i with ⟨a,ha|ha⟩
    · have he : Even i := by rw [ha]; exact even_two_mul a
      exact (even_block_contraction m i k (by omega) (by omega) he hk hkc
        (hpc i hi (by omega) he)).trans
        (mul_le_mul_of_nonneg_left (sourceBlock_mono m (i+1) (by omega) k) (by positivity))
    · have he : Even (i+1) := by
        rw [show i+1=2*(a+1) by omega]
        exact even_two_mul (a+1)
      exact (mul_le_mul_of_nonneg_left (sourceBlock_mono m i (by omega) k) (by positivity)).trans
        (even_block_contraction m (i+1) k (by omega) (by omega) he hk hkc
          (hpc (i+1) (by omega) (by omega) he))

#print axioms source_block_lag
end Swarm.BBFM7.BlockLag
