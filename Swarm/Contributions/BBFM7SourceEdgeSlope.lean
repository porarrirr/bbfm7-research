import Swarm.Contributions.BBFM7PairedKernelSlope
import Swarm.Contributions.BBFM7SlopeEdgeBudget
import Swarm.Contributions.BBFM7SourceGrowth

open Polynomial Finset BinaryResearch BinaryShape
open Swarm.BBFM7.BlockGrowth Swarm.BBFM7.BlockContraction
open Swarm.BBFM7.SourceGrowth Swarm.BBFM7DoublePC

namespace Swarm.BBFM7.SourceEdgeSlope

noncomputable section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

def firstPair (Q : ℤ[X]) : ℤ[X] :=
  C (2 : ℤ) * (Q.comp (X^2) + X^1*Q.comp (X^2) + X^2*Q.comp (X^2))

private lemma dyadic_even (Q : ℤ[X]) (u : ℕ) :
    (Q.comp (X^2)).coeff (2*u) = Q.coeff u := by
  rw [comp_square_coeff]
  simp [Nat.mul_div_left u (by decide : 0 < 2)]

private lemma dyadic_odd (Q : ℤ[X]) (u : ℕ) :
    (Q.comp (X^2)).coeff (2*u+1) = 0 := by
  rw [comp_square_coeff]
  simp

private lemma pair_zero (Q : ℤ[X]) : (firstPair Q).coeff 0 = 2*Q.coeff 0 := by
  have h := dyadic_even Q 0
  norm_num at h
  simp [firstPair, coeff_C_mul, coeff_add, coeff_X_pow_mul', h]

private lemma pair_even (Q : ℤ[X]) (u : ℕ) :
    (firstPair Q).coeff (2*(u+1)) = 2*(Q.coeff (u+1)+Q.coeff u) := by
  simp only [firstPair, coeff_C_mul, coeff_add, coeff_X_pow_mul']
  rw [if_pos (by omega : 1 ≤ 2*(u+1)), if_pos (by omega : 2 ≤ 2*(u+1)),
    show 2*(u+1)-1=2*u+1 by omega, show 2*(u+1)-2=2*u by omega,
    dyadic_even, dyadic_odd, dyadic_even]
  ring

private lemma pair_odd (Q : ℤ[X]) (u : ℕ) :
    (firstPair Q).coeff (2*u+1) = 2*Q.coeff u := by
  cases u with
  | zero =>
    have he := dyadic_even Q 0
    have ho := dyadic_odd Q 0
    norm_num at he ho
    norm_num [firstPair, coeff_C_mul, coeff_add, coeff_X_pow_mul', he, ho]
  | succ u =>
    simp only [firstPair, coeff_C_mul, coeff_add, coeff_X_pow_mul']
    rw [if_pos (by omega : 1 ≤ 2*(u+1)+1),
      if_pos (by omega : 2 ≤ 2*(u+1)+1),
      show 2*(u+1)+1-1=2*(u+1) by omega,
      show 2*(u+1)+1-2=2*u+1 by omega,
      dyadic_odd, dyadic_even, dyadic_odd]
    ring

/-- The exceptional sparse block must be paired with the next block.
The pair satisfies a common upper growth bound without any LC premise. -/
theorem firstPair_upper (m : ℕ) (Q : ℤ[X])
    (hQ : ∀ i, 0 ≤ Q.coeff i) (hg : Growth ((m : ℤ)-1) Q) (k : ℕ) :
    ((k : ℤ)+1)*(firstPair Q).coeff (k+1) ≤
      (2*(m : ℤ)+2*((k : ℤ)+1))*(firstPair Q).coeff k := by
  rcases Nat.even_or_odd' k with ⟨u, hu | hu⟩
  · rw [hu]
    cases u with
    | zero =>
      norm_num only [mul_zero, Nat.cast_zero, zero_add, one_mul]
      have h := pair_odd Q 0
      norm_num at h
      rw [h, pair_zero]
      nlinarith only [hQ 0, mul_nonneg (show 0 ≤ (m : ℤ) by positivity) (hQ 0)]
    | succ u =>
      rw [pair_odd, pair_even]
      push_cast
      have h1 := mul_nonneg (show 0 ≤ 2*(m : ℤ)+4*(u : ℤ)+6 by positivity) (hQ u)
      have h2 := mul_nonneg (show 0 ≤ 2*(m : ℤ)+2*(u : ℤ)+3 by positivity) (hQ (u+1))
      nlinarith only [h1,h2]
  · rw [hu, show 2*u+1+1=2*(u+1) by omega, pair_even, pair_odd]
    push_cast
    nlinarith only [hg u,hQ u]

lemma zero_blocks_upper (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    ((k : ℤ)+1)*(sourceBlock m 0 + sourceBlock m 1).coeff (k+1) ≤
      (2*(m : ℤ)+2*((k : ℤ)+1))*(sourceBlock m 0 + sourceBlock m 1).coeff k := by
  have hg0 : Growth 0 (numB 0) := by
    apply (growth_iff_slack 0 (numB 0)).mpr
    rw [numB_zero]
    intro j
    simp [slack]
  have hp := uniform_product_growth (numB 0) 0 (Ico 1 m) jumpLength (numB_nonneg _) hg0
  have hc : ((Ico 1 m).card : ℤ)=(m : ℤ)-1 := by
    rw [Nat.card_Ico]
    omega
  have hn : ∀ i, 0 ≤ (lowerCore m 0).coeff i := by
    simpa only [lowerCore,zero_add] using hp.1
  have hg : Growth ((m : ℤ)-1) (lowerCore m 0) := by
    simpa only [lowerCore,zero_add,hc] using hp.2
  have h := evenCore_blocks m 0 (by omega) (by decide : Even (0:ℕ))
  have he : sourceBlock m 0 + sourceBlock m 1 = firstPair (lowerCore m 0) := by
    rw [h.1,h.2]
    simp only [evenCore,zero_mul,pow_zero,one_mul,firstPair,pow_one,C_ofNat]
    ring
  rw [he]
  exact firstPair_upper m _ hn hg k

/-- Growth bounds for the literal prefix of source blocks. -/
theorem prefix_upper (m : ℕ) (hm : 2 ≤ m)
    (hpc : ∀ i : ℕ, 6 ≤ i → i ≤ m → PowerConcave (2*(i : ℤ)-1) (numB i))
    (n : ℕ) (hn : 2 ≤ n) (hnm : n ≤ m) (k : ℕ) :
    ((k : ℤ)+1)*(∑ j ∈ range n, sourceBlock m j).coeff (k+1) ≤
      (2*(m : ℤ)+2*((k : ℤ)+1))*(∑ j ∈ range n, sourceBlock m j).coeff k := by
  induction n, hn using Nat.le_induction with
  | base =>
    simpa [sum_range_succ] using zero_blocks_upper m hm k
  | succ n hn ih =>
    have hprev := ih (by omega)
    have hg := block_growth m n (by omega) (by omega)
      (source_growth_of_induction m hpc n (by omega) (by omega))
    have ht := (hg k).trans (mul_le_mul_of_nonneg_right
      (show 2*(m : ℤ)+(k : ℤ) ≤ 2*(m : ℤ)+2*((k : ℤ)+1) by omega)
      (sourceBlock_nonneg m n k))
    rw [sum_range_succ, coeff_add, coeff_add]
    nlinarith only [hprev,ht]

theorem geometric_upper (m : ℕ) (hm : 2 ≤ m)
    (hpc : ∀ i : ℕ, 6 ≤ i → i ≤ m → PowerConcave (2*(i : ℤ)-1) (numB i))
    (k : ℕ) :
    let A := jump (m-1)*numB (2*(m-1))
    ((k : ℤ)+1)*A.coeff (k+1) ≤ (2*(m : ℤ)+2*((k : ℤ)+1))*A.coeff k := by
  have he := sourceBlock_prefix m (m-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega), tailFactor_step m (m-1) (by omega),
    Nat.sub_add_cancel (show 1 ≤ m by omega), tailFactor_self, mul_one] at he
  simpa only [he] using prefix_upper m hm hpc m hm le_rfl k

end

#print axioms geometric_upper
end Swarm.BBFM7.SourceEdgeSlope
