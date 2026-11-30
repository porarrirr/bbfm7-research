import Swarm.Contributions.BBFM7SourceGrowth

/-!
# Growth of the paired exceptional source blocks

The zero block is sparse and does not itself satisfy the ordinary growth
bound.  Paired with the first block it has the exact positive mask
`2*(1+X+X^2)`, which is the first step of the aggregate upper envelope.
-/

open Polynomial Finset BinaryResearch BinaryShape BinaryUniformPower
open Swarm.BBFM7.BlockGrowth Swarm.BBFM7.SourceGrowth

namespace Swarm.BBFM7.PairedBlockGrowth

set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

lemma uniform_comp_square (L : ℕ) :
    (uniform L).comp (X^2) = ∑ r ∈ range L, (X : ℤ[X])^(2*r) := by
  simp only [uniform, Polynomial.sum_comp, pow_comp, X_comp, ← pow_mul]

lemma tailFactor_comp_square (m : ℕ) :
    tailFactor m 1 = (∏ i ∈ Ico 1 m, uniform (jumpLength i)).comp (X^2) := by
  unfold tailFactor
  rw [Polynomial.prod_comp]
  apply Finset.prod_congr rfl
  intro i hi
  rw [jump_geometric, uniform_comp_square]


lemma coeff_uniform_three_mul (R : ℤ[X]) (k : ℕ) :
    ((uniform 3)*R).coeff k =
      R.coeff k + (if 1 ≤ k then R.coeff (k-1) else 0) +
        (if 2 ≤ k then R.coeff (k-2) else 0) := by
  have hu3 : (uniform 3 : ℤ[X]) = 1+X+X^2 := by
    norm_num [uniform, Finset.sum_range_succ]
  rw [hu3,add_mul,add_mul,one_mul,coeff_add,coeff_add,coeff_X_pow_mul']
  by_cases h2 : 2 ≤ k
  · have h1 : 1 ≤ k := by omega
    cases k with
    | zero => omega
    | succ k => simp [coeff_X_mul]
  · have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl <;> simp [coeff_X_mul]


lemma comp_square_even_coeff (Q : ℤ[X]) (u : ℕ) :
    (Q.comp (X^2)).coeff (2*u) = Q.coeff u := by
  rw [comp_square_coeff]
  simp [Nat.mul_div_left u (by decide : 0 < 2)]

lemma comp_square_odd_coeff (Q : ℤ[X]) (u : ℕ) :
    (Q.comp (X^2)).coeff (2*u+1) = 0 := by
  rw [comp_square_coeff]
  simp

lemma growth_zero_one : Growth 0 (1 : ℤ[X]) := by
  apply (growth_iff_slack 0 (1 : ℤ[X])).mpr
  intro k
  simp [slack]


lemma tailUniform_properties (m : ℕ) (hm : 1 ≤ m) :
    (∀ k, 0 ≤ (∏ i ∈ Ico 1 m, uniform (jumpLength i)).coeff k) ∧
      Growth ((m : ℤ)-1) (∏ i ∈ Ico 1 m, uniform (jumpLength i)) := by
  obtain ⟨hn,hg⟩ := uniform_product_growth (1 : ℤ[X]) 0 (Ico 1 m) jumpLength
    (by intro k; rw [coeff_one]; split_ifs <;> norm_num) growth_zero_one
  have hc : ((Ico 1 m).card : ℤ) = (m : ℤ)-1 := by
    rw [Nat.card_Ico]
    omega
  rw [zero_add, hc] at hg
  have hn' : ∀ k, 0 ≤ (∏ i ∈ Ico 1 m, uniform (jumpLength i)).coeff k := by
    simpa using hn
  have hg' : Growth ((m : ℤ)-1) (∏ i ∈ Ico 1 m, uniform (jumpLength i)) := by
    simpa using hg
  exact ⟨hn', hg'⟩


lemma uniform_three_comp_even_coeff (Q : ℤ[X]) (u : ℕ) (hu : 1 ≤ u) :
    ((uniform 3)*(Q.comp (X^2))).coeff (2*u) =
      Q.coeff u + Q.coeff (u-1) := by
  rw [coeff_uniform_three_mul]
  have h1 : 1 ≤ 2*u := by omega
  have h2 : 2 ≤ 2*u := by omega
  simp [h1,h2]
  rw [show 2*u-1 = 2*(u-1)+1 by omega,
    show 2*u-2 = 2*(u-1) by omega,
    comp_square_even_coeff, comp_square_odd_coeff, comp_square_even_coeff]
  ring

lemma uniform_three_comp_even_prev_coeff (Q : ℤ[X]) (u : ℕ) (hu : 2 ≤ u) :
    ((uniform 3)*(Q.comp (X^2))).coeff (2*u-1) = Q.coeff (u-1) := by
  rw [coeff_uniform_three_mul]
  have h1 : 1 ≤ 2*u-1 := by omega
  have h2 : 2 ≤ 2*u-1 := by omega
  simp [h1,h2]
  rw [show 2*u-1 = 2*(u-1)+1 by omega,
    show 2*(u-1)+1-1 = 2*(u-1) by omega,
    show 2*(u-1)+1-2 = 2*(u-2)+1 by omega,
    comp_square_odd_coeff, comp_square_even_coeff, comp_square_odd_coeff]
  ring

lemma uniform_three_comp_odd_coeff (Q : ℤ[X]) (u : ℕ) (hu : 1 ≤ u) :
    ((uniform 3)*(Q.comp (X^2))).coeff (2*u+1) = Q.coeff u := by
  rw [coeff_uniform_three_mul]
  have h1 : 1 ≤ 2*u+1 := by omega
  have h2 : 2 ≤ 2*u+1 := by omega
  simp [h1,h2]
  rw [comp_square_odd_coeff Q u, comp_square_even_coeff Q u,
    show 2*u-1 = 2*(u-1)+1 by omega, comp_square_odd_coeff]
  ring

lemma uniform_three_comp_odd_prev_coeff (Q : ℤ[X]) (u : ℕ) (hu : 2 ≤ u) :
    ((uniform 3)*(Q.comp (X^2))).coeff (2*u) =
      Q.coeff u + Q.coeff (u-1) :=
  uniform_three_comp_even_coeff Q u (by omega)

theorem paired_exceptional_blocks (m : ℕ) (hm : 1 ≤ m) :
    sourceBlock m 0 + sourceBlock m 1 =
      (2 : ℤ[X])*(uniform 3)*
        (∏ i ∈ Ico 1 m, uniform (jumpLength i)).comp (X^2) := by
  have h0 : sourceBlock m 0 = tailFactor m 0 := by
    simp [sourceBlock, numB_zero]
  have h1 : sourceBlock m 1 = tailFactor m 1*(1+X)^2 := by
    have hn : numB 1 = 1 := by simpa [numB_zero] using numB_odd 0
    simp [sourceBlock, hn]
  have ht : tailFactor m 0 = (1+X^2)*tailFactor m 1 := by
    rw [tailFactor_step m 0 (by omega)]
    rw [show (0:ℕ)+1=1 by rfl]
    rw [show jump 0 = 1+X^2 by simpa using jump_even_index 0]
  rw [h0,h1,ht,tailFactor_comp_square]
  have hu3 : (uniform 3 : ℤ[X]) = 1+X+X^2 := by
    norm_num [uniform, Finset.sum_range_succ]
  rw [hu3]
  ring_nf

theorem uniform_three_comp_even_ratio (Q : ℤ[X]) (m u : ℕ) (hm : 1 ≤ m) (hu : 2 ≤ u)
    (hQ : ∀ k, 0 ≤ Q.coeff k) (hg : Growth ((m : ℤ)-1) Q) :
    (2*(u : ℤ))*((uniform 3)*(Q.comp (X^2))).coeff (2*u) ≤
      (2*(m : ℤ)+2*(2*(u : ℤ)))*((uniform 3)*(Q.comp (X^2))).coeff (2*u-1) := by
  rw [uniform_three_comp_even_coeff Q u (by omega),
    uniform_three_comp_even_prev_coeff Q u hu]
  have hh := hg (u-1)
  have hcast : (((u-1 : ℕ) : ℤ)) = (u : ℤ)-1 := by omega
  have hu1 : u-1+1 = u := by omega
  rw [hu1,hcast] at hh
  have hp := hQ (u-1)
  nlinarith only [hh,hp]

theorem uniform_three_comp_odd_ratio (Q : ℤ[X]) (m u : ℕ) (hm : 1 ≤ m) (hu : 2 ≤ u)
    (hQ : ∀ k, 0 ≤ Q.coeff k) :
    ((2*(u : ℤ))+1)*((uniform 3)*(Q.comp (X^2))).coeff (2*u+1) ≤
      (2*(m : ℤ)+2*((2*(u : ℤ))+1))*((uniform 3)*(Q.comp (X^2))).coeff (2*u) := by
  rw [uniform_three_comp_odd_coeff Q u (by omega),
    uniform_three_comp_even_coeff Q u (by omega)]
  have hu0 := hQ u
  have hp := hQ (u-1)
  nlinarith only [hu0,hp]

/-- The paired exceptional blocks satisfy the aggregate upper-ratio scale. -/
theorem paired_exceptional_ratio (m t : ℕ) (hm : 4 ≤ m) (ht : 4 ≤ t) :
    (t : ℤ)*(sourceBlock m 0 + sourceBlock m 1).coeff t ≤
      (2*(m : ℤ)+2*(t : ℤ))*(sourceBlock m 0 + sourceBlock m 1).coeff (t-1) := by
  let Q : ℤ[X] := ∏ i ∈ Ico 1 m, uniform (jumpLength i)
  obtain ⟨hn,hg⟩ := tailUniform_properties m (by omega)
  have hid := paired_exceptional_blocks m (by omega)
  have hcoeff : ∀ r : ℕ,
      (sourceBlock m 0 + sourceBlock m 1).coeff r =
        2*((uniform 3)*(Q.comp (X^2))).coeff r := by
    intro r
    have hr := congrArg (fun P : ℤ[X] => P.coeff r) hid
    rw [coeff_add] at hr
    rw [mul_assoc] at hr
    rw [coeff_ofNat_mul] at hr
    rw [coeff_add]
    exact hr
  rcases Nat.even_or_odd' t with ⟨u,rfl|rfl⟩
  · have hu : 2 ≤ u := by omega
    rw [hcoeff (2*u), hcoeff (2*u-1)]
    have hh := uniform_three_comp_even_ratio Q m u (by omega) hu hn hg
    push_cast
    nlinarith only [hh]
  · have hu : 2 ≤ u := by omega
    rw [hcoeff (2*u+1), show 2*u+1-1 = 2*u by omega, hcoeff (2*u)]
    have hh := uniform_three_comp_odd_ratio Q m u (by omega) hu hn
    push_cast
    nlinarith only [hh]

#print axioms paired_exceptional_ratio

#print axioms paired_exceptional_blocks

end Swarm.BBFM7.PairedBlockGrowth
