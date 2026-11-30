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

#print axioms paired_exceptional_blocks

end Swarm.BBFM7.PairedBlockGrowth
