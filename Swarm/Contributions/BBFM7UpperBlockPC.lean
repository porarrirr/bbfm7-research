import BBFM.Binary.PrefixBudget
import BBFM.Binary.UniformProducts
import BBFM.Binary.Unimodality.FiniteBases

open Polynomial Finset BinaryShape BinaryResearch BinaryUniformPower BinaryCertificate
namespace Swarm.BBFM7.UpperBlockPC

set_option maxHeartbeats 0

/-- A single Bernoulli factor fills all gaps in a source jump. -/
theorem jump_uniform (m : ℕ) :
    (1 + X : ℤ[X]) * jump m = uniform (2 * jumpLength m) := by
  rw [jump_geometric]
  have hgeom : (∑ r ∈ range (jumpLength m), (X : ℤ[X]) ^ (2 * r)) =
      (uniform (jumpLength m)).comp (X ^ 2) := by
    simp only [uniform, Polynomial.sum_comp, pow_comp, X_comp, ← pow_mul]
  rw [hgeom, uniform_double]

noncomputable def maskedBlock (m j r : ℕ) : ℤ[X] :=
  tailFactor m j * (1 + X)^r * (numB j).comp (X^2)

lemma maskedBlock_base (j r : ℕ) :
    maskedBlock j j r = (1 + X)^r * (numB j).comp (X^2) := by
  simp [maskedBlock, tailFactor_self]

lemma maskedBlock_step (m j r : ℕ) (hj : j ≤ m) (hr : 1 ≤ r) :
    maskedBlock (m+1) j r = maskedBlock m j (r-1) * uniform (2*jumpLength m) := by
  unfold maskedBlock
  rw [tailFactor_top_step m j hj, ← jump_uniform]
  have he : (1+X : ℤ[X])^r = (1+X)^(r-1)*(1+X) := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  rw [he]
  ring

/-- A block with enough Bernoulli factors is quantitatively log-concave.
Only power-concavity of the original half-index source is assumed. -/
theorem maskedBlock_pc (j m : ℕ) (hj : 2 ≤ j) (hjm : j ≤ m)
    (hpc : PowerConcave ((j : ℤ)-1) (numB j)) :
    ∀ r : ℕ, m ≤ r →
      ∃ d : ℕ, HasShape (maskedBlock m j r) d ∧
        0 < (maskedBlock m j r).coeff 0 ∧
        PowerConcave ((r : ℤ)-1) (maskedBlock m j r) := by
  induction m, hjm using Nat.le_induction with
  | base =>
    intro r hr
    rw [maskedBlock_base]
    have hpcast : ((j-1 : ℕ) : ℤ) = (j : ℤ)-1 := by omega
    have hshape := numB_shape j hj
    have hzero := numB_coeff_pos j hj 0 (by omega)
    have hpc' : PowerConcave ((j-1 : ℕ) : ℤ) (numB j) := by
      rw [hpcast]
      exact hpc
    have hmain := extended_refinement_powerConcave (numB j) (2*center j)
      (j-1) r (by omega) (center_degree_lower j) (by omega) hshape hzero hpc'
    have hs := binomial_comp_square_shape (numB j) (2*center j) r (by omega) hshape
    have hz : 0 < (((1+X)^r : ℤ[X])*(numB j).comp (X^2)).coeff 0 := by
      rw [mul_coeff_zero, comp_square_coeff]
      simpa [coeff_one_add_X_pow] using hzero
    exact ⟨_, hs, hz, hmain⟩
  | succ m hm ih =>
    intro r hr
    have hr1 : 1 ≤ r := by omega
    obtain ⟨d,hs,hz,hp⟩ := ih (r-1) (by omega)
    let Q := maskedBlock m j (r-1)
    let L := 2*jumpLength m
    have hL : 1 ≤ L := by dsimp [L]; have := jumpLength_pos m; omega
    have hparam : 1 ≤ (((r-1 : ℕ) : ℤ)-1) := by omega
    have hs' := uniform_product_shape Q d L hL hs hz
    have hz' : 0 < (Q * uniform L).coeff 0 := by
      rw [mul_coeff_zero, uniform_coeff, ite_eq_left (by omega : 0 < L), mul_one]
      exact hz
    have hp' := uniform_preserves_powerConcave Q d L _ hparam hL hs hz hp
    have hcast : (((r-1 : ℕ) : ℤ)-1)+1 = (r : ℤ)-1 := by omega
    rw [hcast] at hp'
    rw [maskedBlock_step m j r hm hr1]
    exact ⟨_, hs', hz', hp'⟩

/-- Every block in the upper half of the exact unrolled source recurrence
has the stronger power parameter 2j-1, conditional only on source PC at j. -/
theorem upper_sourceBlock_pc (m j : ℕ) (hj : 2 ≤ j) (hjm : j ≤ m)
    (hupper : m ≤ 2*j) (hpc : PowerConcave ((j : ℤ)-1) (numB j)) :
    PowerConcave (2*(j : ℤ)-1) (sourceBlock m j) := by
  obtain ⟨d,hs,hz,h⟩ := maskedBlock_pc j m hj hjm hpc (2*j) hupper
  simpa only [maskedBlock, sourceBlock, Nat.cast_mul, Nat.cast_ofNat] using h

/-- Removing one Bernoulli factor gives the corresponding residual block. -/
theorem upper_residualBlock_pc (m j : ℕ) (hj : 2 ≤ j) (hjm : j ≤ m)
    (hupper : m+1 ≤ 2*j) (hpc : PowerConcave ((j : ℤ)-1) (numB j)) :
    PowerConcave (2*(j : ℤ)-2) (maskedBlock m j (2*j-1)) := by
  obtain ⟨d,hs,hz,h⟩ := maskedBlock_pc j m hj hjm hpc (2*j-1) (by omega)
  have he : ((2*j-1 : ℕ) : ℤ)-1 = 2*(j : ℤ)-2 := by omega
  rwa [he] at h

lemma jump_three (m : ℕ) : (jump m).coeff 3 = 0 := by
  rw [jump_geometric, finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  have hn : 2*i ≠ 3 := by omega
  simp [coeff_X_pow, Ne.symm hn]

lemma tail_three (m j : ℕ) (hj : j ≤ m) : (tailFactor m j).coeff 3 = 0 := by
  induction m, hj using Nat.le_induction with
  | base => simp [tailFactor_self, coeff_one]
  | succ m hm ih =>
    obtain ⟨h0,h1,h2⟩ := tailFactor_low_coefficients m j hm
    rw [tailFactor_top_step m j hm]
    norm_num [coeff_mul, Nat.antidiagonal_succ, jump_coeff_zero,
      jump_coeff_one, jump_coeff_two, jump_three, h0, h1, h2, ih]

lemma block16_8_coeffs :
    (sourceBlock 16 8).coeff 1 = 160 ∧
    (sourceBlock 16 8).coeff 2 = 1334 ∧
    (sourceBlock 16 8).coeff 3 = 7744 := by
  obtain ⟨h0,h1,h2⟩ := tailFactor_low_coefficients 16 8 (by omega)
  have h3 := tail_three 16 8 (by omega)
  unfold sourceBlock
  rw [← Bases.numerator008]
  norm_num [coeff_mul, Nat.antidiagonal_succ, h0,h1,h2,h3, comp_square_coeff,
    coeff_one_add_X_pow, listPoly_coeff, Bases.p008]
  decide

lemma block16_16_coeffs :
    (sourceBlock 16 16).coeff 1 = 1152 ∧
    (sourceBlock 16 16).coeff 2 = 18266 ∧
    (sourceBlock 16 16).coeff 3 = 191680 := by
  unfold sourceBlock
  rw [tailFactor_self, one_mul, ← Bases.numerator016]
  norm_num [coeff_mul, Nat.antidiagonal_succ, comp_square_coeff,
    coeff_one_add_X_pow, listPoly_coeff, Bases.p016]
  decide

def mixedDefect (p a b c A B C : ℤ) : ℤ :=
  p*(2*b*B-a*C-A*c)-(b-a)*(C-B)-(B-A)*(c-b)

/-- Pairwise mixed power-concavity is too strong even within the upper
half of the exact source blocks. This does not refute the original target. -/
theorem negative_mixed_exact :
    mixedDefect 31 ((sourceBlock 16 8).coeff 1) ((sourceBlock 16 8).coeff 2)
      ((sourceBlock 16 8).coeff 3) ((sourceBlock 16 16).coeff 1)
      ((sourceBlock 16 16).coeff 2) ((sourceBlock 16 16).coeff 3) = -29830976 := by
  obtain ⟨ha,hb,hc⟩ := block16_8_coeffs
  obtain ⟨hA,hB,hC⟩ := block16_16_coeffs
  rw [ha,hb,hc,hA,hB,hC]
  norm_num [mixedDefect]

end Swarm.BBFM7.UpperBlockPC
