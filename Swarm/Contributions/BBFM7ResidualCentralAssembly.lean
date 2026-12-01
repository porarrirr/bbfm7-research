import Swarm.Contributions.BBFM7ResidualCentralBlocks

open Polynomial Finset BinaryShape BinaryResearch
open Swarm.BBFM7.MassNormalization Swarm.BBFM7.ResidualCentralBlocks
namespace Swarm.BBFM7.ResidualCentralAssembly

noncomputable def upperResidual (m j : ℕ) : ℤ[X] :=
  ∑ i ∈ Ico (j+1) (m+1), residualBlock m i

noncomputable def prefixError (m j : ℕ) : ℤ[X] :=
  residual (2*m) - upperResidual m j

lemma split_blocks (m j l : ℕ) (hj : j ≤ l) :
    (∑ i ∈ range (l+1), sourceBlock m i) =
      (∑ i ∈ range (j+1), sourceBlock m i) +
        ∑ i ∈ Ico (j+1) (l+1), sourceBlock m i := by
  exact (sum_range_add_sum_Ico (sourceBlock m)
    (show j+1≤l+1 by omega)).symm

lemma prefixError_mul (m j : ℕ) (hj : j ≤ m) :
    (1+X)*prefixError m j = prefixNumerator m j -
      C ((-1 : ℤ)^center (2*m)*amplitude (2*m))*X^center (2*m) := by
  unfold prefixError
  rw [mul_sub, residual_identity, upperResidual, mul_sum]
  have he : (∑ i ∈ Ico (j+1) (m+1), (1+X)*residualBlock m i) =
      ∑ i ∈ Ico (j+1) (m+1), sourceBlock m i := by
    apply sum_congr rfl
    intro i hi
    exact residualBlock_mul m i (by have hh := mem_Ico.mp hi; omega)
  rw [he, numB_unrolled, split_blocks m j m hj, ← prefixNumerator_eq_blocks m j hj]
  ring

lemma prefix_nonneg (m j k : ℕ) : 0 ≤ (prefixNumerator m j).coeff k :=
  coeff_mul_nonneg _ _ (tailFactor_nonneg m j) (numB_nonneg (2*j)) k

lemma partial_mass_le_eval (P : ℤ[X]) (hn : ∀ k : ℕ, 0 ≤ P.coeff k) (k : ℕ) :
    (∑ i ∈ range (k+1), P.coeff i) ≤ P.eval 1 := by
  have he : P.eval 1 = ∑ i ∈ range (P.natDegree+1), P.coeff i := by
    rw [Polynomial.eval_eq_sum_range]
    simp
  rw [he]
  by_cases hk : k ≤ P.natDegree
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by
      intro i hi _
      exact hn i)
  · have hs : (∑ i ∈ range (P.natDegree+1), P.coeff i) =
        ∑ i ∈ range (k+1), P.coeff i := by
      apply sum_subset (range_mono (by omega))
      intro i hi hnmem
      apply coeff_eq_zero_of_natDegree_lt
      simp only [mem_range] at hnmem
      omega
    rw [hs]

lemma prefixError_coeff_step (m j k : ℕ) (hj : j ≤ m)
    (hk : k < center (2*m)) :
    (prefixError m j).coeff k + intCoeff (prefixError m j) ((k:ℤ)-1) =
      (prefixNumerator m j).coeff k := by
  have he := congrArg (fun P : ℤ[X] => intCoeff P (k:ℤ)) (prefixError_mul m j hj)
  rw [intCoeff_one_add_X_mul, intCoeff_nat, intCoeff_nat, coeff_sub] at he
  have hzero :
      (C ((-1 : ℤ)^center (2*m)*amplitude (2*m))*X^center (2*m) : ℤ[X]).coeff k = 0 := by
    rw [coeff_C_mul, coeff_X_pow]
    have hne : k ≠ center (2*m) := by omega
    simp [hne]
  rw [hzero, sub_zero] at he
  exact he

/-- The low prefix need not be unimodal after division by 1+X.
Its alternating partial sums are nevertheless controlled by its exact mass. -/
lemma prefixError_partial_bound (m j k : ℕ) (hj : j ≤ m)
    (hk : k < center (2*m)) :
    -(∑ i ∈ range (k+1), (prefixNumerator m j).coeff i) ≤
      (prefixError m j).coeff k ∧
      (prefixError m j).coeff k ≤ ∑ i ∈ range (k+1), (prefixNumerator m j).coeff i := by
  induction k with
  | zero =>
    have h := prefixError_coeff_step m j 0 hj hk
    norm_num [intCoeff] at h ⊢
    have hn := prefix_nonneg m j 0
    omega
  | succ k ih =>
    obtain ⟨hlo,hhi⟩ := ih (by omega)
    have h := prefixError_coeff_step m j (k+1) hj hk
    rw [show ((k+1:ℕ):ℤ)-1=(k:ℤ) by omega, intCoeff_nat] at h
    rw [sum_range_succ]
    have hn := prefix_nonneg m j (k+1)
    omega

lemma prefixError_mass_bound (m j k : ℕ) (hj : j ≤ m)
    (hk : k < center (2*m)) :
    -(A m * 5^j) ≤ (prefixError m j).coeff k ∧
      (prefixError m j).coeff k ≤ A m * 5^j := by
  obtain ⟨hl,hh⟩ := prefixError_partial_bound m j k hj hk
  have h := (partial_mass_le_eval (prefixNumerator m j) (prefix_nonneg m j) k).trans
    (prefix_mass_le m j hj)
  constructor <;> omega

lemma prefixError_curvature_bound (m j k : ℕ) (hj : j ≤ m)
    (hk : 1 ≤ k) (hkc : k+1 < center (2*m)) :
    -(4*A m*5^j) ≤ curvature (prefixError m j) k := by
  have hl := prefixError_mass_bound m j (k-1) hj (by omega)
  have hh := prefixError_mass_bound m j k hj (by omega)
  have hr := prefixError_mass_bound m j (k+1) hj hkc
  unfold curvature
  rw [show (k:ℤ)-1=((k-1:ℕ):ℤ) by omega,
    show (k:ℤ)+1=((k+1:ℕ):ℤ) by omega]
  simp only [intCoeff_nat]
  nlinarith only [hl.2, hh.1, hr.2]

lemma curvature_sum {ι : Type*} (S : Finset ι) (f : ι → ℤ[X]) (z : ℤ) :
    curvature (∑ i ∈ S, f i) z = ∑ i ∈ S, curvature (f i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [curvature, intCoeff]
  | @insert i S hi ih =>
    rw [sum_insert hi, curvature_add, ih, sum_insert hi]

lemma curvature_upperResidual (m u : ℕ) (hm : 1024 ≤ m)
    (hu : 64*(u+1)^2 ≤ m) :
    curvature (residualBlock m m) ((center (2*m):ℤ)-1-u) ≤
      curvature (upperResidual m (m/2)) ((center (2*m):ℤ)-1-u) := by
  unfold upperResidual
  rw [curvature_sum]
  exact Finset.single_le_sum
    (fun i hi => by
      have hb := mem_Ico.mp hi
      exact residualBlock_central_curvature m i u hm (by omega) (by omega) hu)
    ((mem_Ico.mpr (by omega : m/2+1 ≤ m ∧ m < m+1)) : m ∈ Ico (m/2+1) (m+1))

/-- Once the top residual block pays the prefix mass, every other upper
block helps. This reduction does not require the reverse-variation condition. -/
theorem residual_central_of_margin (m u : ℕ) (hm : 1024 ≤ m) (hu : 1 ≤ u)
    (hb : 64*(u+1)^2 ≤ m)
    (hmargin : 4*A m*5^(m/2) ≤ curvature (residualBlock m m) ((center (2*m):ℤ)-1-u)) :
    0 ≤ curvature (residual (2*m)) ((center (2*m):ℤ)-1-u) := by
  have hwindow := center_window (2*m) (by omega)
  have hlow : u+1 ≤ (u+1)^2 := by nlinarith [Nat.zero_le u]
  have hsmall : u+1 ≤ m := by omega
  let k := center (2*m)-1-u
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hkc : k+1 < center (2*m) := by dsimp [k]; omega
  have hz : (k:ℤ)=(center (2*m):ℤ)-1-u := by dsimp [k]; omega
  have he := prefixError_curvature_bound m (m/2) k (by omega) hk hkc
  rw [hz] at he
  have hs := curvature_upperResidual m u hm hb
  have hsplit : residual (2*m) = prefixError m (m/2) + upperResidual m (m/2) := by
    unfold prefixError
    ring
  -- Rewrite only the polynomial in the curvature goal, not the
  -- residual appearing inside the auxiliary definitions.
  calc
    0 ≤ curvature (prefixError m (m/2)) ((center (2*m):ℤ)-1-u) +
        curvature (upperResidual m (m/2)) ((center (2*m):ℤ)-1-u) := by linarith
    _ = curvature (residual (2*m)) ((center (2*m):ℤ)-1-u) := by
      rw [← curvature_add, ← hsplit]

#print axioms prefixError_mul
#print axioms prefixError_mass_bound
#print axioms residual_central_of_margin
end Swarm.BBFM7.ResidualCentralAssembly
