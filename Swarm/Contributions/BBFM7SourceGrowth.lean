import Swarm.Contributions.BBFM7BlockLag
import Swarm.Contributions.BBFM7DoublePC

/-!
The source-block mixture has common upper ratio bounds and a lower
ratio bound with a lag term.  The lag is estimated in BlockLag.
-/
open Polynomial Finset BinaryResearch BinaryShape BinaryUniformPower BinaryCertificate
open Swarm.BBFM7.BlockGrowth Swarm.BBFM7.BlockContraction Swarm.BBFM7.BlockLag

namespace Swarm.BBFM7.SourceGrowth
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

lemma growth_mul (p q : ℤ) (P Q : ℤ[X])
    (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k)
    (hp : Growth p P) (hq : Growth q Q) : Growth (p+q) (P*Q) := by
  apply (growth_iff_slack _ _).mpr
  have he : slack (p+q) (P*Q) = slack p P*Q+P*slack q Q := by
    simp only [slack, C_add, derivative_mul]
    ring
  intro k
  rw [he,coeff_add]
  exact add_nonneg
    (coeff_mul_nonneg _ _ ((growth_iff_slack _ _).mp hp) hQ k)
    (coeff_mul_nonneg _ _ hP ((growth_iff_slack _ _).mp hq) k)

lemma growth_mono (p q : ℤ) (P : ℤ[X]) (hpq : p ≤ q)
    (hP : ∀ k, 0 ≤ P.coeff k) (h : Growth p P) : Growth q P := by
  intro k
  exact (h k).trans (mul_le_mul_of_nonneg_right (by linarith) (hP k))

lemma uniform_nonnegative (L : ℕ) (k : ℕ) : 0 ≤ (uniform L).coeff k := by
  rw [uniform_coeff]
  split_ifs <;> norm_num

lemma uniform_growth (L : ℕ) : Growth 1 (uniform L) := by
  intro k
  rw [uniform_coeff,uniform_coeff]
  split_ifs <;> omega

/-- Multiplying by ordinary uniform factors adds one growth dimension per
factor, without a shape or a curvature hypothesis. -/
lemma uniform_product_growth (P : ℤ[X]) (p : ℤ) (s : Finset ℕ) (L : ℕ → ℕ)
    (hP : ∀ k, 0 ≤ P.coeff k) (hp : Growth p P) :
    (∀ k, 0 ≤ (P * ∏ i ∈ s, uniform (L i)).coeff k) ∧
    Growth (p+(s.card : ℤ)) (P * ∏ i ∈ s, uniform (L i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using And.intro hP hp
  | @insert i s hi ih =>
    rw [prod_insert hi, show P*(uniform (L i)*∏ j ∈ s, uniform (L j)) =
      (P*∏ j ∈ s, uniform (L j))*uniform (L i) by ring]
    constructor
    · exact coeff_mul_nonneg _ _ ih.1 (uniform_nonnegative _)
    · have h : Growth (p + (s.card : ℤ) + 1) ((P * ∏ j ∈ s, uniform (L j)) * uniform (L i)) :=
        growth_mul _ 1 _ _ ih.1 (uniform_nonnegative _) ih.2 (uniform_growth _)
      simpa only [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_assoc] using h

lemma source_growth_small (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 5) :
    Growth (2*(i : ℤ)) (numB i) := by
  have h2 : Growth 4 (numB 2) := by
    intro k
    rw [← Bases.numerator002,listPoly_coeff,listPoly_coeff]
    by_cases hk : k ≤ 2
    · interval_cases k <;> norm_num [Bases.p002]
    · have h0 : Bases.p002[k]?.getD 0 = 0 := by
        rw [List.getElem?_eq_none (by simp [Bases.p002]; omega)]
        rfl
      have h1 : Bases.p002[k+1]?.getD 0 = 0 := by
        rw [List.getElem?_eq_none (by simp [Bases.p002]; omega)]
        rfl
      simp [h0,h1]
  have h4 : Growth 8 (numB 4) := by
    intro k
    rw [← Bases.numerator004,listPoly_coeff,listPoly_coeff]
    by_cases hk : k ≤ 8
    · interval_cases k <;> norm_num [Bases.p004]
    · have h0 : Bases.p004[k]?.getD 0 = 0 := by
        rw [List.getElem?_eq_none (by simp [Bases.p004]; omega)]
        rfl
      have h1 : Bases.p004[k+1]?.getD 0 = 0 := by
        rw [List.getElem?_eq_none (by simp [Bases.p004]; omega)]
        rfl
      simp [h0,h1]
  interval_cases i
  · have h1 : numB 1 = 1 := by simpa [numB_zero] using numB_odd 0
    rw [h1]
    intro k
    cases k with
    | zero => simp [coeff_one]
    | succ k => simp [coeff_one]
  · simpa using h2
  · have he : numB 3 = numB 2 := numB_odd 1
    rw [he]
    exact growth_mono _ _ _ (by norm_num) (numB_nonneg _) h2
  · simpa using h4
  · have he : numB 5 = numB 4 := numB_odd 2
    rw [he]
    exact growth_mono _ _ _ (by norm_num) (numB_nonneg _) h4

lemma source_growth_of_induction (m : ℕ)
    (hpc : ∀ i : ℕ, 6 ≤ i → i ≤ m → PowerConcave (2*(i : ℤ)-1) (numB i))
    (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) : Growth (2*(i : ℤ)) (numB i) := by
  by_cases hs : i ≤ 5
  · exact source_growth_small i hi hs
  · have h := growth_of_pc _ _ _ (by omega) (numB_shape i (by omega))
      (numB_coeff_pos i (by omega) 0 (by omega)) (hpc i (by omega) him)
    convert h using 1 <;> ring

noncomputable def core (m i : ℕ) : ℤ[X] :=
  numB i * ∏ j ∈ Ico i m, uniform (jumpLength j)

lemma block_core (m i : ℕ) :
    sourceBlock m i = (1+X)^(2*i)*(core m i).comp (X^2) := by
  unfold core sourceBlock tailFactor
  rw [mul_comp,Polynomial.prod_comp]
  have he : (∏ j ∈ Ico i m, (uniform (jumpLength j)).comp (X^2)) =
      ∏ j ∈ Ico i m, jump j := by
    apply prod_congr rfl
    intro j hj
    rw [jump_geometric]
    simp only [uniform, Polynomial.sum_comp, pow_comp, X_comp, ← pow_mul]
  rw [he]
  ring

theorem block_growth (m i : ℕ) (hi : 1 ≤ i) (him : i ≤ m)
    (hg : Growth (2*(i : ℤ)) (numB i)) :
    Growth (2*(m : ℤ)) (sourceBlock m i) := by
  obtain ⟨hn,h⟩ := uniform_product_growth (numB i) (2*(i : ℤ))
    (Ico i m) jumpLength (numB_nonneg _) hg
  have he : ((Ico i m).card : ℤ) = (m : ℤ)-(i : ℤ) := by
    rw [Nat.card_Ico]
    omega
  rw [he] at h
  have hh : Growth ((m : ℤ)+(i : ℤ)) (core m i) := by
    unfold core
    convert h using 1 <;> ring
  rw [block_core, ← show 2*i-1+1=2*i by omega]
  exact refinement_growth (core m i) _ _ _ hn hh (by omega) (by omega)

/-- Lower coefficient ratio supplied by a genuine binomial mask. -/
theorem binomial_mask_lower (Q : ℤ[X]) (r : ℕ)
    (hQ : ∀ k, 0 ≤ Q.coeff k) (k : ℕ) :
    let P := (1+X)^r * Q.comp (X^2)
    ((r : ℤ)-(k : ℤ))*P.coeff k ≤ ((k : ℤ)+1)*P.coeff (k+1) := by
  let P := (1+X)^r * Q.comp (X^2)
  change ((r : ℤ)-(k : ℤ))*P.coeff k ≤ ((k : ℤ)+1)*P.coeff (k+1)
  have hder : ∀ j, 0 ≤ Q.derivative.coeff j := by
    intro j
    rw [coeff_derivative]
    exact mul_nonneg (hQ _) (by positivity)
  have hder' := nonneg_comp_X_pow Q.derivative 2 (by decide) hder
  have hnonneg : ∀ j, 0 ≤
      (C (2 : ℤ)*X*(1+X)^(r+1)*Q.derivative.comp (X^2)).coeff j := by
    exact coeff_mul_nonneg _ _ (coeff_mul_nonneg _ _ (by
      intro j
      simpa using two_X_coeff_nonneg j) (binomial_coeff_nonneg _)) hder'
  have he : (1+X)*P.derivative-C (r : ℤ)*P =
      C (2 : ℤ)*X*(1+X)^(r+1)*Q.derivative.comp (X^2) := by
    cases r with
    | zero =>
      simp [P, derivative_comp, derivative_X_sq, pow_succ]
      ring
    | succ r =>
      dsimp [P]
      rw [derivative_mul, derivative_pow_succ, derivative_add, derivative_one,
        derivative_X, derivative_comp, derivative_X_sq]
      simp only [zero_add,mul_one,Nat.cast_succ,C_add,C_1,C_ofNat,pow_succ]
      ring
  have hh := hnonneg k
  rw [← he,coeff_sub,coeff_C_mul,add_mul,one_mul,coeff_add,coeff_derivative] at hh
  cases k with
  | zero =>
    simp at hh ⊢
    linarith
  | succ k =>
    rw [coeff_X_mul,coeff_derivative] at hh
    push_cast at hh ⊢
    nlinarith only [hh]

theorem block_lower (m i k : ℕ) :
    (2*(i : ℤ)-(k : ℤ))*(sourceBlock m i).coeff k ≤
      ((k : ℤ)+1)*(sourceBlock m i).coeff (k+1) := by
  have hn : ∀ j, 0 ≤ (∏ t ∈ Ico i m, uniform (jumpLength t)).coeff j := by
    apply Finset.prod_induction _ (fun P : ℤ[X] => ∀ j, 0 ≤ P.coeff j)
    · intro P Q hp hq
      exact coeff_mul_nonneg _ _ hp hq
    · intro j
      rw [coeff_one]
      split_ifs <;> norm_num
    · intro t ht
      exact uniform_nonnegative _
  have hc : ∀ j, 0 ≤ (core m i).coeff j :=
    coeff_mul_nonneg _ _ (numB_nonneg _) hn
  rw [block_core]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using binomial_mask_lower (core m i) (2*i) hc k

end Swarm.BBFM7.SourceGrowth
