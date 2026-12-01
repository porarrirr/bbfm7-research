import Swarm.Contributions.BBFM7LiteralDyadicPaths
import Mathlib.Tactic

/-! Finite likelihood-ratio comparison on the carry-constrained path space.
Dropping suffix completion factors and capacity cutoffs does not require
independent lags. The two ordered sums, rather than individual path
probabilities, are compared. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.FreeCarryDominance

noncomputable section
set_option maxHeartbeats 2000000

def MLR (u v : ℕ → ℝ) : Prop :=
  ∀ i j, i ≤ j → u j * v i ≤ u i * v j

lemma mlr_refl (u : ℕ → ℝ) : MLR u u := by
  intro i j _
  rw [mul_comm (u j) (u i)]

lemma separate_sum (s : Finset ℕ) (u v : ℕ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, u i*v j) =
      (∑ i ∈ s, u i)*(∑ j ∈ s, v j) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- A finite monotone likelihood-ratio order implies the ordered
expectation inequality, even for signed payoffs and zero weights. -/
theorem ordered_cross (s : Finset ℕ) (u v f : ℕ → ℝ)
    (h : MLR u v)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → f i ≤ f j) :
    (∑ i ∈ s, v i)*(∑ i ∈ s, u i*f i) ≤
      (∑ i ∈ s, u i)*(∑ i ∈ s, v i*f i) := by
  have hn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      (u i*v j-u j*v i)*(f j-f i) := by
    apply sum_nonneg
    intro i hi
    apply sum_nonneg
    intro j hj
    rcases le_total i j with hij | hji
    · exact mul_nonneg (sub_nonneg.mpr (h i j hij)) (sub_nonneg.mpr (hf i hi j hj hij))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (h j i hji)) (sub_nonpos.mpr (hf j hj i hi hji))
  have he : (∑ i ∈ s, ∑ j ∈ s, (u i*v j-u j*v i)*(f j-f i)) =
      (∑ i ∈ s, ∑ j ∈ s,
        ((u i * (v j * f j) + (v i * f i) * u j) - ((u i * f i) * v j + v i * (u j * f j)))) := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [he] at hn
  simp only [sum_sub_distrib, sum_add_distrib, separate_sum] at hn
  nlinarith only [hn]

def gate (lo : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  if lo ≤ j then u j else 0

lemma gate_nn (lo : ℕ) (u : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j) (j : ℕ) :
    0 ≤ gate lo u j := by
  unfold gate
  split
  · exact hu j
  · exact le_rfl

lemma gate_mul (lo : ℕ) (u v : ℕ → ℝ) (j : ℕ) :
    gate lo (fun l => u l*v l) j = gate lo u j*v j := by
  unfold gate
  split <;> simp

lemma mlr_gate (lo hi : ℕ) (u v : ℕ → ℝ)
    (hlo : lo ≤ hi) (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    (h : MLR u v) : MLR (gate lo u) (gate hi v) := by
  intro i j hij
  by_cases hhi : hi ≤ i
  · simp only [gate, ite_eq_left hhi, ite_eq_left (hlo.trans hhi),
      ite_eq_left (hhi.trans hij), ite_eq_left (hlo.trans (hhi.trans hij))]
    exact h i j hij
  · rw [show gate hi v i = 0 by simp [gate,hhi], mul_zero]
    exact mul_nonneg (gate_nn _ _ hu _) (gate_nn _ _ hv _)

/-- Tail partition ratios preserve likelihood-ratio order. -/
theorem tail_mlr (s : Finset ℕ) (u v : ℕ → ℝ)
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) (h : MLR u v)
    (lo hi : ℕ) (hl : lo ≤ hi) :
    (∑ j ∈ s, gate lo v j)*(∑ j ∈ s, gate hi u j) ≤
      (∑ j ∈ s, gate lo u j)*(∑ j ∈ s, gate hi v j) := by
  let f : ℕ → ℝ := fun j => if hi ≤ j then 1 else 0
  have hf : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → f i ≤ f j := by
    intro i _ j _ hij
    by_cases hh : hi ≤ i
    · simp [f, hh, hh.trans hij]
    · simp [f, hh]
      split <;> norm_num
  have hg (w : ℕ → ℝ) (j : ℕ) : gate lo w j*f j = gate hi w j := by
    by_cases hh : hi ≤ j
    · simp [gate, f, hh, hl.trans hh]
    · simp [gate, f, hh]
  have hh := ordered_cross s (gate lo u) (gate lo v) f
    (mlr_gate lo lo u v le_rfl hu hv h) hf
  simpa only [hg] using hh

def carry (j eps : ℕ) : ℕ := (j+1-eps)/2

lemma carry_mono (eps : ℕ) : Monotone (fun j => carry j eps) := by
  intro i j hij
  unfold carry
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hij 1) eps)

lemma carry_le (j K eps : ℕ) (h : j ≤ K) : carry j eps ≤ K := by
  unfold carry
  omega

/-- Exact conversion from source retained indices to lag constraints. -/
theorem literal_carry (m l : ℕ) (hl : l ≤ m) :
    m/2-(m-l)/2 = carry l (m%2) := by
  unfold carry
  omega

def mass (K : ℕ) (u : ℕ → ℕ → ℝ) (eps : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | d+1, i, lo => ∑ j ∈ range (K+1),
      gate lo (u i) j * mass K u eps d (i+1) (carry j (eps i))

def pay (K : ℕ) (u : ℕ → ℕ → ℝ) (eps : ℕ → ℕ) (B : ℕ → ℝ) (F : ℝ → ℝ) :
    ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, _, _, x => F x
  | d+1, i, lo, x => ∑ j ∈ range (K+1),
      gate lo (u i) j * pay K u eps B F d (i+1) (carry j (eps i)) (x+B i*(j:ℝ))

theorem mass_nn (K : ℕ) (u : ℕ → ℕ → ℝ) (eps : ℕ → ℕ)
    (hu : ∀ i j, 0 ≤ u i j) : ∀ d i lo, 0 ≤ mass K u eps d i lo := by
  intro d
  induction d with
  | zero => intro i lo; norm_num [mass]
  | succ d ih =>
    intro i lo
    rw [mass]
    exact sum_nonneg (fun j _ => mul_nonneg (gate_nn _ _ (hu i) _) (ih _ _))

theorem mass_pos (K : ℕ) (u : ℕ → ℕ → ℝ) (eps : ℕ → ℕ)
    (hu : ∀ i j, 0 < u i j) : ∀ d i lo, lo ≤ K → 0 < mass K u eps d i lo := by
  intro d
  induction d with
  | zero => intro i lo _; norm_num [mass]
  | succ d ih =>
    intro i lo hlo
    rw [mass]
    have hterm : 0 < gate lo (u i) lo *
        mass K u eps d (i+1) (carry lo (eps i)) := by
      rw [gate, ite_eq_left le_rfl]
      exact mul_pos (hu i lo) (ih _ _ (carry_le _ _ _ hlo))
    exact hterm.trans_le (single_le_sum
      (f := fun j => gate lo (u i) j *
        mass K u eps d (i+1) (carry j (eps i)))
      (fun j _ => mul_nonneg (gate_nn _ _ (fun l => (hu i l).le) _)
        (mass_nn K u eps (fun i j => (hu i j).le) _ _ _))
      (mem_range.mpr (Nat.lt_succ_of_le hlo)))

lemma mlr_product (u v A B : ℕ → ℝ)
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (h : MLR u v) (h' : MLR A B) :
    MLR (fun j => u j*A j) (fun j => v j*B j) := by
  intro i j hij
  have hh := mul_le_mul (h i j hij) (h' i j hij)
    (mul_nonneg (hA j) (hB i)) (mul_nonneg (hu i) (hv j))
  nlinarith only [hh]

theorem mass_mlr (K : ℕ) (u v : ℕ → ℕ → ℝ) (eps : ℕ → ℕ)
    (hu : ∀ i j, 0 ≤ u i j) (hv : ∀ i j, 0 ≤ v i j)
    (h : ∀ i, MLR (u i) (v i)) :
    ∀ d i lo hi, lo ≤ hi →
      mass K u eps d i hi * mass K v eps d i lo ≤
        mass K u eps d i lo * mass K v eps d i hi := by
  intro d
  induction d with
  | zero => intro i lo hi _; simp [mass]
  | succ d ih =>
    intro i lo hi hlo
    let A := fun j => mass K u eps d (i+1) (carry j (eps i))
    let B := fun j => mass K v eps d (i+1) (carry j (eps i))
    have hA : ∀ j, 0 ≤ A j := fun _ => mass_nn K u eps hu _ _ _
    have hB : ∀ j, 0 ≤ B j := fun _ => mass_nn K v eps hv _ _ _
    have hAB : MLR A B := fun j k hjk =>
      ih (i+1) _ _ (carry_mono (eps i) hjk)
    have hh := tail_mlr (range (K+1)) (fun j => u i j*A j) (fun j => v i j*B j)
      (fun j => mul_nonneg (hu i j) (hA j)) (fun j => mul_nonneg (hv i j) (hB j))
      (mlr_product _ _ _ _ (hu i) (hv i) hA hB (h i) hAB) lo hi hlo
    simpa only [mass, gate_mul, A, B, mul_comm] using hh

/-- Full finite-chain dominance, for every increasing payoff of the
additive score. The old law may have zero weights. The larger free law
has positive weights on the common finite box. No independence assumption. -/
theorem chain_compare (K : ℕ) (eps : ℕ → ℕ) (B : ℕ → ℝ) (F : ℝ → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hF : Monotone F) :
    ∀ (d i lo hi : ℕ) (u v : ℕ → ℕ → ℝ) (x y : ℝ),
      (∀ i j, 0 ≤ u i j) → (∀ i j, 0 < v i j) →
      (∀ i, MLR (u i) (v i)) → lo ≤ hi → hi ≤ K → x ≤ y →
      mass K v eps d i hi * pay K u eps B F d i lo x ≤
        mass K u eps d i lo * pay K v eps B F d i hi y := by
  intro d
  induction d with
  | zero =>
    intro i lo hi u v x y _ _ _ _ _ hxy
    simpa [mass, pay] using hF hxy
  | succ d ih =>
    intro i lo hi u v x y hu hv hmlr hlo hhi hxy
    let A := fun j => mass K u eps d (i+1) (carry j (eps i))
    let C := fun j => mass K v eps d (i+1) (carry j (eps i))
    let U := gate lo (fun j => u i j*A j)
    let W := gate hi (fun j => v i j*C j)
    let P := fun j => pay K u eps B F d (i+1) (carry j (eps i)) (x+B i*(j:ℝ))
    let R := fun j => pay K v eps B F d (i+1) (carry j (eps i)) (y+B i*(j:ℝ))
    let f := fun j => R j/C j
    have hvn : ∀ i j, 0 ≤ v i j := fun i j => (hv i j).le
    have hA : ∀ j, 0 ≤ A j := fun _ => mass_nn K u eps hu _ _ _
    have hC : ∀ j, 0 ≤ C j := fun _ => mass_nn K v eps hvn _ _ _
    have hCp (j : ℕ) (hj : j ∈ range (K+1)) : 0 < C j :=
      mass_pos K v eps hv _ _ _ (carry_le _ _ _ (by have := mem_range.mp hj; omega))
    have hAC : MLR A C := fun j k hjk =>
      mass_mlr K u v eps hu hvn hmlr d (i+1) _ _ (carry_mono (eps i) hjk)
    have hUW : MLR U W :=
      mlr_gate lo hi _ _ hlo (fun j => mul_nonneg (hu i j) (hA j))
        (fun j => mul_nonneg (hvn i j) (hC j))
        (mlr_product _ _ _ _ (hu i) (hvn i) hA hC (hmlr i) hAC)
    have hf : ∀ j ∈ range (K+1), ∀ k ∈ range (K+1), j ≤ k → f j ≤ f k := by
      intro j hj k hk hjk
      have hxy' : y+B i*(j:ℝ) ≤ y+B i*(k:ℝ) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ (k:ℝ) by exact_mod_cast hjk) (hB i)) _
      have hh := ih (i+1) (carry j (eps i)) (carry k (eps i)) v v
        (y+B i*(j:ℝ)) (y+B i*(k:ℝ)) hvn hv
        (fun i => mlr_refl (v i)) (carry_mono (eps i) hjk)
        (carry_le _ _ _ (by have := mem_range.mp hk; omega)) hxy'
      exact (div_le_div_iff₀ (hCp j hj) (hCp k hk)).2 (by simpa only [R, C, mul_comm] using hh)
    have hP (j : ℕ) (hj : j ∈ range (K+1)) : P j ≤ A j*f j := by
      have hh := ih (i+1) (carry j (eps i)) (carry j (eps i)) u v
        (x+B i*(j:ℝ)) (y+B i*(j:ℝ)) hu hv hmlr le_rfl
        (carry_le _ _ _ (by have := mem_range.mp hj; omega)) (add_le_add_left hxy _)
      have h' : P j * C j ≤ A j*R j := by simpa only [P, A, R, C, mul_comm] using hh
      dsimp [f]
      rw [← mul_div_assoc]
      exact (le_div_iff₀ (hCp j hj)).2 h'
    have h1 : pay K u eps B F (d+1) i lo x ≤ ∑ j ∈ range (K+1), U j*f j := by
      rw [pay]
      apply sum_le_sum
      intro j hj
      have hh := mul_le_mul_of_nonneg_left (hP j hj) (gate_nn lo (u i) (hu i) j)
      simpa only [P, U, gate_mul, mul_assoc] using hh
    have h2 : (∑ j ∈ range (K+1), W j*f j) = pay K v eps B F (d+1) i hi y := by
      rw [pay]
      apply sum_congr rfl
      intro j hj
      dsimp [W, f]
      rw [gate_mul]
      change gate hi (v i) j * C j * (R j/C j) = gate hi (v i) j * R j
      field_simp [(hCp j hj).ne']
    have hU : (∑ j ∈ range (K+1), U j) = mass K u eps (d+1) i lo := by
      simp only [U, gate_mul, A, mass]
    have hW : (∑ j ∈ range (K+1), W j) = mass K v eps (d+1) i hi := by
      simp only [W, gate_mul, C, mass]
    have hcross := ordered_cross (range (K+1)) U W f hUW hf
    rw [hU, hW, h2] at hcross
    exact (mul_le_mul_of_nonneg_left h1 (mass_nn K v eps hvn _ _ _)).trans hcross

def cappedWeight (r : ℝ) (M : ℕ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j ≤ M then r^j*g j else 0

/-- Removing a nonincreasing completion factor and the finite capacity
cutoff, and increasing the geometric ratio, is an MLR enlargement. -/
theorem capped_mlr (r R : ℝ) (M : ℕ) (g : ℕ → ℝ)
    (hr : 0 ≤ r) (hR : r ≤ R) (hg : ∀ j, 0 ≤ g j) (hgm : Antitone g) :
    MLR (cappedWeight r M g) (fun j => R^j) := by
  intro i j hij
  have hR0 := hr.trans hR
  by_cases hj : j ≤ M
  · rw [cappedWeight, ite_eq_left hj, cappedWeight, ite_eq_left (hij.trans hj)]
    rcases Nat.exists_eq_add_of_le hij with ⟨k,rfl⟩
    simp only [pow_add]
    have hh := mul_le_mul (pow_le_pow_left₀ hr hR k) (hgm (show i ≤ i+k by omega))
      (hg (i+k)) (pow_nonneg hR0 k)
    have h := mul_le_mul_of_nonneg_left hh (mul_nonneg (pow_nonneg hr i) (pow_nonneg hR0 i))
    nlinarith only [h]
  · rw [cappedWeight, ite_eq_right hj, zero_mul]
    apply mul_nonneg _ (pow_nonneg hR0 j)
    unfold cappedWeight
    split
    · exact mul_nonneg (pow_nonneg hr _) (hg _)
    · exact le_rfl

def literalWeights (r : ℕ → ℝ) (m h t : ℕ) (i j : ℕ) : ℝ :=
  let M := m/2^i
  let w := 2^i
  cappedWeight (r w) M
    (if i+1=h then
      fun l => LiteralDyadicPaths.mass r t (M/2) ((M-l)/2) (2*w)
    else fun _ => 1) j

lemma literalWeights_nn (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (m h t i j : ℕ) : 0 ≤ literalWeights r m h t i j := by
  unfold literalWeights
  dsimp only
  by_cases hh : i+1=h
  · simp only [ite_eq_left hh]
    unfold cappedWeight
    split
    · exact mul_nonneg (pow_nonneg (hr _) _) (LiteralDyadicPaths.mass_nonneg r hr _ _ _ _)
    · exact le_rfl
  · simp only [ite_eq_right hh]
    unfold cappedWeight
    split
    · exact mul_nonneg (pow_nonneg (hr _) _) zero_le_one
    · exact le_rfl

theorem literalWeights_mlr (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (m h t i : ℕ) (R : ℝ) (hR : r (2^i) ≤ R) :
    MLR (literalWeights r m h t i) (fun j => R^j) := by
  unfold literalWeights
  split_ifs
  · exact capped_mlr _ _ _ _ (hr _) hR
      (fun l => LiteralDyadicPaths.mass_nonneg r hr _ _ _ _)
      (fun a b hab => LiteralDyadicPaths.mass_mono r hr _ _ _ (by omega))
  · exact capped_mlr _ _ _ _ (hr _) hR (fun _ => by norm_num) (fun _ _ _ => le_rfl)

/-- Concrete literal finite weights: the final row retains the exact
source suffix completion mass. All earlier rows retain their literal
geometric weights and capacities. The comparison keeps the exact carry
parities, not an affine relaxation. -/
theorem literal_finite_compare (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (R B : ℕ → ℝ) (hR : ∀ i, r (2^i) ≤ R i) (hRp : ∀ i, 0 < R i)
    (hB : ∀ i, 0 ≤ B i) (F : ℝ → ℝ) (hF : Monotone F)
    (m h t K : ℕ) :
    let eps := fun i => (m/2^i)%2
    let u := literalWeights r m h t
    let v := fun i j => (R i)^j
    mass K v eps h 0 0 * pay K u eps B F h 0 0 0 ≤
      mass K u eps h 0 0 * pay K v eps B F h 0 0 0 := by
  dsimp only
  exact chain_compare K _ B F hB hF h 0 0 0 _ _ 0 0
    (literalWeights_nn r hr m h t)
    (fun i j => pow_pos (hRp i) j)
    (fun i => literalWeights_mlr r hr m h t i _ (hR i)) le_rfl (Nat.zero_le _) le_rfl

/-- Only the genuine adverse tail is needed in the centered square. -/
def squareTail (S x : ℝ) : ℝ := max 0 (max 0 x*(max 0 x-2*S))

theorem squareTail_mono (S : ℝ) (_hS : 0 ≤ S) : Monotone (squareTail S) := by
  intro x y hxy
  have h : max (0:ℝ) x ≤ max 0 y := max_le_max le_rfl hxy
  have hx : 0 ≤ max 0 x := le_max_left _ _
  have hy : 0 ≤ max 0 y := le_max_left _ _
  unfold squareTail
  by_cases hs : max 0 x ≤ 2*S
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr hs))]
    exact le_max_left _ _
  · apply max_le_max le_rfl
    nlinarith only [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ max 0 y+max 0 x-2*S by linarith), hs]

theorem centered_square_tail (S x : ℝ) (hx : 0 ≤ x) :
    (x-S)^2 ≤ S^2+squareTail S x := by
  have h := le_max_right (0:ℝ) (x*(x-2*S))
  simp only [squareTail, max_eq_right hx]
  linarith only [h]

theorem squareTail_centered_upper (S x c : ℝ) (hx : 0 ≤ x)
    (_hc : 0 ≤ c) (hcS : c ≤ S) : squareTail S x ≤ (x-c)^2 := by
  simp only [squareTail, max_eq_right hx]
  apply max_le (sq_nonneg _)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hcS) hx, sq_nonneg c]

#print axioms literal_finite_compare
#print axioms squareTail_mono
#print axioms centered_square_tail
#print axioms squareTail_centered_upper

end
end Swarm.BBFM7.FreeCarryDominance
