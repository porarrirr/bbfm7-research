import Swarm.Contributions.BBFM7LeadingMomentBound
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Finset Polynomial BinaryResearch

namespace Swarm.BBFM7.UniformEdge

open Swarm.BBFM7.BinomialMoments

lemma sum_even_range {R : Type*} [AddCommMonoid R] (k : ℕ) (f : ℕ → R) :
    (∑ i ∈ range (k+1), if 2 ∣ i then f (i/2) else 0) =
      ∑ l ∈ range (k/2+1), f l := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    by_cases h : 2 ∣ k+1
    · have hd : (k+1)/2=k/2+1 := by omega
      rw [if_pos h, hd]
      simp [sum_range_succ, add_assoc]
    · have hd : (k+1)/2=k/2 := by omega
      simp [h, hd]

lemma block_even_bound (m j r : ℕ) (hj : j ≤ m) :
    (sourceBlock m j).coeff r ≤
      ∑ l ∈ range (r/2+1), b j * ((2*m : ℕ) : ℤ)^l *
        ((2*j).choose (r-2*l) : ℤ) := by
  calc
    _ ≤ ∑ i ∈ range (r+1), if 2 ∣ i then b j * ((2*m : ℕ) : ℤ)^(i/2) *
          ((2*j).choose (r-i) : ℤ) else 0 := sourceBlock_bound m j r hj
    _ = _ := by
      rw [← sum_even_range r (fun l => b j * ((2*m : ℕ) : ℤ)^l *
        ((2*j).choose (r-2*l) : ℤ))]
      apply sum_congr rfl
      intro i hi
      by_cases hd : 2 ∣ i
      · simp only [if_pos hd, show 2*(i/2)=i by omega]
      · simp [hd]

/-- Leading moment lower bound for the actual source, not a surrogate sequence. -/
theorem source_leading_lower (m r : ℕ) :
    leadingMoment m r sourceWeight ≤ sourceCoeff m r := by
  unfold leadingMoment sourceWeight sourceCoeff
  rw [numB_unrolled, finsetSum_coeff]
  push_cast
  apply sum_le_sum
  intro j hj
  have h := sourceBlock_lower m j r (by have := mem_range.mp hj; omega)
  exact_mod_cast (show ((2*j).choose r : ℤ)*b j ≤ (sourceBlock m j).coeff r by
    simpa only [mul_comm] using h)

theorem sourceMoment_lower (m r : ℕ) :
    sourceMoment m r ≤ sourceCoeff m r :=
  (leadingMoment_lower m r sourceWeight sourceWeight_nonneg).trans (source_leading_lower m r)

/-- Upper comparison after summing the unrolled exact source blocks. -/
theorem sourceCoeff_upper (m r : ℕ) :
    sourceCoeff m r ≤
      ∑ l ∈ range (r/2+1), ((2*m : ℕ) : ℚ)^l *
        leadingMoment m (r-2*l) sourceWeight := by
  unfold sourceCoeff
  rw [numB_unrolled, finsetSum_coeff]
  push_cast
  calc
    _ ≤ ∑ j ∈ range (m+1), ∑ l ∈ range (r/2+1),
        (b j : ℚ) * ((2*m : ℕ) : ℚ)^l * ((2*j).choose (r-2*l) : ℚ) := by
      apply sum_le_sum
      intro j hj
      have h := block_even_bound m j r (by have := mem_range.mp hj; omega)
      exact_mod_cast h
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro l hl
      unfold leadingMoment sourceWeight
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      push_cast
      ring

/-- Explicit coefficient envelope for any index r with 2r <= m. -/
theorem sourceEnvelope_general (m r : ℕ) (K : ℚ)
    (hm : 0 < m) (hr : 2*r ≤ m) (hK : (r : ℚ)+1 ≤ K)
    (hsmall : 3*(K^2/(m : ℚ)) ≤ 1) :
    (1-3*(K^2/(m : ℚ)))*sourceCoeff m r ≤ sourceMoment m r := by
  let t : ℚ := K^2/(m : ℚ)
  let R : ℚ := 2*K/(m : ℚ)
  let x : ℚ := K*R/4
  let y : ℚ := ((2*m : ℕ) : ℚ)*R*R/4
  have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
  have hK0 : 0 ≤ K := by linarith [show 0 ≤ (r : ℚ) by positivity]
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : 3*t ≤ 1 := hsmall
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hx : x = t/2 := by dsimp [x,R,t]; ring
  have hy : y = 2*t := by
    dsimp [y,R,t]
    push_cast
    field_simp [ne_of_gt hmQ] <;> ring
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hx1 : x ≤ 1 := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hS0 : 0 ≤ sourceMoment m r :=
    scaledMoment_nonneg m r sourceWeight sourceWeight_nonneg
  have hfirst : (1-x)*sourceCoeff m r ≤
      ∑ l ∈ range (r/2+1), ((2*m : ℕ) : ℚ)^l * sourceMoment m (r-2*l) := by
    calc
      _ ≤ (1-x)*(∑ l ∈ range (r/2+1), ((2*m : ℕ) : ℚ)^l *
          leadingMoment m (r-2*l) sourceWeight) :=
        mul_le_mul_of_nonneg_left (sourceCoeff_upper m r) (sub_nonneg.mpr hx1)
      _ = ∑ l ∈ range (r/2+1), ((2*m : ℕ) : ℚ)^l *
          ((1-x)*leadingMoment m (r-2*l) sourceWeight) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro l hl
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro l hl
        have hK' : ((r-2*l : ℕ) : ℚ)+1 ≤ K := by
          have h : ((r-2*l : ℕ) : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.sub_le r (2*l)
          linarith
        exact mul_le_mul_of_nonneg_left
          (leadingMoment_upper m (r-2*l) K hm (by omega) hK' hx1
            sourceWeight sourceWeight_mono (sourceWeight_nonneg 0)) (by positivity)
  have hsecond : (∑ l ∈ range (r/2+1), ((2*m : ℕ) : ℚ)^l *
        sourceMoment m (r-2*l)) ≤
        sourceMoment m r * (∑ l ∈ range (r/2+1), y^l) := by
    rw [mul_sum]
    apply sum_le_sum
    intro l hl
    have hd : 2*l ≤ r := by have := mem_range.mp hl; omega
    have hdrop := moment_drop_bound m r (2*l) K hm hr hd hK
      sourceWeight sourceWeight_mono (sourceWeight_nonneg 0)
    unfold sourceMoment scaledMoment
    calc
      _ = (((2*m : ℕ) : ℚ)^l * (2 : ℚ)^(r-2*l)) *
          binomialMoment m (r-2*l) sourceWeight := by ring
      _ ≤ (((2*m : ℕ) : ℚ)^l * (2 : ℚ)^(r-2*l)) *
          (R^(2*l)*binomialMoment m r sourceWeight) :=
        mul_le_mul_of_nonneg_left hdrop (by positivity)
      _ = (2 : ℚ)^(r-2*l)*((((2*m : ℕ) : ℚ)*R)^l *
          (R^l*binomialMoment m r sourceWeight)) := by
        rw [show 2*l=l+l by omega, pow_add, mul_pow]
        ring
      _ = _ := paired_scale_identity r l hd (((2*m : ℕ) : ℚ)*R) R
        (binomialMoment m r sourceWeight)
  have hh := mul_le_mul_of_nonneg_left (hfirst.trans hsecond) (sub_nonneg.mpr hy1)
  have hg := mul_le_mul_of_nonneg_left (geometric_sum_bound y (r/2+1) hy0) hS0
  have hfinal : (1-y)*(1-x)*sourceCoeff m r ≤ sourceMoment m r := by
    nlinarith only [hh, hg]
  have hfactor : 1-3*t ≤ (1-y)*(1-x) := by
    rw [hx, hy]
    nlinarith only [ht0, sq_nonneg t]
  exact (mul_le_mul_of_nonneg_right hfactor (sourceCoeff_nonneg m r)).trans hfinal

/-- The explicit uniform range satisfies the complete source envelope. -/
theorem cubicEnvelope_all (m k : ℕ) (hk : 1 ≤ k) (hm : 8*(k+2)^3 ≤ m) :
    CubicEnvelope m k := by
  intro r hr
  have hm0 : 0 < m := by
    have h : 0 < 8*(k+2)^3 := by positivity
    omega
  have hpow : k+2 ≤ (k+2)^3 := by
    have hp : 0 < (k+2)^2 := by positivity
    calc
      k+2 = (k+2)*1 := by simp
      _ ≤ (k+2)*(k+2)^2 := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hr2 : 2*r ≤ m := by omega
  let K : ℚ := (k+2 : ℕ)
  have hK : (r : ℚ)+1 ≤ K := by
    dsimp [K]
    exact_mod_cast (show r+1 ≤ k+2 by omega)
  have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm0
  have hK1 : 1 ≤ K := by linarith [show 0 ≤ (r : ℚ) by positivity]
  have hm' : 8*K^3 ≤ (m : ℚ) := by dsimp [K]; exact_mod_cast hm
  have hsmall : 3*(K^2/(m : ℚ)) ≤ 1 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hmQ).2
    nlinarith only [hm', mul_nonneg (sub_nonneg.mpr hK1) (sq_nonneg K), sq_nonneg K]
  refine ⟨sourceMoment_lower m r, ?_⟩
  have h := sourceEnvelope_general m r K hm0 hr2 hK hsmall
  dsimp [K] at h
  convert h using 1 <;> ring

/-- Strict all-parameter source LC in the uniform cubic edge range. -/
theorem cubic_edge_even (m k : ℕ) (hk : 1 ≤ k) (hm : 8*(k+2)^3 ≤ m) :
    (numB (2*m)).coeff (k-1) * (numB (2*m)).coeff (k+1) <
      ((numB (2*m)).coeff k)^2 :=
  cubic_edge_of_envelope m k hk hm (cubicEnvelope_all m k hk hm)

theorem cubic_edge (n k : ℕ) (hk : 1 ≤ k) (hn : 16*(k+2)^3 ≤ n) :
    (numB n).coeff (k-1) * (numB n).coeff (k+1) < ((numB n).coeff k)^2 := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have h : n = 2*(n/2) := by omega
    rw [h]
    exact cubic_edge_even (n/2) k hk (by omega)
  · have h : n = 2*(n/2)+1 := by omega
    rw [h, numB_odd]
    exact cubic_edge_even (n/2) k hk (by omega)

end Swarm.BBFM7.UniformEdge

#print axioms Swarm.BBFM7.UniformEdge.cubic_edge
