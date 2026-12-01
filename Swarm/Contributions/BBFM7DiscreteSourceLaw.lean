import Swarm.Contributions.BBFM7ActualMixtureError

/-! Exact discrete coefficient transport under the actual dependent path law.
The additive functional is arbitrary: no complex inversion is needed for
the coefficient comparison. -/
open Polynomial Finset BinaryResearch
open scoped BigOperators

namespace Swarm.BBFM7.SourcePathKernel.JointFourier.DiscreteSource
open JointMoments JointMoments.AggregateLoss
noncomputable section

def localPoly (m j : ℕ) : ℤ[X] :=
  (1+X)^(2*j)*(1+X^2)^(m-j)

def pathPoly : ℕ → ℕ → (ℕ → ℕ) → ℤ[X]
  | 0, _, _ => 1
  | d+1, m, l =>
    localPoly m (m-l 0) * (pathPoly d (m/2) (fun i => l (i+1))).comp (X^2)

def attach (m j : ℕ) (F : ℤ[X] →+ ℝ) : ℤ[X] →+ ℝ where
  toFun Q := F (localPoly m j * Q.comp (X^2))
  map_zero' := by simp
  map_add' Q R := by simp [Polynomial.add_comp, mul_add]

lemma mass_local (m j : ℕ) (z : ℝ) :
    mass z (localPoly m j) = localR z m j := by
  unfold localPoly localR
  simp only [map_mul, map_pow, map_add, map_one, mass_X]

lemma sourceBlock_eq (m j : ℕ) (hj : j ≤ m) :
    sourceBlock m j =
      localPoly m j * (prefixNumerator (m/2) (j/2)).comp (X^2) := by
  rw [source_block_two_level m j hj]
  rfl

/-- General finite-path integration, for every additive real payoff.
The normalizer at each recursive child is canceled exactly against its
own block likelihood. In particular the coefficient at any integer
index, including an index outside support, is a permitted payoff. -/
theorem prefix_joint_additive (d m a : ℕ) (hm : m < 2^d) (ha : a ≤ m)
    (z : ℝ) (hz : 0 ≤ z) (F : ℤ[X] →+ ℝ) :
    jointExpect d m a 0 z (fun l => F (pathPoly d m l) / mass z (pathPoly d m l)) =
      F (prefixNumerator m a) / mass z (prefixNumerator m a) := by
  induction d generalizing m a z F with
  | zero =>
    have hp := (paths_eq_prefix 0 m a hm ha).symm
    change prefixNumerator m a = 1 at hp
    simp [jointExpect, pathPoly, hp]
  | succ d ih =>
    have hhalf : m/2 < 2^d := by
      rw [pow_succ] at hm
      omega
    rw [jointExpect, conditional]
    unfold weighted
    simp only [Nat.sub_zero, mul_one]
    rw [excess_total_source m a ha z]
    congr 1
    calc
      _ = ∑ e ∈ range (a+1), F (sourceBlock m (a-e)) := by
        apply Finset.sum_congr rfl
        intro e he
        have hea : e ≤ a := by have := mem_range.mp he; omega
        have hj : a-e ≤ m := by omega
        have hlag : m-(m-a+e) = a-e := by omega
        let G := attach m (a-e) F
        have hfun :
            (fun tail => F (pathPoly (d+1) m (consLag (m-a+e) tail)) /
              mass z (pathPoly (d+1) m (consLag (m-a+e) tail))) =
            (fun tail => (1/localR z m (a-e)) *
              (G (pathPoly d (m/2) tail) / mass (z^2) (pathPoly d (m/2) tail))) := by
          funext tail
          simp only [pathPoly, consLag, hlag, map_mul, mass_local, mass_comp_square]
          change F (localPoly m (a-e) * (pathPoly d (m/2) tail).comp (X^2)) /
              (localR z m (a-e) * mass (z^2) (pathPoly d (m/2) tail)) = _
          rw [← div_div_eq_div_mul]
          dsimp [G, attach]
          ring
        rw [hlag, hfun, joint_scale d (m/2) ((a-e)/2) 0 (by omega) (z^2) (sq_nonneg z)]
        rw [ih (m/2) ((a-e)/2) hhalf (by omega) (z^2) (sq_nonneg z) G]
        simp only [excessWeight, Nat.sub_zero, ite_eq_left hea]
        rw [mass_block m (a-e) hj z, sourceBlock_eq m (a-e) hj]
        have hR := localR_pos z hz m (a-e)
        have hS := mass_prefix_positive (m/2) ((a-e)/2) (by omega) (z^2) (sq_nonneg z)
        change (localR z m (a-e) * mass (z^2) (prefixNumerator (m/2) ((a-e)/2))) *
          ((1/localR z m (a-e)) *
            (F (localPoly m (a-e) * (prefixNumerator (m/2) ((a-e)/2)).comp (X^2)) /
              mass (z^2) (prefixNumerator (m/2) ((a-e)/2)))) =
          F (localPoly m (a-e) * (prefixNumerator (m/2) ((a-e)/2)).comp (X^2))
        field_simp [hR.ne', hS.ne']
      _ = ∑ j ∈ range (a+1), F (sourceBlock m j) := by
        simpa only [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun j => F (sourceBlock m j)) (a+1))
      _ = _ := by rw [prefixNumerator_eq_blocks m a ha, map_sum]

def coeffPayoff (z : ℝ) (k : ℕ) : ℤ[X] →+ ℝ where
  toFun P := (P.coeff k : ℝ)*z^k
  map_zero' := by simp
  map_add' P Q := by simp [Polynomial.coeff_add, Int.cast_add, add_mul]

def pathWeight (d m : ℕ) (z : ℝ) (k : ℕ) (l : ℕ → ℕ) : ℝ :=
  coeffPayoff z k (pathPoly d m l) / mass z (pathPoly d m l)

theorem source_joint_coefficient (d m : ℕ) (hm : m < 2^d)
    (z : ℝ) (hz : 0 ≤ z) (k : ℕ) :
    jointExpect d m m 0 z (pathWeight d m z k) =
      ExactFourier.weight (numB (2*m)) z k := by
  have h := prefix_joint_additive d m m hm le_rfl z hz (coeffPayoff z k)
  rw [prefixNumerator, tailFactor_self, one_mul] at h
  change jointExpect d m m 0 z (pathWeight d m z k) =
    ((numB (2*m)).coeff k : ℝ) * (z^k) / mass z (numB (2*m)) at h
  simpa only [ExactFourier.weight, source_mass_eq] using h

/-- Fixed common unit mask for a supported root lag. The residual is the
literal remaining unit/merged bits and the same dependent child. -/
theorem path_extract_unit (d m n : ℕ) (l : ℕ → ℕ)
    (hn : n ≤ 2*(m-l 0)) :
    pathPoly (d+1) m l =
      (1+X)^n * ((1+X)^(2*(m-l 0)-n) *
        (1+X^2)^(m-(m-l 0)) *
        (pathPoly d (m/2) (fun i => l (i+1))).comp (X^2)) := by
  simp only [pathPoly, localPoly]
  rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hn]

end
end Swarm.BBFM7.SourcePathKernel.JointFourier.DiscreteSource

#print axioms Swarm.BBFM7.SourcePathKernel.JointFourier.DiscreteSource.prefix_joint_additive
#print axioms Swarm.BBFM7.SourcePathKernel.JointFourier.DiscreteSource.source_joint_coefficient
#print axioms Swarm.BBFM7.SourcePathKernel.JointFourier.DiscreteSource.path_extract_unit
