import Swarm.Contributions.BBFM7DirectedCoverageCross

/-! Explicit moving low and middle endpoints for the unchanged
#422 frequency loops. The finite-band upper envelope and the
unbounded final slab use the same geometry. -/

namespace Swarm.BBFM7.DirectedSlabGeometry

open DirectedCoverageCross
noncomputable section

def B : ℝ := 9/32

def lowGrid (i : ℕ) : ℝ := B*(i:ℝ)/8
def lowEdge (A S : ℝ) (i : ℕ) : ℝ :=
  if i≤8 then lowGrid i*A else B*S

theorem low_grid_le (i : ℕ) (hi : i≤8) : lowGrid i≤B := by
  have hiR : (i:ℝ)≤8 := by exact_mod_cast hi
  unfold lowGrid B
  linarith only [hiR]

theorem low_grid_nonneg (i : ℕ) : 0≤lowGrid i := by unfold lowGrid B; positivity

theorem low_grid_mono (i j : ℕ) (h : i≤j) : lowGrid i≤lowGrid j := by
  have hR : (i:ℝ)≤j := by exact_mod_cast h
  unfold lowGrid B
  linarith only [hR]

/-- First eight slabs are exactly the fixed normalized endpoints.
The ninth is the moving terminal slab, not a fixed-width box. -/
theorem low_partition (A S : ℝ) (hA : 0≤A) (hAS : A≤S)
    (U : Option ℝ) (hU : ∀ v, U=some v → S≤v) :
    lowEdge A S 0=0 ∧ lowEdge A S 9=B*S ∧
    ∀ i<9, lowEdge A S i≤lowEdge A S (i+1) ∧
      lowGrid i*A≤lowEdge A S i ∧
      (∀ v, (if i<8 then some (lowGrid (i+1)*A) else U.map (B*·))=some v →
        lowEdge A S (i+1)≤v) ∧
      lowEdge A S (i+1)≤min B (lowGrid (i+1))*S := by
  have hS : 0≤S := hA.trans hAS
  have hB : 0≤B := by norm_num [B]
  refine ⟨by simp [lowEdge,lowGrid],by simp [lowEdge],?_⟩
  intro i hi
  have hi8 : i≤8 := by omega
  have hleft : lowEdge A S i=lowGrid i*A := by simp [lowEdge,hi8]
  by_cases h : i<8
  · have hs : i+1≤8 := by omega
    have hright : lowEdge A S (i+1)=lowGrid (i+1)*A := by simp [lowEdge,hs]
    rw [hleft,hright,min_eq_right (low_grid_le _ hs)]
    refine ⟨mul_le_mul_of_nonneg_right (low_grid_mono i (i+1) (by omega)) hA,
      le_rfl,?_,mul_le_mul_of_nonneg_left hAS (low_grid_nonneg _)⟩
    intro v hv
    simp [h] at hv
    rw [← hv]
  · have he : i=8 := by omega
    subst i
    simp only [lowEdge,show (8:ℕ)≤8 by decide,if_true,
      show ¬ (8+1:ℕ)≤8 by decide,if_false,
      show ¬ (8:ℕ)<8 by decide]
    have h8 : lowGrid 8=B := by norm_num [lowGrid,B]
    have h9 : B≤lowGrid 9 := by norm_num [lowGrid,B]
    rw [h8,min_eq_left h9]
    refine ⟨mul_le_mul_of_nonneg_left hAS hB,le_rfl,?_,le_rfl⟩
    intro v hv
    cases U with
    | none => simp at hv
    | some u =>
      have heq : B*u=v := by simpa using hv
      rw [← heq]
      exact mul_le_mul_of_nonneg_left (hU u rfl) hB

def midGrid (i : ℕ) : ℝ := if i=0 then B else ((i+4:ℕ):ℝ)/16

def midEdge (A S : ℝ) (i : ℕ) : ℝ :=
  if i≤28 then clipEdge (B*S) (2*S) (midGrid i*A) else 2*S

theorem mid_grid_nonneg (i : ℕ) : 0≤midGrid i := by
  unfold midGrid
  split
  · norm_num [B]
  · positivity

theorem mid_grid_le (i : ℕ) (hi : i≤28) : midGrid i≤2 := by
  unfold midGrid
  split
  · norm_num [B]
  · have hiR : (i:ℝ)≤28 := by exact_mod_cast hi
    push_cast
    linarith only [hiR]

theorem mid_grid_mono (i j : ℕ) (h : i≤j) : midGrid i≤midGrid j := by
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · simp [hj]
    · have hjR : (1:ℝ)≤j := by exact_mod_cast (show 1≤j by omega)
      simp [midGrid,hj,B]
      push_cast
      linarith only [hjR]
  · have hj : j≠0 := by omega
    have hR : (i:ℝ)≤j := by exact_mod_cast h
    simp only [midGrid,hi,hj,if_false]
    push_cast
    linarith only [hR]

/-- Every nonempty middle slab fits the checker envelope and its
angular cutoff. There are 29 slabs: the last has lower beta=2
and moving upper endpoint 2*S (or an infinite enclosing interval). -/
theorem middle_partition (A S : ℝ) (hA : 0≤A) (hAS : A≤S)
    (U : Option ℝ) (hU : ∀ v, U=some v → S≤v) :
    midEdge A S 0=B*S ∧ midEdge A S 29=2*S ∧
    ∀ i<29, midEdge A S i≤midEdge A S (i+1) ∧
      (midEdge A S i=midEdge A S (i+1) ∨
       (midGrid i*A≤midEdge A S i ∧
        (∀ v, (if i<28 then some (midGrid (i+1)*A) else U.map (2*·))=some v →
          midEdge A S (i+1)≤v) ∧
        midEdge A S (i+1)≤min 2 (midGrid (i+1))*S)) := by
  have hS : 0≤S := hA.trans hAS
  have hB : 0≤B := by norm_num [B]
  have hLU : B*S≤2*S := mul_le_mul_of_nonneg_right (by norm_num [B]) hS
  have hstart : B*A≤B*S := mul_le_mul_of_nonneg_left hAS hB
  refine ⟨?_,by simp [midEdge],?_⟩
  · simp only [midEdge,show (0:ℕ)≤28 by decide,if_true,midGrid]
    unfold clipEdge
    exact max_eq_left ((min_le_right _ _).trans hstart)
  intro i hi
  have hi28 : i≤28 := by omega
  have hleft : midEdge A S i=clipEdge (B*S) (2*S) (midGrid i*A) := by simp [midEdge,hi28]
  by_cases h : i<28
  · have hs : i+1≤28 := by omega
    have hright : midEdge A S (i+1)=clipEdge (B*S) (2*S) (midGrid (i+1)*A) := by
      simp [midEdge,hs]
    rw [hleft,hright]
    have hm := clipEdge_mono (B*S) (2*S) (midGrid i*A) (midGrid (i+1)*A)
      (mul_le_mul_of_nonneg_right (mid_grid_mono i (i+1) (by omega)) hA)
    refine ⟨hm,?_⟩
    by_cases he : clipEdge (B*S) (2*S) (midGrid i*A)=
        clipEdge (B*S) (2*S) (midGrid (i+1)*A)
    · exact Or.inl he
    have hc := clipEdge_contained (B*S) (2*S) (midGrid i*A) (midGrid (i+1)*A)
      hLU (lt_of_le_of_ne hm he)
    refine Or.inr ⟨hc.1,?_,?_⟩
    · intro v hv
      simp [h] at hv
      rw [← hv]
      exact hc.2
    · rw [min_eq_right (mid_grid_le _ hs)]
      exact hc.2.trans (mul_le_mul_of_nonneg_left hAS (mid_grid_nonneg _))
  · have he : i=28 := by omega
    subst i
    have h28 : midGrid 28=2 := by norm_num [midGrid]
    have h29 : 2≤midGrid 29 := by norm_num [midGrid]
    rw [hleft]
    simp only [midEdge,show ¬ (28+1:ℕ)≤28 by decide,if_false,
      show ¬ (28:ℕ)<28 by decide, h28,min_eq_left h29]
    refine ⟨(clipEdge_bounds (B*S) (2*S) (2*A) hLU).2, Or.inr ⟨?_,?_,le_rfl⟩⟩
    · unfold clipEdge
      rw [min_eq_right (mul_le_mul_of_nonneg_left hAS (by norm_num : (0:ℝ)≤2))]
      exact le_max_right _ _
    · intro v hv
      cases U with
      | none => simp at hv
      | some u =>
        have heq : 2*u=v := by simpa using hv
        rw [← heq]
        exact mul_le_mul_of_nonneg_left (hU u rfl) (by norm_num)

end

#print axioms low_partition
#print axioms middle_partition

end Swarm.BBFM7.DirectedSlabGeometry
