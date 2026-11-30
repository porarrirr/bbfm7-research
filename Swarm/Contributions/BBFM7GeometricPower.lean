import BBFM.Binary.GeometricShape
import BBFM.Binary.LogConcavity.PowerConcavityReflection

open Polynomial BinaryShape BinaryResearch BinaryUniformPower

namespace Swarm.BBFM7.GeometricPower

/-- Ordinary concavity of a nonnegative triple supplies every PC parameter
at least one, without requiring monotonicity of the triple. -/
lemma pc_of_concave (p a b c : ℤ) (hp : 1≤p)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a+c≤2*b) :
    PowerConcaveAt p a b c := by
  have ht := concavity_implies_turan b a c ha hc h
  have h1 := mul_nonneg (show 0≤p-1 by omega) (sub_nonneg.mpr ht)
  have h2 := mul_nonneg hb (show 0≤2*b-a-c by omega)
  unfold PowerConcaveAt
  nlinarith only [h1,h2]

lemma pc_at_of_curvature (p : ℤ) (P : ℤ[X]) (z : ℤ) (hp : 1≤p)
    (hn : ∀ k, 0≤P.coeff k) (hc : 0≤curvature P z) :
    PowerConcaveAt p (intCoeff P (z-1)) (intCoeff P z) (intCoeff P (z+1)) := by
  apply pc_of_concave _ _ _ _ hp (intCoeff_nonneg P hn _)
    (intCoeff_nonneg P hn _) (intCoeff_nonneg P hn _)
  unfold curvature at hc
  omega

/-- Lowering only the right coefficient preserves PC when the left
and middle coefficients are nonnegative. -/
lemma pc_decrease_right (p a b c d : ℤ) (hp : 1≤p)
    (ha : 0≤a) (hb : 0≤b) (hd : d≤c)
    (h : PowerConcaveAt p a b c) : PowerConcaveAt p a b d := by
  rw [powerConcaveAt_iff] at h ⊢
  exact (mul_le_mul_of_nonneg_right hd
    (add_nonneg hb (mul_nonneg (by omega) ha))).trans h

lemma geometric_intCoeff_below (m : ℕ) (z : ℤ)
    (hz : z < (center (2*m) : ℤ)) :
    intCoeff (jump m*numB (2*m)) z =
      intCoeff (uniform (2*jumpLength m)*residual (2*m)) z := by
  by_cases hn : z<0
  · simp [intCoeff,not_le.mpr hn]
  · have he : (z.toNat : ℤ)=z := by omega
    rw [← he,intCoeff_nat,intCoeff_nat,geometric_source_coeff_decomposition,
      geometricCorrection_coeff_low _ _ (by omega),add_zero]

lemma geometric_intCoeff_le_odd (m : ℕ) (hm : Odd m) (z : ℤ) :
    intCoeff (jump m*numB (2*m)) z ≤
      intCoeff (uniform (2*jumpLength m)*residual (2*m)) z := by
  by_cases hn : z<0
  · simp [intCoeff,not_le.mpr hn]
  · have he : (z.toNat : ℤ)=z := by omega
    rw [← he,intCoeff_nat,intCoeff_nat,geometric_source_coeff_decomposition]
    have hc := geometricCorrection_nonpos_of_odd m z.toNat hm
    omega

/-- At the lower boundary of the correction, the even-index case has an
unconditional ordinary curvature margin. -/
lemma geometric_boundary_curvature_even (m : ℕ) (hm : 49≤m)
    (he : Even m) :
    0≤curvature (jump m*numB (2*m)) ((center (2*m)-1 : ℕ) : ℤ) := by
  have hcore := geometric_core_lower_boundary_curvature m hm (jumpLength_of_even m he)
  have hcor := geometricCorrection_curvature_lower m ((center (2*m)-1 : ℕ) : ℤ)
  have ha := (amplitude_bounds (2*m)).2
  have hp := three_power_twice_two (2*m) (by omega)
  rw [geometric_source_decomposition]
  change 0≤curvature (uniform (2*jumpLength m)*residual (2*m)+geometricCorrection m) _
  rw [curvature_add]
  linarith only [hcore,hcor,ha,hp]

/-- Full geometric-source PC transfer for every parameter, including the
signed center correction and both parities at its lower boundary.
No second residual or mixed-defect condition is needed for this step. -/
theorem geometric_source_pc_of_residual (m : ℕ) (hm : 49≤m)
    (p : ℤ) (hp : 1≤p) (hR : PowerConcave p (residual (2*m))) :
    PowerConcave (p+1) (jump m*numB (2*m)) := by
  have hshape := geometric_source_shape m hm
  have hRshape := (strong_even m (by omega)).residualShape
  have hc := center_window (2*m) (by omega)
  have hq := jumpLength_two_le m
  have hstep := center_step m
  have hcore := uniform_preserves_powerConcave (residual (2*m))
    (2*center (2*m)-1) (2*jumpLength m) p hp (by omega)
    hRshape (residual_coeff_pos_even m (by omega) 0 (by omega)) hR
  rw [mul_comm (residual (2*m))] at hcore
  apply powerConcave_of_lower_half _ _ (2*center (2*m+2)) hshape
  intro k hk
  by_cases hlo : k+1<center (2*m)
  · rw [geometric_intCoeff_below m ((k : ℤ)-1) (by omega),
      geometric_intCoeff_below m k (by omega),
      geometric_intCoeff_below m ((k : ℤ)+1) (by omega)]
    exact hcore k
  · by_cases hb : k+1=center (2*m)
    · rcases Nat.even_or_odd m with he | ho
      · have hh := geometric_boundary_curvature_even m hm he
        have hk' : k=center (2*m)-1 := by omega
        rw [← hk'] at hh
        exact pc_at_of_curvature _ _ _ (by omega) hshape.nonneg hh
      · have hL := geometric_intCoeff_below m ((k : ℤ)-1) (by omega)
        have hM := geometric_intCoeff_below m k (by omega)
        have hU := geometric_intCoeff_le_odd m ho ((k : ℤ)+1)
        have hLn : 0 ≤ intCoeff (uniform (2*jumpLength m)*residual (2*m)) ((k : ℤ)-1) := by
          rw [← hL]
          exact intCoeff_nonneg _ hshape.nonneg _
        have hMn : 0 ≤ intCoeff (uniform (2*jumpLength m)*residual (2*m)) k := by
          rw [← hM]
          exact intCoeff_nonneg _ hshape.nonneg _
        rw [hL,hM]
        exact pc_decrease_right _ _ _ _ _ (by omega) hLn hMn hU (hcore k)
    · have hcurv := source_geometric_central_concavity m hm k (by omega) (by omega)
      exact pc_at_of_curvature _ _ _ (by omega) hshape.nonneg hcurv

/-- Exactly the geometric premise of the relaxed DoublePC induction in
PR 52 follows from PC of the previous first residual at parameter 4m-2. -/
theorem doublePC_geometric_of_residual (m : ℕ) (hm : 50≤m)
    (hR : PowerConcave (4*(m : ℤ)-2) (residual (2*(m-1)))) :
    PowerConcave (4*(m : ℤ)-1) (jump (m-1)*numB (2*(m-1))) := by
  have h := geometric_source_pc_of_residual (m-1) (by omega)
    (4*(m : ℤ)-2) (by omega) hR
  have he : 4*(m : ℤ)-2+1=4*(m : ℤ)-1 := by ring
  rwa [he] at h

end Swarm.BBFM7.GeometricPower
