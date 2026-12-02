import BBFM.Binary.GeometricBoundary
import BBFM.Binary.SourceCentralLC

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7.CentralOffsetTwo

set_option maxHeartbeats 0

lemma intCoeff_C_mul_local (a : ℤ) (Q : ℤ[X]) (z : ℤ) :
    intCoeff (C a * Q) z = a * intCoeff Q z := by
  unfold intCoeff
  split_ifs <;> simp

lemma curvature_second_difference (P : ℤ[X]) (z : ℤ) :
    curvature P z = -intCoeff ((1 - X) * ((1 - X) * P)) (z + 1) := by
  simp only [curvature, intCoeff_one_sub_X_mul]
  rw [show z + 1 - 1 = z by ring]
  ring

lemma mask14_expansion (Q : ℤ[X]) (z : ℤ) :
    curvature (((1 + X)^14 : ℤ[X]) * Q) z =
      (-1 : ℤ) * intCoeff Q (z + 1 - (0 : ℕ)) +
      (-12 : ℤ) * intCoeff Q (z + 1 - (1 : ℕ)) +
      (-64 : ℤ) * intCoeff Q (z + 1 - (2 : ℕ)) +
      (-196 : ℤ) * intCoeff Q (z + 1 - (3 : ℕ)) +
      (-364 : ℤ) * intCoeff Q (z + 1 - (4 : ℕ)) +
      (-364 : ℤ) * intCoeff Q (z + 1 - (5 : ℕ)) +
      (572 : ℤ) * intCoeff Q (z + 1 - (7 : ℕ)) +
      (858 : ℤ) * intCoeff Q (z + 1 - (8 : ℕ)) +
      (572 : ℤ) * intCoeff Q (z + 1 - (9 : ℕ)) +
      (-364 : ℤ) * intCoeff Q (z + 1 - (11 : ℕ)) +
      (-364 : ℤ) * intCoeff Q (z + 1 - (12 : ℕ)) +
      (-196 : ℤ) * intCoeff Q (z + 1 - (13 : ℕ)) +
      (-64 : ℤ) * intCoeff Q (z + 1 - (14 : ℕ)) +
      (-12 : ℤ) * intCoeff Q (z + 1 - (15 : ℕ)) +
      (-1 : ℤ) * intCoeff Q (z + 1 - (16 : ℕ)) := by
  have hmask : (1 - X : ℤ[X]) * ((1 - X) * (1 + X)^14) =
      C (1 : ℤ) * X ^ 0 +
        C (12 : ℤ) * X ^ 1 +
        C (64 : ℤ) * X ^ 2 +
        C (196 : ℤ) * X ^ 3 +
        C (364 : ℤ) * X ^ 4 +
        C (364 : ℤ) * X ^ 5 +
        C (-572 : ℤ) * X ^ 7 +
        C (-858 : ℤ) * X ^ 8 +
        C (-572 : ℤ) * X ^ 9 +
        C (364 : ℤ) * X ^ 11 +
        C (364 : ℤ) * X ^ 12 +
        C (196 : ℤ) * X ^ 13 +
        C (64 : ℤ) * X ^ 14 +
        C (12 : ℤ) * X ^ 15 +
        C (1 : ℤ) * X ^ 16 := by
    norm_num
    ring
  have he : (1 - X : ℤ[X]) * ((1 - X) * (((1 + X)^14) * Q)) =
      ((1 - X) * ((1 - X) * (1 + X)^14)) * Q := by ring
  rw [curvature_second_difference, he, hmask]
  simp only [add_mul, intCoeff_add, mul_assoc, intCoeff_C_mul_local, intCoeff_X_pow_mul]
  ring

/-- Fourteen Bernoulli factors give concavity two positions below the new
center of every even-degree symmetric unimodal input. -/
theorem mask14_offset2 (Q : ℤ[X]) (c : ℕ) (hQ : HasShape Q (2 * c)) :
    0 ≤ curvature (((1 + X)^14 : ℤ[X]) * Q) ((c : ℤ) + 5) := by
  have hr (i : ℤ) : intCoeff Q ((c : ℤ) + i) = intCoeff Q ((c : ℤ) - i) := by
    have h := intCoeff_reflection Q (2*c) hQ.support hQ.symm ((c : ℤ) + i)
    rw [show ((2*c : ℕ) : ℤ) - ((c : ℤ) + i) = (c : ℤ) - i by omega] at h
    exact h.symm
  have hm (i : ℤ) (hi : 1 ≤ i) :
      intCoeff Q ((c : ℤ) - (i + 1)) ≤ intCoeff Q ((c : ℤ) - i) := by
    have h := intCoeff_mono Q (2*c) hQ ((c : ℤ) - (i+1)) (by omega)
    rw [show (c : ℤ) - (i+1) + 1 = (c : ℤ) - i by ring] at h
    exact h
  rw [mask14_expansion,
    show (c : ℤ) + 5 + 1 - (0 : ℕ) = (c : ℤ) + 6 by omega,
    show (c : ℤ) + 5 + 1 - (1 : ℕ) = (c : ℤ) + 5 by omega,
    show (c : ℤ) + 5 + 1 - (2 : ℕ) = (c : ℤ) + 4 by omega,
    show (c : ℤ) + 5 + 1 - (3 : ℕ) = (c : ℤ) + 3 by omega,
    show (c : ℤ) + 5 + 1 - (4 : ℕ) = (c : ℤ) + 2 by omega,
    show (c : ℤ) + 5 + 1 - (5 : ℕ) = (c : ℤ) + 1 by omega,
    show (c : ℤ) + 5 + 1 - (7 : ℕ) = (c : ℤ) - 1 by omega,
    show (c : ℤ) + 5 + 1 - (8 : ℕ) = (c : ℤ) - 2 by omega,
    show (c : ℤ) + 5 + 1 - (9 : ℕ) = (c : ℤ) - 3 by omega,
    show (c : ℤ) + 5 + 1 - (11 : ℕ) = (c : ℤ) - 5 by omega,
    show (c : ℤ) + 5 + 1 - (12 : ℕ) = (c : ℤ) - 6 by omega,
    show (c : ℤ) + 5 + 1 - (13 : ℕ) = (c : ℤ) - 7 by omega,
    show (c : ℤ) + 5 + 1 - (14 : ℕ) = (c : ℤ) - 8 by omega,
    show (c : ℤ) + 5 + 1 - (15 : ℕ) = (c : ℤ) - 9 by omega,
    show (c : ℤ) + 5 + 1 - (16 : ℕ) = (c : ℤ) - 10 by omega]
  rw [hr 6, hr 5, hr 4, hr 3, hr 2, hr 1]
  have h12 : intCoeff Q ((c : ℤ) - 2) ≤ intCoeff Q ((c : ℤ) - 1) := by simpa using hm 1 (by norm_num)
  have h23 : intCoeff Q ((c : ℤ) - 3) ≤ intCoeff Q ((c : ℤ) - 2) := by simpa using hm 2 (by norm_num)
  have h34 : intCoeff Q ((c : ℤ) - 4) ≤ intCoeff Q ((c : ℤ) - 3) := by simpa using hm 3 (by norm_num)
  have h45 : intCoeff Q ((c : ℤ) - 5) ≤ intCoeff Q ((c : ℤ) - 4) := by simpa using hm 4 (by norm_num)
  have h56 : intCoeff Q ((c : ℤ) - 6) ≤ intCoeff Q ((c : ℤ) - 5) := by simpa using hm 5 (by norm_num)
  have h67 : intCoeff Q ((c : ℤ) - 7) ≤ intCoeff Q ((c : ℤ) - 6) := by simpa using hm 6 (by norm_num)
  have h78 : intCoeff Q ((c : ℤ) - 8) ≤ intCoeff Q ((c : ℤ) - 7) := by simpa using hm 7 (by norm_num)
  have h89 : intCoeff Q ((c : ℤ) - 9) ≤ intCoeff Q ((c : ℤ) - 8) := by simpa using hm 8 (by norm_num)
  have h910 : intCoeff Q ((c : ℤ) - 10) ≤ intCoeff Q ((c : ℤ) - 9) := by simpa using hm 9 (by norm_num)
  linarith only [h12, h23, h34, h45, h56, h67, h78, h89, h910]

theorem smoothing_offset2 (m : ℕ) (hm : 49 ≤ m) :
    0 ≤ curvature ((1+X)^(2*m+2)*(numB (m+1)).comp (X^2))
      ((center (2*m+2)-2 : ℕ) : ℤ) := by
  let c := center (2*m+2)-7
  have hc := center_window (2*m+2) (by omega)
  have hcenter := center_double (m+1)
  rw [show 2*(m+1)=2*m+2 by omega] at hcenter
  have hshape := binomial_comp_square_shape (numB (m+1)) (2*center (m+1))
    (2*m+2-14) (by omega) (numB_shape (m+1) (by omega))
  have hd : 2*(2*center (m+1))+(2*m+2-14)=2*c := by
    dsimp [c]
    omega
  rw [hd] at hshape
  have hh := mask14_offset2 _ c hshape
  have he : ((1+X)^14 : ℤ[X])*((1+X)^(2*m+2-14)*(numB (m+1)).comp (X^2)) =
      (1+X)^(2*m+2)*(numB (m+1)).comp (X^2) := by
    rw [← mul_assoc, ← pow_add, show 14+(2*m+2-14)=2*m+2 by omega]
  rw [he] at hh
  have hz : (c : ℤ)+5=((center (2*m+2)-2 : ℕ) : ℤ) := by
    dsimp [c]
    omega
  rw [hz] at hh
  exact hh

theorem geometric_offset2 (m : ℕ) (hm : 49 ≤ m) :
    0 ≤ curvature (jump m * numB (2*m)) ((center (2*m+2)-2 : ℕ) : ℤ) := by
  have hc := center_window (2*m) (by omega)
  have hs := center_step m
  have hq := jumpLength_two_le m
  by_cases h : jumpLength m = 2
  · rw [show center (2*m+2)-2=center (2*m)-1 by omega]
    have hcore := geometric_core_lower_boundary_curvature m hm h
    have he := geometricCorrection_curvature_lower m (center (2*m)-1 : ℕ)
    have ha := (amplitude_bounds (2*m)).2
    have hp := three_power_twice_two (2*m) (by omega)
    rw [geometric_source_decomposition]
    change 0 ≤ curvature (uniform (2*jumpLength m)*residual (2*m)+geometricCorrection m) _
    rw [curvature_add]
    linarith
  · exact source_geometric_central_concavity m hm _ (by omega) (by omega)

theorem even_offset2 (m : ℕ) (hm : 49 ≤ m) :
    (numB (2*m+2)).coeff (center (2*m+2)-3) *
      (numB (2*m+2)).coeff (center (2*m+2)-1) ≤
        ((numB (2*m+2)).coeff (center (2*m+2)-2))^2 := by
  have hc := center_window (2*m+2) (by omega)
  have hh : 0 ≤ curvature (numB (2*m+2)) ((center (2*m+2)-2 : ℕ) : ℤ) := by
    rw [numB_even_recurrence, curvature_add]
    exact add_nonneg (geometric_offset2 m hm) (smoothing_offset2 m hm)
  dsimp only [curvature] at hh
  rw [show ((center (2*m+2)-2 : ℕ) : ℤ)-1=((center (2*m+2)-3 : ℕ) : ℤ) by omega,
    show ((center (2*m+2)-2 : ℕ) : ℤ)+1=((center (2*m+2)-1 : ℕ) : ℤ) by omega,
    intCoeff_nat, intCoeff_nat, intCoeff_nat] at hh
  exact concavity_implies_turan _ _ _ (numB_nonneg _ _) (numB_nonneg _ _) (by omega)

theorem second_beside_center (n : ℕ) (hn : 100 ≤ n) :
    (numB n).coeff (center n-3)*(numB n).coeff (center n-1) ≤
        ((numB n).coeff (center n-2))^2 ∧
    (numB n).coeff (center n+1)*(numB n).coeff (center n+3) ≤
        ((numB n).coeff (center n+2))^2 := by
  have hh := even_offset2 (n/2-1) (by omega)
  rw [show 2*(n/2-1)+2=2*(n/2) by omega] at hh
  rw [← numB_even_part n, ← center_even_part n] at hh
  refine ⟨hh, ?_⟩
  have hc := center_window n (by omega)
  have hshape := numB_shape n (by omega)
  have h1 := hshape.symm (center n-1) (by omega)
  have h2 := hshape.symm (center n-2) (by omega)
  have h3 := hshape.symm (center n-3) (by omega)
  rw [show 2*center n-(center n-1)=center n+1 by omega] at h1
  rw [show 2*center n-(center n-2)=center n+2 by omega] at h2
  rw [show 2*center n-(center n-3)=center n+3 by omega] at h3
  rw [← h1, ← h2, ← h3, mul_comm]
  exact hh

end Swarm.BBFM7.CentralOffsetTwo
