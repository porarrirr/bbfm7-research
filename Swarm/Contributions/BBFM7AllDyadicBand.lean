import Swarm.Contributions.BBFM7UpperBand

open Polynomial Finset BinaryShape BinaryResearch
open Swarm.BBFM7.PrefixBand Swarm.BBFM7.BandGeneric Swarm.BBFM7.UpperBand
namespace Swarm.BBFM7.AllDyadicBand
noncomputable section
set_option maxHeartbeats 0

lemma double_mask_coeff (P : ℤ[X]) (k : ℕ) (hk : 1 ≤ k) :
    (((1+X)^2)*P.comp (X^2)).coeff k =
      P.coeff (k/2)+P.coeff ((k-1)/2) := by
  rw [show ((1+X : ℤ[X])^2)*P.comp (X^2) =
    (1+X)*((1+X)*P.comp (X^2)) by ring,
    ← intCoeff_nat,intCoeff_one_add_X_mul,intCoeff_nat,
    show (k:ℤ)-1=((k-1:ℕ):ℤ) by omega,intCoeff_nat,
    duplicated_coeff,duplicated_coeff]

lemma double_mask_center_slope (P : ℤ[X]) (c : ℕ) (hc : 1 ≤ c) :
    (((1+X)^2)*P.comp (X^2)).coeff (2*c+1)-
      (((1+X)^2)*P.comp (X^2)).coeff (2*c) =
        P.coeff c-P.coeff (c-1) := by
  rw [double_mask_coeff _ _ (by omega),double_mask_coeff _ _ (by omega),
    show (2*c+1)/2=c by omega,show (2*c+1-1)/2=c by omega,
    show (2*c)/2=c by omega,show (2*c-1)/2=c-1 by omega]
  ring

/-- The central layer of the final binomial block has a quantitative
curvature surplus sufficient to pay the entire prefix correction. -/
theorem top_block_margin (m s : ℕ) (hm : 64 ≤ m) (hs : 1 ≤ s)
    (hT : 16*s^2 ≤ m) :
    4*amplitude (2*m) ≤ curvature (sourceBlock m m) ((center (2*m):ℤ)-s) := by
  let Q : ℤ[X] := (1+X)^2*(numB m).comp (X^2)
  let c := 2*center m+1
  let K : ℤ := 3^(m-1)
  have hc0 := center_window m (by omega)
  have hQ : HasShape Q (2*c) := by
    have hh := binomial_comp_square_shape (numB m) (2*center m) 2
      (by omega) (numB_shape m (by omega))
    convert hh using 1
    dsimp [c]
    omega
  have hS := (strong_even (m/2) (by omega)).slopes
    (center (2*(m/2))) (by omega) le_rfl
  rw [← center_even_part m,← numB_even_part m] at hS
  have hpow : K≤(3:ℤ)^(2*(m/2)) := by
    dsimp [K]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hdelta : K≤Q.coeff c-Q.coeff (c-1) := by
    dsimp [Q,c]
    rw [show 2*center m+1-1=2*center m by omega,
      double_mask_center_slope _ _ (by omega)]
    exact hpow.trans hS
  let R := Q-C K*centeredTriangle c 0
  have hRdata := centeredTriangle_subtract Q c 0 K
    (by dsimp [c]; omega) (by dsimp [K]; positivity)
    hQ.support hQ.symm hQ.nonneg (fun k hk => hQ.mono k (by omega))
    (fun k hklo hkhi => by
      have he : k=c := by omega
      rw [he]
      exact hdelta)
  have hR : HasShape R (2*c) :=
    ⟨hRdata.1,hRdata.2.1,hRdata.2.2.1,fun k hk => hRdata.2.2.2 k (by omega)⟩
  have htri : centeredTriangle c 0=(X:ℤ[X])^c := by
    simp [centeredTriangle,uniform]
  have hsplit : Q=R+C K*X^c := by
    dsimp [R]
    rw [htri]
    ring
  have htop : sourceBlock m m=((1+X)^(2*(m-1)))*Q := by
    rw [sourceBlock,tailFactor_self,one_mul,
      show 2*m=2*(m-1)+2 by omega,pow_add]
    dsimp [Q]
    ring
  have hcenter := center_double m
  have hz : (c:ℤ)+((m-1:ℕ):ℤ)-s=(center (2*m):ℤ)-s := by
    dsimp [c]
    omega
  have hRcurv := binomial_central_band R c (m-1) s hR hs (by omega)
  rw [hz] at hRcurv
  have hpay := top_mask_margin m s hm hs hT
  have hA := (amplitude_bounds (2*m)).2
  rw [htop,hsplit,mul_add,curvature_add,
    show ((1+X : ℤ[X])^(2*(m-1)))*(C K*X^c)=
      C K*(X^c*(1+X)^(2*(m-1))) by ring,
    curvature_scale_shift,
    show (center (2*m):ℤ)-s-c=((m-1:ℕ):ℤ)-s by omega]
  change _ ≤ _ + 3^(m-1)*_
  linarith only [hRcurv,hpay,hA]

/-- An expanding unconditional central band for every sufficiently large
even source index. The size of the last dyadic jump is unrestricted. -/
theorem even_band_curvature (m s : ℕ) (hm : 64 ≤ m) (hs : 1 ≤ s)
    (hT : 16*s^2 ≤ m) :
    0 ≤ curvature (numB (2*m)) ((center (2*m):ℤ)-s) := by
  let j := m/2
  have hlinear := linear_offset m s hs hT
  obtain ⟨a,ha,hq⟩ := exists_long_jump m j s hs (by dsimp [j]; omega)
  have hlo := prefix_curvature m j a s (by dsimp [j]; omega) ha hq
  have hhi := top_block_margin m s hm hs hT
  have hmiddle : 0 ≤ curvature (∑ r ∈ Ico (j+1) m, sourceBlock m r)
      ((center (2*m):ℤ)-s) := by
    rw [curvature_sum]
    apply sum_nonneg
    intro r hr
    have hmem := mem_Ico.mp hr
    exact upper_block_band m r s hm (by dsimp [j] at hmem; omega) (by omega) hs hT
  have he : numB (2*m)=prefixNumerator m j+
      (∑ r ∈ Ico (j+1) m, sourceBlock m r)+sourceBlock m m := by
    rw [numB_unrolled,sum_range_succ,
      ← sum_range_add_sum_Ico (sourceBlock m) (show j+1≤m by dsimp [j]; omega),
      sourceBlock_prefix m j (by dsimp [j]; omega)]
    rfl
  rw [he,curvature_add,curvature_add]
  linarith only [hlo,hhi,hmiddle]

theorem even_band_lc (m s k : ℕ) (hm : 64 ≤ m) (hs : 1 ≤ s)
    (hT : 16*s^2 ≤ m) (hk : k+s=center (2*m)) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) ≤
      (numB (2*m)).coeff k^2 := by
  have hc := center_double m
  have hlinear := linear_offset m s hs hT
  have hcurv := even_band_curvature m s hm hs hT
  rw [show (center (2*m):ℤ)-s=(k:ℤ) by omega] at hcurv
  unfold curvature at hcurv
  rw [show (k:ℤ)-1=((k-1:ℕ):ℤ) by omega,
    show (k:ℤ)+1=((k+1:ℕ):ℤ) by omega,
    intCoeff_nat,intCoeff_nat,intCoeff_nat] at hcurv
  apply concavity_implies_turan _ _ _ (numB_nonneg _ _) (numB_nonneg _ _)
  omega

/-- All n at least 128, including odd indices, without a jump hypothesis. -/
theorem all_band_lc (n s k : ℕ) (hn : 128 ≤ n) (hs : 1 ≤ s)
    (hT : 16*s^2 ≤ n/2) (hk : k+s=center n) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1) ≤ (numB n).coeff k^2 := by
  rw [center_even_part n] at hk
  rw [numB_even_part n]
  exact even_band_lc (n/2) s k (by omega) hs hT hk

end
end Swarm.BBFM7.AllDyadicBand
