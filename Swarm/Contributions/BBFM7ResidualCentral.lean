import Swarm.Contributions.BBFM7ResidualCentralBudget

open Polynomial Finset BinaryShape BinaryResearch
open Swarm.BBFM7.MassNormalization Swarm.BBFM7.ResidualCentralBlocks
open Swarm.BBFM7.ResidualCentralAssembly Swarm.BBFM7.ResidualCentralBudget

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace Swarm.BBFM7.ResidualCentral

/-- Removing a nonnegative central monomial not exceeding the central
slope preserves all four components of the symmetric shape invariant. -/
lemma remove_center_shape (Q : ℤ[X]) (d : ℕ) (K : ℤ)
    (hd : 1≤d) (hs : HasShape Q (2*d)) (hK : 0≤K)
    (hk : K≤Q.coeff d-Q.coeff (d-1)) :
    HasShape (Q-C K*X^d) (2*d) := by
  have hc (i : ℕ) :
      (Q-C K*X^d).coeff i = Q.coeff i - if i=d then K else 0 := by
    by_cases h : i=d
    · subst i
      simp [coeff_sub, coeff_C_mul, coeff_X_pow]
    · simp [coeff_sub, coeff_C_mul, coeff_X_pow, h, Ne.symm h]
  constructor
  · intro i hi
    rw [hc, hs.support i hi, ite_eq_right (by omega)]
    ring
  · intro i hi
    rw [hc, hc, hs.symm i hi]
    by_cases h : i=d
    · have he : 2*d-i=d := by omega
      rw [ite_eq_left h, ite_eq_left he]
    · rw [ite_eq_right h, ite_eq_right (by omega : 2*d-i≠d)]
  · intro i
    rw [hc]
    by_cases h : i=d
    · subst i
      rw [ite_eq_left rfl]
      linarith [hs.nonneg (d-1)]
    · rw [ite_eq_right h, sub_zero]
      exact hs.nonneg i
  · intro i hi
    rw [hc, hc, ite_eq_right (by omega : i≠d), sub_zero]
    by_cases h : i+1=d
    · rw [ite_eq_left h, h, show i=d-1 by omega]
      omega
    · rw [ite_eq_right h, sub_zero]
      exact hs.mono i hi

noncomputable def smoothingCore (m : ℕ) : ℤ[X] :=
  (1+X)^2*(numB m).comp (X^2)

lemma smoothingCore_coeff (m k : ℕ) (hk : 1≤k) :
    (smoothingCore m).coeff k =
      (numB m).coeff (k/2)+(numB m).coeff ((k-1)/2) := by
  let D : ℤ[X] := (1+X)*(numB m).comp (X^2)
  have he : smoothingCore m=(1+X)*D := by unfold smoothingCore D; ring
  rw [he, ← intCoeff_nat, intCoeff_one_add_X_mul,
    show (k:ℤ)-1=((k-1:ℕ):ℤ) by omega, intCoeff_nat, intCoeff_nat]
  unfold D
  rw [duplicated_coeff, duplicated_coeff]

lemma smoothingCore_shape (m : ℕ) (hm : 2≤m) :
    HasShape (smoothingCore m) (2*(2*center m+1)) := by
  unfold smoothingCore
  convert binomial_comp_square_shape (numB m) (2*center m) 2 (by decide)
    (numB_shape m hm) using 1 <;> omega

lemma smoothingCore_slope (m : ℕ) (hm : 1024≤m) :
    (3:ℤ)^(m-1) ≤ (smoothingCore m).coeff (2*center m+1) -
      (smoothingCore m).coeff (2*center m+1-1) := by
  have hc := center_window m (by omega)
  rw [smoothingCore_coeff _ _ (by omega), smoothingCore_coeff _ _ (by omega)]
  rw [show (2*center m+1)/2=center m by omega,
    show (2*center m+1-1)/2=center m by omega,
    show (2*center m+1-1-1)/2=center m-1 by omega]
  have hs := (strong_even (m/2) (by omega)).slopes (center (2*(m/2))) (by omega) le_rfl
  rw [← center_even_part m, ← numB_even_part m] at hs
  have hp : (3:ℤ)^(m-1) ≤ 3^(2*(m/2)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [hs,hp]

lemma shift_scale_coeff (B : ℤ[X]) (d k : ℕ) (K : ℤ) (hk : d≤k) :
    (B*(C K*X^d)).coeff k = K*B.coeff (k-d) := by
  rw [show B*(C K*X^d)=C K*(B*X^d) by ring,
    coeff_C_mul, coeff_mul_X_pow', ite_eq_left hk]

lemma shift_scale_curvature (B : ℤ[X]) (d j : ℕ) (K : ℤ) (hj : 1≤j) :
    curvature (B*(C K*X^d)) ((d:ℤ)+j) = K*curvature B j := by
  have h0 := shift_scale_coeff B d (d+j) K (by omega)
  have hl := shift_scale_coeff B d (d+j-1) K (by omega)
  have hr := shift_scale_coeff B d (d+j+1) K (by omega)
  rw [show d+j-d=j by omega] at h0
  rw [show d+j-1-d=j-1 by omega] at hl
  rw [show d+j+1-d=j+1 by omega] at hr
  unfold curvature
  rw [show (d:ℤ)+j=((d+j:ℕ):ℤ) by push_cast; ring,
    show ((d+j:ℕ):ℤ)-1=((d+j-1:ℕ):ℤ) by omega,
    show ((d+j:ℕ):ℤ)+1=((d+j+1:ℕ):ℤ) by omega,
    show (j:ℤ)-1=((j-1:ℕ):ℤ) by omega,
    show (j:ℤ)+1=((j+1:ℕ):ℤ) by omega]
  simp only [intCoeff_nat, h0,hl,hr]
  ring

/-- The top residual block pays the exact mass bound for the entire low
prefix. The strict contribution is supplied by its known central slope. -/
theorem top_residual_margin (m u : ℕ) (hm : 1024≤m)
    (hu : 64*(u+1)^2≤m) :
    4*A m*5^(m/2) ≤ curvature (residualBlock m m) ((center (2*m):ℤ)-1-u) := by
  let d := 2*center m+1
  let t := m-2
  let K : ℤ := 3^(m-1)
  let B : ℤ[X] := (1+X)^(2*t+1)
  let Q := smoothingCore m-C K*X^d
  have hs : HasShape Q (2*d) :=
    remove_center_shape _ d K (by dsimp [d]; omega) (smoothingCore_shape m (by omega))
      (by dsimp [K]; positivity) (smoothingCore_slope m hm)
  have hb : 8*(u+1)^2≤t+1 := by dsimp [t]; omega
  have hu1 : u+1≤(u+1)^2 := by nlinarith [Nat.zero_le u]
  have hj : 1≤t-u := by dsimp [t]; omega
  have hcurv := odd_mask_curvature Q d t u hs hb
  change 0≤curvature (B*Q) ((d:ℤ)+t-u) at hcurv
  have hc := center_double m
  have hz : (d:ℤ)+t-u=(center (2*m):ℤ)-1-u := by dsimp [d,t]; omega
  have he : residualBlock m m=B*Q+B*(C K*X^d) := by
    unfold residualBlock maskedBlock
    rw [tailFactor_self, one_mul]
    dsimp [B,Q,smoothingCore,t]
    have hp : 2*m-1=2*(m-2)+1+2 := by omega
    rw [hp,pow_add]
    ring
  have hshift := shift_scale_curvature B d (t-u) K hj
  have htz : ((t-u:ℕ):ℤ)=(t:ℤ)-u := by omega
  rw [htz, show (d:ℤ)+((t:ℤ)-u)=(d:ℤ)+t-u by ring] at hshift
  have hmarg := binomial_pays_prefix m u hm hu
  change 4*(2:ℤ)^(2*m)*5^(m/2)≤K*curvature B ((t:ℤ)-u) at hmarg
  have hamp : A m≤(2:ℤ)^(2*m) := (amplitude_bounds (2*m)).2
  have hp := mul_le_mul_of_nonneg_right hamp (show 0≤(4:ℤ)*5^(m/2) by positivity)
  rw [he, curvature_add, ← hz, hshift]
  nlinarith only [hp,hmarg,hcurv]

/-- A growing all-parameter PC band of the literal corrected first residual.
This is independent of the reverse-variation hypothesis. -/
theorem residual_central_curvature (m u : ℕ) (hm : 1024≤m)
    (hu : 1≤u) (hb : 64*(u+1)^2≤m) :
    0≤curvature (residual (2*m)) ((center (2*m):ℤ)-1-u) :=
  residual_central_of_margin m u hm hu hb (top_residual_margin m u hm hb)

theorem residual_central_pc (m u : ℕ) (p : ℤ) (hm : 1024≤m)
    (hp : 1≤p) (hu : 1≤u) (hb : 64*(u+1)^2≤m) :
    let z : ℤ := (center (2*m):ℤ)-1-u
    PowerConcaveAt p (intCoeff (residual (2*m)) (z-1))
      (intCoeff (residual (2*m)) z) (intCoeff (residual (2*m)) (z+1)) := by
  dsimp only
  let z : ℤ := (center (2*m):ℤ)-1-u
  let R := residual (2*m)
  have hs := (strong_even m (by omega)).residualShape
  have hc := center_window (2*m) (by omega)
  have hl := intCoeff_mono R (2*center (2*m)-1) hs (z-1) (by dsimp [z]; omega)
  have hr := intCoeff_mono R (2*center (2*m)-1) hs z (by dsimp [z]; omega)
  rw [show z-1+1=z by ring] at hl
  exact Swarm.BBFM7CentralAndGeomPC.powerConcaveAt_of_concave_mono p _ _ _ hp
    (intCoeff_nonneg R hs.nonneg z) hl hr
    (residual_central_curvature m u hm hu hb)


/-- Index form of the unconditional central residual PC band. -/
theorem residual_central_pc_at_index (r k : ℕ) (p : ℤ) (hm : 1024≤r)
    (hp : 1≤p) (hu : 1≤center (2*r)-1-k)
    (hb : 64*((center (2*r)-1-k)+1)^2≤r) :
    PowerConcaveAt p (intCoeff (residual (2*r)) ((k:ℤ)-1))
      (intCoeff (residual (2*r)) k) (intCoeff (residual (2*r)) ((k:ℤ)+1)) := by
  let u := center (2*r)-1-k
  have hz : (center (2*r):ℤ)-1-(u:ℤ)=(k:ℤ) := by dsimp [u]; omega
  have h := residual_central_pc r u p hm hp (by dsimp [u]; omega) (by dsimp [u]; omega)
  dsimp only at h
  rw [hz] at h
  exact h

#print axioms residual_central_pc_at_index

#print axioms top_residual_margin
#print axioms residual_central_curvature
#print axioms residual_central_pc
end Swarm.BBFM7.ResidualCentral
