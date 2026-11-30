import BBFM.Binary.GeometricLC
import BBFM.Binary.LogConcavity.UniformPowerPolynomial
import BBFM.Binary.LogConcavity.PowerConcavityReflection

open Polynomial Finset BinaryResearch BinaryShape

namespace Swarm.BBFM7.GeometricSecond

/-- A second Bernoulli quotient of the center-corrected source. -/
noncomputable def secondResidual (n : ℕ) : ℤ[X] :=
  residual n /ₘ (X - C (-1))

lemma neg_one_pow_reflected (d k : ℕ) (hk : k ≤ d)
    (hd : (-1 : ℤ)^d = -1) :
    (-1 : ℤ)^(d-k) = -((-1 : ℤ)^k) := by
  have hp : (-1 : ℤ)^(d-k) * (-1)^k = -1 := by
    rw [← pow_add, Nat.sub_add_cancel hk, hd]
  have hs : (-1 : ℤ)^k * (-1)^k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (-1 : ℤ)^(d-k) = ((-1 : ℤ)^(d-k) * (-1)^k) * (-1)^k := by
      rw [mul_assoc, hs, mul_one]
    _ = -((-1 : ℤ)^k) := by rw [hp]; ring

/-- An odd-degree symmetric polynomial vanishes at -1. -/
lemma odd_symmetric_eval (P : ℤ[X]) (c : ℕ) (hc : 0 < c)
    (hdeg : P.natDegree ≤ 2*c-1)
    (hsymm : ∀ k ≤ 2*c-1, P.coeff k = P.coeff (2*c-1-k)) :
    P.eval (-1) = 0 := by
  let d := 2*c-1
  have hd : (-1 : ℤ)^d = -1 := by
    have he : d = 2*(c-1)+1 := by dsimp [d]; omega
    rw [he, pow_add, pow_mul]
    norm_num
  let f : ℕ → ℤ := fun k => P.coeff k * (-1)^k
  have hrev : (∑ k ∈ range (d+1), f (d-k)) = ∑ k ∈ range (d+1), f k :=
    sum_range_reflect f (d+1)
  have hneg : (∑ k ∈ range (d+1), f (d-k)) =
      -(∑ k ∈ range (d+1), f k) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    have hkd : k ≤ d := Nat.le_of_lt_succ (mem_range.mp hk)
    dsimp [f]
    rw [← hsymm k hkd, neg_one_pow_reflected d k hkd hd]
    ring
  rw [eval_eq_sum_range' (show P.natDegree < d+1 by omega)]
  change (∑ k ∈ range (d+1), f k) = 0
  linarith only [hrev,hneg]

theorem secondResidual_identity (n : ℕ) (hc : 0 < center n) :
    (1+X)*secondResidual n = residual n := by
  have he : (1+(X : ℤ[X])) = X-C (-1) := by simp; ring
  rw [he]
  unfold secondResidual
  apply mul_divByMonic_eq_iff_isRoot.mpr
  unfold IsRoot
  exact odd_symmetric_eval (residual n) (center n) hc (residual_degree_le n)
    (fun k hk => residual_symmetry n k hc hk)

lemma secondResidual_degree (n : ℕ) :
    (secondResidual n).natDegree ≤ 2*center n-2 := by
  unfold secondResidual
  rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
  have h := residual_degree_le n
  omega

lemma secondResidual_support (n k : ℕ) (hk : 2*center n-2 < k) :
    (secondResidual n).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt ((secondResidual_degree n).trans_lt hk)

lemma secondResidual_reflect (n : ℕ) (hc : 0 < center n) :
    (secondResidual n).reflect (2*center n-2) = secondResidual n := by
  have hD : 1+(2*center n-2)=2*center n-1 := by omega
  have hd : (1+(X : ℤ[X])).natDegree ≤ 1 := by
    rw [add_comm, ← C_1, natDegree_X_add_C]
  have hm := reflect_mul (1+X) (secondResidual n) hd (secondResidual_degree n)
  have hf : (1+(X : ℤ[X])).reflect 1 = 1+X := by
    rw [reflect_add, reflect_one, reflect_one_X]
    simp [add_comm]
  rw [hD, hf, secondResidual_identity n hc, residual_reflect n hc] at hm
  apply mul_left_cancel₀ one_add_X_ne_zero
  exact hm.symm.trans (secondResidual_identity n hc).symm

lemma secondResidual_symmetry (n k : ℕ) (hc : 0 < center n)
    (hk : k ≤ 2*center n-2) :
    (secondResidual n).coeff k = (secondResidual n).coeff (2*center n-2-k) := by
  have h := congrArg (fun P : ℤ[X] => P.coeff k) (secondResidual_reflect n hc)
  rw [coeff_reflect, revAt_le hk] at h
  exact h.symm

lemma secondResidual_zero (n : ℕ) (hc : 0 < center n) :
    (secondResidual n).coeff 0 = b n := by
  have h := intCoeff_one_add_X_mul (secondResidual n) (0 : ℤ)
  rw [secondResidual_identity n hc] at h
  norm_num [intCoeff, residual_coeff_zero n hc] at h
  exact h.symm

lemma secondResidual_one (n : ℕ) (hc : 1 < center n) :
    (secondResidual n).coeff 1 = (numB n).coeff 1 - 2*b n := by
  have hr := intCoeff_one_add_X_mul (secondResidual n) (1 : ℤ)
  rw [secondResidual_identity n (by omega)] at hr
  norm_num [intCoeff, secondResidual_zero n (by omega)] at hr
  have hs := intCoeff_one_add_X_mul (residual n) (1 : ℤ)
  norm_num [intCoeff, residual_coeff_zero n (by omega)] at hs
  have he := numB_coeff_off_center n 1 (by omega)
  rw [← he] at hs
  linarith only [hr,hs]

lemma secondResidual_stride (n k : ℕ) (hc : 0 < center n) :
    (secondResidual n).coeff (k+2)-(secondResidual n).coeff k =
      (residual n).coeff (k+2)-(residual n).coeff (k+1) := by
  have h1 := intCoeff_one_add_X_mul (secondResidual n) ((k+1 : ℕ) : ℤ)
  have h2 := intCoeff_one_add_X_mul (secondResidual n) ((k+2 : ℕ) : ℤ)
  rw [secondResidual_identity n hc,
    show ((k+1 : ℕ) : ℤ)-1=(k : ℤ) by omega, intCoeff_nat, intCoeff_nat,
    intCoeff_nat] at h1
  rw [secondResidual_identity n hc,
    show ((k+2 : ℕ) : ℤ)-1=((k+1 : ℕ) : ℤ) by omega, intCoeff_nat, intCoeff_nat,
    intCoeff_nat] at h2
  linarith only [h1,h2]

lemma first_moment_lower (m : ℕ) :
    (m : ℤ)*b (2*m) ≤ (numB (2*m)).coeff 1 := by
  rw [b_even_sum, coeff_one_moment]
  have h := BinaryMoments.mean_ge_half m (fun j => (b j : ℝ))
    (by intro i j hij; dsimp; exact_mod_cast b_mono hij)
  dsimp [BinaryMoments.mass, BinaryMoments.moment₁] at h
  exact_mod_cast h

/-- The second quotient is strictly positive throughout its support.
Adjacent monotonicity is not asserted: the stride identity alone proves
monotonicity of each of its two parity subsequences in the lower half. -/
theorem secondResidual_positive (m k : ℕ) (hm : 5 ≤ m)
    (hk : k ≤ 2*center (2*m)-2) :
    0 < (secondResidual (2*m)).coeff k := by
  let c := center (2*m)
  have hcm : m ≤ c := by dsimp [c]; rw [center_double]; omega
  have hc : 1 < c := by omega
  have hR : HasShape (residual (2*m)) (2*c-1) := by
    by_cases hsmall : m ≤ 48
    · exact BinaryCertificate.residual_shape_even_le96 m hm hsmall
    · exact (strong_even m (by omega)).residualShape
  have h0 : 0 < (secondResidual (2*m)).coeff 0 := by
    rw [secondResidual_zero _ (by omega)]
    exact b_pos _
  have h1 : 0 < (secondResidual (2*m)).coeff 1 := by
    rw [secondResidual_one _ hc]
    have h := first_moment_lower m
    have hb := b_pos (2*m)
    have hp := mul_pos (show 0 < (m : ℤ)-2 by omega) hb
    nlinarith only [h,hp]
  have hlower : ∀ j : ℕ, j < c → 0 < (secondResidual (2*m)).coeff j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases hj0 : j=0
      · simpa only [hj0] using h0
      by_cases hj1 : j=1
      · simpa only [hj1] using h1
      have ht := secondResidual_stride (2*m) (j-2) (by omega)
      rw [show j-2+2=j by omega, show j-2+1=j-1 by omega] at ht
      have hmono := hR.mono (j-1) (by omega)
      rw [show j-1+1=j by omega] at hmono
      have hprev := ih (j-2) (by omega) (by omega)
      linarith only [ht,hmono,hprev]
  by_cases hlow : k < c
  · exact hlower k hlow
  · rw [secondResidual_symmetry _ _ (by omega) hk]
    exact hlower _ (by omega)

theorem secondResidual_nonneg (m k : ℕ) (hm : 5 ≤ m) :
    0 ≤ (secondResidual (2*m)).coeff k := by
  by_cases hk : k ≤ 2*center (2*m)-2
  · exact (secondResidual_positive m k hm hk).le
  · rw [secondResidual_support _ _ (by omega)]

/-- If a reflected progression has a nonnegative left half and a quantitative
slope band, the unpaired part retains one full quantitative slope. -/
lemma antisymmetric_progression_strong (delta : ℤ → ℤ) (C k K : ℤ) (q : ℕ)
    (ha : ∀ z, delta (2*C-z) = -delta z)
    (hn : ∀ z, z ≤ C → 0 ≤ delta z)
    (hs : ∀ z, C-q ≤ z → z < C → K ≤ delta z)
    (hklo : C ≤ k) (hkhi : k ≤ C+q-2) :
    K ≤ ∑ j ∈ range q, delta (k-2*j) := by
  let t := (k-C).toNat
  have ht : (t : ℤ) = k-C := by dsimp [t]; omega
  have htq : t+1 ≤ q := by omega
  have hzero : (∑ j ∈ range (t+1), delta (k-2*j)) = 0 := by
    have href := sum_range_reflect (fun j : ℕ => delta (k-2*j)) (t+1)
    have hneg : (∑ j ∈ range (t+1), delta (k-2*((t+1-1-j : ℕ) : ℤ))) =
        -(∑ j ∈ range (t+1), delta (k-2*j)) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro j hj
      have hjt : j ≤ t := Nat.le_of_lt_succ (mem_range.mp hj)
      have he : k-2*((t+1-1-j : ℕ) : ℤ)=2*C-(k-2*j) := by
        simp only [Nat.add_sub_cancel, Nat.cast_sub hjt]
        omega
      rw [he,ha]
    linarith only [href,hneg]
  rw [← sum_range_add_sum_Ico (fun j : ℕ => delta (k-2*j)) htq,hzero,zero_add]
  have hmem : t+1 ∈ Ico (t+1) q := mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hterm : ∀ j ∈ Ico (t+1) q, 0 ≤ delta (k-2*j) := by
    intro j hj
    apply hn
    have hjt := (mem_Ico.mp hj).1
    omega
  have hstrong : K ≤ delta (k-2*((t+1 : ℕ) : ℤ)) := hs _ (by omega) (by omega)
  exact hstrong.trans (single_le_sum hterm hmem)

noncomputable def geomResidual (m : ℕ) : ℤ[X] :=
  jump m * residual (2*m) + signedCorrection m

lemma geomResidual_split (m : ℕ) :
    residual (2*m+2) = geomResidual m + smoothing (m+1) := by
  rw [residual_recurrence, geomResidual, smoothing, signedCorrection,
    show 2*(m+1)-1=2*m+1 by omega]
  ring

lemma geometric_core_intCoeff (m : ℕ) (z : ℤ) :
    intCoeff (jump m * residual (2*m)) z =
      ∑ j ∈ range (jumpLength m), intCoeff (residual (2*m)) (z-2*j) := by
  rw [mul_comm, jump_geometric]
  exact intCoeff_mul_evenGeometric (residual (2*m)) (jumpLength m) z

/-- The uncorrected geometric term already has a large slope on the whole
lower central correction interval, not just nonnegative slope. -/
theorem geometric_core_slope (m k : ℕ) (hm : 49 ≤ m)
    (hklo : center (2*m) ≤ k) (hkhi : k ≤ center (2*m)+jumpLength m-2) :
    (3 : ℤ)^(2*m)+2*2^(2*m) ≤
      (jump m * residual (2*m)).coeff k -
        (jump m * residual (2*m)).coeff (k-1) := by
  let c := center (2*m)
  let q := jumpLength m
  let P := residual (2*m)
  let delta := firstDifference P
  have hcw : 2*m+2 < c := center_window (2*m) (by omega)
  have hq : q ≤ 2*m+2 := jumpLength_le m
  have hP : HasShape P (2*c-1) := (strong_even m (by omega)).residualShape
  have ha : ∀ z, delta (2*(c : ℤ)-z) = -delta z := by
    intro z
    have h := firstDifference_reflect P (2*c-1) hP z
    rw [show ((2*c-1 : ℕ) : ℤ)-z+1=2*(c : ℤ)-z by omega] at h
    exact h
  have hn : ∀ z, z ≤ (c : ℤ) → 0 ≤ delta z := by
    intro z hz
    exact firstDifference_lower_nonneg P c (by omega) hP z hz
  have hs : ∀ z, (c : ℤ)-q ≤ z → z < c →
      (3 : ℤ)^(2*m)+2*2^(2*m) ≤ delta z := by
    intro z hzl hzh
    have he : z=(z.toNat : ℤ) := by omega
    rw [he]
    change _ ≤ firstDifference P (z.toNat : ℤ)
    rw [firstDifference_nat P z.toNat (by omega)]
    exact residual_central_slopes_even m hm _ (by omega) (by omega)
  have h := antisymmetric_progression_strong delta c k
    ((3 : ℤ)^(2*m)+2*2^(2*m)) q ha hn hs (by omega) (by omega)
  have he : firstDifference (jump m * P) k =
      ∑ j ∈ range q, delta ((k : ℤ)-2*j) := by
    change firstDifference (jump m * residual (2*m)) k = _
    rw [firstDifference, geometric_core_intCoeff, geometric_core_intCoeff,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    dsimp [delta,firstDifference,P]
    rw [show (k : ℤ)-1-2*j=(k : ℤ)-2*j-1 by ring]
  rw [← he, firstDifference_nat _ k (by omega)] at h
  exact h

lemma eight_two_le_three (n : ℕ) (hn : 6 ≤ n) : (8 : ℤ)*2^n ≤ 3^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ,pow_succ]
    have h : 0 ≤ (3 : ℤ)^n := by positivity
    linarith only [ih,h]

/-- The signed correction cannot destroy monotonicity on this central band. -/
theorem geometric_corrected_slope (m k : ℕ) (hm : 49 ≤ m)
    (hklo : center (2*m) ≤ k) (hkhi : k ≤ center (2*m)+jumpLength m-2) :
    (2 : ℤ)*2^(2*m) ≤ (geomResidual m).coeff k-(geomResidual m).coeff (k-1) := by
  have hcore := geometric_core_slope m k hm hklo hkhi
  have hcor := (signedCorrection_difference_bounds m k).1
  have ha := (amplitude_bounds (2*m+2)).2
  rw [pow_add] at ha
  norm_num at ha
  have hp := eight_two_le_three (2*m) (by omega)
  rw [geomResidual, coeff_add, coeff_add]
  linarith only [hcore,hcor,ha,hp]

/-- Unconditional symmetric nonnegative unimodality of the corrected
geometric residual itself, rather than only the full residual. -/
theorem geometric_residual_shape (m : ℕ) (hm : 49 ≤ m) :
    HasShape (geomResidual m) (2*center (2*m+2)-1) := by
  let c := center (2*m+2)
  let c0 := center (2*m)
  let q := jumpLength m
  have hcstep : c+1=c0+q := center_step m
  have hc0 : 2*m+2 < c0 := center_window (2*m) (by omega)
  have hq : 2 ≤ q := jumpLength_two_le m
  have hR := (strong_even (m+1) (by omega)).residualShape
  rw [show 2*(m+1)=2*m+2 by omega] at hR
  have hS := smoothing_shape (m+1) (by omega)
    (numB_shape (2*((m+1)/2)) (by omega))
  rw [show 2*(m+1)=2*m+2 by omega] at hS
  have hsub : geomResidual m = residual (2*m+2)-smoothing (m+1) := by
    rw [geomResidual_split m]
    ring
  have hsup (k : ℕ) (hk : 2*c-1 < k) : (geomResidual m).coeff k = 0 := by
    rw [hsub,coeff_sub,hR.support k hk,hS.support k hk,sub_self]
  have hsym (k : ℕ) (hk : k ≤ 2*c-1) :
      (geomResidual m).coeff k=(geomResidual m).coeff (2*c-1-k) := by
    rw [hsub,coeff_sub,coeff_sub,hR.symm k hk,hS.symm k hk]
  have hmono (k : ℕ) (hk : 2*k < 2*c-1) :
      (geomResidual m).coeff k ≤ (geomResidual m).coeff (k+1) := by
    by_cases he : k+1=c
    · have h := hsym k (by omega)
      rw [show 2*c-1-k=k+1 by omega] at h
      exact h.le
    by_cases hlow : k+1 < c0
    · have ht1 : 1 ≤ m+1 := by omega
      have hcp : 0 < center (2*((m+1)-1)) := by
        have heq : center (2*((m+1)-1)) = c0 := rfl
        rw [heq]
        omega
      have hkk : k < center (2*(m+1)) := by
        change k < c
        omega
      have h := geometric_residual_mono (m+1) ht1 hcp
        (by simpa only [Nat.add_sub_cancel] using (strong_even m (by omega)).residualShape)
        k hkk
      simp only [Nat.add_sub_cancel] at h
      rw [geomResidual,coeff_add,coeff_add,
        signedCorrection_coeff_low m k (by omega),
        signedCorrection_coeff_low m (k+1) (by omega),add_zero,add_zero]
      exact h
    · have h := geometric_corrected_slope m (k+1) hm (by omega) (by omega)
      rw [Nat.add_sub_cancel] at h
      have hp : 0 ≤ (2 : ℤ)*2^(2*m) := by positivity
      linarith only [h,hp]
  have hzero : (geomResidual m).coeff 0 = b (2*m) := by
    rw [geomResidual, coeff_add, signedCorrection_coeff_low m 0 (by omega), add_zero]
    norm_num [coeff_mul, jump_coeff_zero, residual_coeff_zero (2*m) (by omega)]
  have hlo : ∀ k, k < c → 0 ≤ (geomResidual m).coeff k := by
    intro k
    induction k with
    | zero => intro _; rw [hzero]; exact b_nonneg _
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (hmono k (by omega))
  refine ⟨hsup,hsym,?_,hmono⟩
  intro k
  by_cases hk : 2*c-1 < k
  · rw [hsup k hk]
  · by_cases hlow : k < c
    · exact hlo k hlow
    · rw [hsym k (by omega)]
      exact hlo _ (by omega)

lemma geometric_residual_zero (m : ℕ) (hm : 49 ≤ m) :
    (geomResidual m).coeff 0 = b (2*m) := by
  have h := center_window (2*m) (by omega)
  rw [geomResidual, coeff_add, signedCorrection_coeff_low m 0 (by omega), add_zero]
  norm_num [coeff_mul, jump_coeff_zero, residual_coeff_zero (2*m) (by omega)]

theorem geometric_residual_positive (m k : ℕ) (hm : 49 ≤ m)
    (hk : k ≤ 2*center (2*m+2)-1) :
    0 < (geomResidual m).coeff k :=
  shape_coeff_pos _ _ (geometric_residual_shape m hm)
    (by rw [geometric_residual_zero m hm]; exact b_pos _) k hk

lemma geometric_second_decomposition (m : ℕ) (hm : 49 ≤ m) :
    geomResidual m = uniform (2*jumpLength m)*secondResidual (2*m)+signedCorrection m := by
  have hc := center_window (2*m) (by omega)
  have hu : (1+X)*jump m = uniform (2*jumpLength m) := by
    rw [jump_geometric]
    have he : (∑ r ∈ range (jumpLength m), (X : ℤ[X])^(2*r)) =
        (uniform (jumpLength m)).comp (X^2) := by
      simp only [uniform, Polynomial.sum_comp, pow_comp, X_comp, ← pow_mul]
    rw [he,uniform_double]
  rw [geomResidual,← secondResidual_identity (2*m) (by omega),← hu]
  ring

lemma signedCorrection_intCoeff_low (m : ℕ) (z : ℤ)
    (hz : z < center (2*m)) : intCoeff (signedCorrection m) z=0 := by
  by_cases h : 0 ≤ z
  · rw [intCoeff, ite_eq_left h]
    exact signedCorrection_coeff_low m _ (by omega)
  · simp [intCoeff,h]

lemma geomResidual_intCoeff_low (m : ℕ) (hm : 49 ≤ m) (z : ℤ)
    (hz : z < center (2*m)) :
    intCoeff (geomResidual m) z =
      intCoeff (uniform (2*jumpLength m)*secondResidual (2*m)) z := by
  rw [geometric_second_decomposition m hm, intCoeff_add,
    signedCorrection_intCoeff_low m z hz,add_zero]

/-- Below the central correction the remaining geometric PC obligation
reduces to ordinary interval convolution of the second residual. -/
theorem geometric_pc_below_correction (m : ℕ) (hm : 49 ≤ m)
    (hshape : HasShape (secondResidual (2*m)) (2*center (2*m)-2))
    (hpc : PowerConcave (2*(m : ℤ)-1) (secondResidual (2*m)))
    (z : ℤ) (hz : z+1 < center (2*m)) :
    PowerConcaveAt (2*(m : ℤ))
      (intCoeff (geomResidual m) (z-1)) (intCoeff (geomResidual m) z)
      (intCoeff (geomResidual m) (z+1)) := by
  have h := BinaryUniformPower.uniform_preserves_powerConcave
    (secondResidual (2*m)) (2*center (2*m)-2) (2*jumpLength m)
    (2*(m : ℤ)-1) (by omega) (by have := jumpLength_two_le m; omega)
    hshape (by rw [secondResidual_zero _ (by have := center_window (2*m) (by omega); omega)]; exact b_pos _) hpc
  have hp : 2*(m : ℤ)-1+1=2*(m : ℤ) := by omega
  rw [hp,mul_comm (secondResidual (2*m)) (uniform (2*jumpLength m))] at h
  rw [geomResidual_intCoeff_low m hm (z-1) (by omega),
    geomResidual_intCoeff_low m hm z (by omega),
    geomResidual_intCoeff_low m hm (z+1) hz]
  exact h z

lemma correction_intCoeff_bounds (m : ℕ) (z : ℤ) :
    -amplitude (2*m+2) ≤ intCoeff (signedCorrection m) z ∧
      intCoeff (signedCorrection m) z ≤ amplitude (2*m+2) := by
  unfold intCoeff
  split_ifs
  · exact signedCorrection_coeff_bounds m _
  · have h := (amplitude_bounds (2*m+2)).1
    exact ⟨by omega,by omega⟩

lemma correction_curvature (m : ℕ) (z : ℤ) :
    -(4*amplitude (2*m+2)) ≤ curvature (signedCorrection m) z := by
  have hl := correction_intCoeff_bounds m (z-1)
  have h := correction_intCoeff_bounds m z
  have hr := correction_intCoeff_bounds m (z+1)
  unfold curvature
  omega

/-- For an even-degree second residual the reflected slope alone controls
the core curvature on the lower half of the correction band. -/
lemma even_uniform_curvature_lower (P : ℤ[X]) (c q : ℕ) (K : ℤ)
    (hq : 1 ≤ q) (hqc : q ≤ c) (hP : HasShape P (2*c))
    (hs : ∀ j, c-q+1 ≤ j → j ≤ c → K ≤ P.coeff j-P.coeff (j-1))
    (k : ℕ) (hklo : c ≤ k) (hkhi : k ≤ c+q-1) :
    K ≤ curvature (uniform (2*q)*P) k := by
  let a : ℤ := (k : ℤ)-2*q+1
  let b0 : ℕ := 2*c-k
  have hb0 : c-q+1 ≤ b0 := by dsimp [b0]; omega
  have hbc : b0 ≤ c := by dsimp [b0]; omega
  have hstrong := hs b0 hb0 hbc
  rw [← firstDifference_nat P b0 (by omega)] at hstrong
  have hleft := intCoeff_mono P (2*c) hP (a-1) (by dsimp [a]; omega)
  rw [show a-1+1=a by ring] at hleft
  have hnon : 0 ≤ firstDifference P a := by
    unfold firstDifference
    omega
  have hr := firstDifference_reflect P (2*c) hP ((k : ℤ)+1)
  rw [show ((2*c : ℕ) : ℤ)-((k : ℤ)+1)+1=(b0 : ℤ) by dsimp [b0]; omega] at hr
  rw [uniform_curvature]
  change K ≤ firstDifference P a - firstDifference P ((k : ℤ)+1)
  linarith only [hstrong,hnon,hr]

lemma pc_of_concave (p a b c : ℤ) (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hconc : a+c ≤ 2*b) :
    PowerConcaveAt p a b c := by
  have hd : 0 ≤ b^2-a*c := by
    have h := concavity_implies_turan b a c ha hc hconc
    linarith only [h]
  have h1 := mul_nonneg hb (show 0 ≤ 2*b-a-c by omega)
  have h2 := mul_nonneg (show 0 ≤ p-1 by omega) hd
  unfold PowerConcaveAt
  nlinarith only [h1,h2]

/-- A sufficient second-residual invariant for the entire geometric PC
obligation. The new shape, PC, and central slope premises are explicit. -/
theorem geometric_pc_of_secondResidual (m : ℕ) (hm : 49 ≤ m)
    (hshape : HasShape (secondResidual (2*m)) (2*center (2*m)-2))
    (hpc : PowerConcave (2*(m : ℤ)-1) (secondResidual (2*m)))
    (hslope : ∀ j : ℕ, center (2*m)-jumpLength m ≤ j →
      j < center (2*m) →
      4*amplitude (2*m+2) ≤ (secondResidual (2*m)).coeff j -
        (secondResidual (2*m)).coeff (j-1)) :
    PowerConcave (2*(m : ℤ)) (geomResidual m) := by
  let c := center (2*m)
  let q := jumpLength m
  let d := 2*center (2*m+2)-1
  have hcw : 2*m+2 < c := center_window (2*m) (by omega)
  have hq : q ≤ 2*m+2 := jumpLength_le m
  have hq2 : 2 ≤ q := jumpLength_two_le m
  have hstep := center_step m
  have hG : HasShape (geomResidual m) d := geometric_residual_shape m hm
  apply powerConcave_of_lower_half _ _ d hG
  intro k hk
  by_cases hlow : k+1 < c
  · exact geometric_pc_below_correction m hm hshape hpc k (by omega)
  · have hsh : HasShape (secondResidual (2*m)) (2*(c-1)) := by
      simpa only [show 2*(c-1)=2*c-2 by omega] using hshape
    have hcore := even_uniform_curvature_lower (secondResidual (2*m)) (c-1) q
      (4*amplitude (2*m+2)) (by omega) (by omega) hsh
      (fun j hj hjc => hslope j (by omega) (by omega))
      k (by omega) (by dsimp [d,c,q] at *; omega)
    have hcurv : 0 ≤ curvature (geomResidual m) k := by
      rw [geometric_second_decomposition m hm, curvature_add]
      have he := correction_curvature m k
      have hc' : 4*amplitude (2*m+2) ≤
          curvature (uniform (2*jumpLength m)*secondResidual (2*m)) k := hcore
      omega
    apply pc_of_concave _ _ _ _ (by omega)
      (intCoeff_nonneg _ hG.nonneg _) (intCoeff_nonneg _ hG.nonneg _)
      (intCoeff_nonneg _ hG.nonneg _)
    unfold curvature at hcurv
    omega

lemma pc_plateau (p a b : ℤ) (hp : 0 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) :
    PowerConcaveAt p a b b := by
  have h := mul_nonneg hp (mul_nonneg (ha.trans hab) (sub_nonneg.mpr hab))
  unfold PowerConcaveAt
  nlinarith only [h]

/-- The two middle coefficients of the corrected geometric residual satisfy
quantitative concavity without the second-residual PC hypothesis. -/
theorem geometric_pc_middle (m : ℕ) (hm : 49 ≤ m) :
    let c := center (2*m+2)
    PowerConcaveAt (2*(m : ℤ)) ((geomResidual m).coeff (c-2))
      ((geomResidual m).coeff (c-1)) ((geomResidual m).coeff c) ∧
    PowerConcaveAt (2*(m : ℤ)) ((geomResidual m).coeff (c-1))
      ((geomResidual m).coeff c) ((geomResidual m).coeff (c+1)) := by
  let c := center (2*m+2)
  have hc : 2 ≤ c := by
    have h := center_window (2*m+2) (by omega)
    omega
  have hG := geometric_residual_shape m hm
  have hmid := hG.symm c (by omega)
  rw [show 2*c-1-c=c-1 by omega] at hmid
  have hs := hG.symm (c+1) (by omega)
  rw [show 2*c-1-(c+1)=c-2 by omega] at hs
  have hinc := hG.mono (c-2) (by omega)
  rw [show c-2+1=c-1 by omega] at hinc
  have h := pc_plateau (2*(m : ℤ)) _ _ (by omega) (hG.nonneg _) hinc
  change PowerConcaveAt _ _ _ _ ∧ PowerConcaveAt _ _ _ _
  rw [hmid,hs]
  exact ⟨h,(powerConcaveAt_reverse _ _ _ _).mp h⟩

/-- A symmetric positive sequence that is log-concave cannot decrease on
its lower half: one strict decrease would propagate to its reflected index. -/
theorem shape_of_symmetric_positive_lc (P : ℤ[X]) (d : ℕ)
    (hsupport : ∀ k, d < k → P.coeff k=0)
    (hsymm : ∀ k, k ≤ d → P.coeff k=P.coeff (d-k))
    (hpos : ∀ k, k ≤ d → 0 < P.coeff k)
    (hlc : CoeffLogConcave P) : HasShape P d := by
  have hnn (k : ℕ) : 0 ≤ P.coeff k := by
    by_cases hk : k ≤ d
    · exact (hpos k hk).le
    · rw [hsupport k (by omega)]
  refine ⟨hsupport,hsymm,hnn,?_⟩
  intro k hk
  by_contra! hbad
  have hdec : ∀ j : ℕ, k ≤ j → j < d → P.coeff (j+1) < P.coeff j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact hbad
    | succ j hj ih =>
      intro hjd
      have hprev := ih (by omega)
      by_contra! hnew
      have hmid := hpos (j+1) (by omega)
      have h1 := mul_pos (sub_pos.mpr hprev) hmid
      have h2 := mul_nonneg (hnn j) (sub_nonneg.mpr hnew)
      have h := hlc (j+1) (by omega)
      rw [Nat.add_sub_cancel] at h
      nlinarith only [h1,h2,h]
  have hlt : ∀ j : ℕ, k < j → j ≤ d → P.coeff j < P.coeff k := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hkj hjd
      have he := hdec (j-1) (by omega) (by omega)
      rw [show j-1+1=j by omega] at he
      by_cases hb : j-1=k
      · simpa only [hb] using he
      · exact he.trans (ih (j-1) (by omega) (by omega) (by omega))
  have hh := hlt (d-k) (by omega) (by omega)
  rw [← hsymm k (by omega)] at hh
  exact (lt_irrefl _ hh)

/-- No separate adjacent-unimodality hypothesis is needed for the second
residual once its PC inequality is established. -/
theorem secondResidual_shape_of_PC (m : ℕ) (hm : 5 ≤ m) (p : ℤ) (hp : 1 ≤ p)
    (hpc : PowerConcave p (secondResidual (2*m))) :
    HasShape (secondResidual (2*m)) (2*center (2*m)-2) := by
  have hc : 0 < center (2*m) := by rw [center_double]; omega
  apply shape_of_symmetric_positive_lc _ _
    (secondResidual_support (2*m)) (fun k hk => secondResidual_symmetry _ k hc hk)
    (fun k hk => secondResidual_positive m k hm hk)
  intro k hk
  by_cases hout : 2*center (2*m)-2 < k
  · rw [secondResidual_support _ (k+1) (by omega),mul_zero]
    positivity
  · have h := hpc (k : ℤ)
    rw [show (k : ℤ)-1=((k-1 : ℕ) : ℤ) by omega,
      show (k : ℤ)+1=((k+1 : ℕ) : ℤ) by omega,
      intCoeff_nat,intCoeff_nat,intCoeff_nat] at h
    exact powerConcaveAt_logconcave p _ _ _ hp
      (secondResidual_nonneg m _ hm) (secondResidual_positive m k hm (by omega))
      (secondResidual_nonneg m _ hm) h

end Swarm.BBFM7.GeometricSecond
