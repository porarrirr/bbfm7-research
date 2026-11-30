import BBFM.Binary.GeometricBoundary
import BBFM.Binary.UniformProducts
import BBFM.Binary.LogConcavity.PowerConcavityReflection

open Polynomial Finset BinaryShape BinaryResearch BinaryUniformPower
namespace Swarm.BBFM7.SecondResidualGeometry

set_option maxHeartbeats 0

/-- An odd reflected polynomial vanishes at minus one. -/
lemma odd_reflect_root (P : ℤ[X]) (c : ℕ) (hc : 0 < c)
    (hd : P.natDegree ≤ 2*c-1) (hr : P.reflect (2*c-1) = P) :
    P.eval (-1) = 0 := by
  let : Invertible (-1 : ℤ) := ⟨-1, by norm_num, by norm_num⟩
  have hi : ⅟(-1 : ℤ) = -1 := rfl
  have h := eval₂_reflect_mul_pow (RingHom.id ℤ) (-1 : ℤ) (2*c-1) P hd
  rw [hi, hr] at h
  change P.eval (-1) * (-1 : ℤ)^(2*c-1) = P.eval (-1) at h
  have he : (-1 : ℤ)^(2*c-1) = -1 := by
    rw [show 2*c-1=2*(c-1)+1 by omega, pow_add, pow_mul]
    norm_num
  rw [he] at h
  omega

noncomputable def secondResidual (n : ℕ) : ℤ[X] :=
  residual n /ₘ (X - C (-1))

theorem secondResidual_identity (n : ℕ) (hc : 0 < center n) :
    (1+X) * secondResidual n = residual n := by
  have he : (1+X : ℤ[X]) = X - C (-1) := by simp; ring
  rw [he, secondResidual]
  apply mul_divByMonic_eq_iff_isRoot.mpr
  exact odd_reflect_root _ _ hc (residual_degree_le n) (residual_reflect n hc)

lemma secondResidual_degree (n : ℕ) :
    (secondResidual n).natDegree ≤ 2*center n-2 := by
  unfold secondResidual
  rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
  have h := residual_degree_le n
  omega

lemma secondResidual_reflect (n : ℕ) (hc : 0 < center n) :
    (secondResidual n).reflect (2*center n-2) = secondResidual n := by
  have hd : (1 + (X : ℤ[X])).natDegree ≤ 1 := by
    rw [add_comm, ← C_1, natDegree_X_add_C]
  have hm := reflect_mul (1 + (X : ℤ[X])) (secondResidual n) hd (secondResidual_degree n)
  rw [show 1+(2*center n-2)=2*center n-1 by omega] at hm
  have hf : (1 + (X : ℤ[X])).reflect 1 = 1 + X := by
    rw [reflect_add, reflect_one, reflect_one_X]
    simp [add_comm]
  rw [hf] at hm
  apply mul_left_cancel₀ one_add_X_ne_zero
  calc
    _ = ((1+X)*secondResidual n).reflect (2*center n-1) := hm.symm
    _ = _ := by rw [secondResidual_identity n hc, residual_reflect n hc]

lemma secondResidual_zero (n : ℕ) (hc : 0 < center n) :
    (secondResidual n).coeff 0 = b n := by
  have h := congrArg (fun P : ℤ[X] => P.coeff 0) (secondResidual_identity n hc)
  simpa [mul_coeff_zero, residual_coeff_zero n hc] using h

lemma jump_uniform (m : ℕ) :
    (1+X : ℤ[X])*jump m = uniform (2*jumpLength m) := by
  rw [jump_geometric]
  have hgeom : (∑ r ∈ range (jumpLength m), (X : ℤ[X]) ^ (2*r)) =
      (uniform (jumpLength m)).comp (X^2) := by
    simp only [uniform, Polynomial.sum_comp, pow_comp, X_comp, ← pow_mul]
  rw [hgeom, uniform_double]

noncomputable def geom (m : ℕ) : ℤ[X] :=
  jump m * residual (2*m) + signedCorrection m

noncomputable def core (m : ℕ) : ℤ[X] :=
  uniform (2*jumpLength m) * secondResidual (2*m)

theorem geom_split (m : ℕ) (hc : 0 < center (2*m)) :
    geom m = core m + signedCorrection m := by
  unfold geom core
  rw [← secondResidual_identity (2*m) hc, ← jump_uniform]
  ring

lemma correction_int_below (m : ℕ) (z : ℤ) (hz : z < (center (2*m) : ℤ)) :
    intCoeff (signedCorrection m) z = 0 := by
  unfold intCoeff
  split_ifs with h
  · exact signedCorrection_coeff_low m _ (by omega)
  · rfl

lemma correction_int_bounds (m : ℕ) (z : ℤ) :
    -amplitude (2*m+2) ≤ intCoeff (signedCorrection m) z ∧
      intCoeff (signedCorrection m) z ≤ amplitude (2*m+2) := by
  unfold intCoeff
  split_ifs
  · exact signedCorrection_coeff_bounds m _
  · have h := (amplitude_bounds (2*m+2)).1
    omega

lemma correction_curvature (m : ℕ) (z : ℤ) :
    -(4*amplitude (2*m+2)) ≤ curvature (signedCorrection m) z := by
  have h1 := correction_int_bounds m (z-1)
  have h2 := correction_int_bounds m z
  have h3 := correction_int_bounds m (z+1)
  unfold curvature
  omega

lemma correction_at_center_odd (m : ℕ) (hm : Odd m) :
    intCoeff (signedCorrection m) (center (2*m)) ≤ 0 := by
  rw [intCoeff_nat, signedCorrection, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_left (le_refl _), Nat.sub_self, correction_coeff_zero, mul_one,
    center_sign_even_index, hm.neg_one_pow]
  have h := (amplitude_bounds (2*m)).1
  omega

lemma pc_slope_growth (p a b c : ℤ) (hp : 1 ≤ p) (ha : 0 ≤ a)
    (hb : 0 < b) (hbc : b ≤ c) (hpc : PowerConcaveAt p a b c) :
    c-b ≤ p*(b-a) := by
  have h0 := mul_nonneg (mul_nonneg (show 0 ≤ p-1 by omega) ha) (sub_nonneg.mpr hbc)
  unfold PowerConcaveAt at hpc
  have hh : b*(c-b) ≤ b*(p*(b-a)) := by nlinarith only [h0,hpc]
  by_contra! hn
  have hx := mul_pos hb (sub_pos.mpr hn)
  nlinarith only [hh,hx]

lemma pc_lower_right (p a b c C : ℤ) (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ C)
    (hpc : PowerConcaveAt p a b C) : PowerConcaveAt p a b c := by
  have h := mul_nonneg (sub_nonneg.mpr hc)
    (add_nonneg hb (mul_nonneg (show 0 ≤ p-1 by omega) ha))
  unfold PowerConcaveAt at *
  nlinarith only [h,hpc]

lemma pc_concave_int (p a b c : ℤ) (hp : 1 ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+c ≤ 2*b) :
    PowerConcaveAt p a b c := by
  apply BinaryRealification.real_pc_to_integer
  exact BinaryUniformPower.pc_of_nonnegative_concave _ _ _ _
    (by exact_mod_cast hp) (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast h)

lemma diff_bridge (n : ℕ) (hc : 0 < center n) (z : ℤ) :
    firstDifference (residual n) (z+1) =
      firstDifference (secondResidual n) z + firstDifference (secondResidual n) (z+1) := by
  rw [← secondResidual_identity n hc]
  simp only [firstDifference, intCoeff_one_add_X_mul]
  rw [show z+1-1=z by ring]
  ring

lemma exponential_margin (n : ℕ) (hn : 16 ≤ n) :
    (16 : ℤ)*(n : ℤ)*2^n ≤ 3^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ, pow_succ]
    push_cast
    have h := mul_nonneg (show 0 ≤ (n : ℤ)-2 by omega) (show 0 ≤ (2 : ℤ)^n by positivity)
    nlinarith only [ih,h]

lemma correction_budget (m : ℕ) (hm : 49 ≤ m) :
    (2*(m : ℤ))*(4*amplitude (2*m+2)) ≤
      (3 : ℤ)^(2*m)+2*2^(2*m) := by
  have ha := (amplitude_bounds (2*m+2)).2
  rw [pow_add] at ha
  norm_num at ha
  have h := mul_le_mul_of_nonneg_left ha (show 0 ≤ 8*(m : ℤ) by positivity)
  have he := exponential_margin (2*m) (by omega)
  push_cast at he
  have hp : 0 ≤ (2 : ℤ)^(2*m) := by positivity
  nlinarith only [h,he,hp]

/-- One strong residual slope is the sum of two second-residual slopes.
The PC inequality bounds growth of the second slope by the first. -/
theorem secondResidual_slope (m : ℕ) (hm : 49 ≤ m)
    (hs : HasShape (secondResidual (2*m)) (2*center (2*m)-2))
    (hpc : PowerConcave (2*(m : ℤ)-1) (secondResidual (2*m)))
    (z : ℤ) (hzlo : (center (2*m) : ℤ)-(2*(m : ℤ)+2) ≤ z)
    (hzhi : z ≤ (center (2*m) : ℤ)-2) :
    4*amplitude (2*m+2) ≤ firstDifference (secondResidual (2*m)) z := by
  have hc := center_window (2*m) (by omega)
  have hz0 : 0 ≤ z := by omega
  have hz1 : 1 ≤ z+1 := by omega
  let S := secondResidual (2*m)
  have hzero : 0 < S.coeff 0 := by
    dsimp [S]
    rw [secondResidual_zero _ (by omega)]
    exact b_pos _
  have hb : 0 < intCoeff S z := by
    rw [intCoeff, ite_eq_left hz0]
    exact shape_coeff_pos S _ hs hzero _ (by omega)
  have hn := intCoeff_nonneg S hs.nonneg (z-1)
  have hmono := intCoeff_mono S _ hs z (by omega)
  have hg := pc_slope_growth (2*(m : ℤ)-1) _ _ _ (by omega) hn hb hmono (hpc z)
  have hR := residual_central_slopes_even m hm (z+1).toNat (by omega) (by omega)
  rw [← firstDifference_nat _ _ (by omega)] at hR
  have hcast : (((z+1).toNat : ℕ) : ℤ) = z+1 := by omega
  rw [hcast, diff_bridge _ (by omega)] at hR
  have hB := correction_budget m hm
  have hd : firstDifference S (z+1) ≤ (2*(m : ℤ)-1)*firstDifference S z := by
    simpa only [firstDifference, show z+1-1=z by ring] using hg
  change _ ≤ firstDifference S z
  have hp : 0 < 2*(m : ℤ) := by omega
  by_contra! hbad
  have hx := mul_pos hp (sub_pos.mpr hbad)
  change _ ≤ firstDifference S z + firstDifference S (z+1) at hR
  nlinarith only [hR,hB,hd,hx]

lemma core_pc (m : ℕ) (hm : 49 ≤ m)
    (hs : HasShape (secondResidual (2*m)) (2*center (2*m)-2))
    (hp : PowerConcave (2*(m : ℤ)-1) (secondResidual (2*m))) :
    PowerConcave (2*(m : ℤ)) (core m) := by
  have hc := center_window (2*m) (by omega)
  have hz : 0 < (secondResidual (2*m)).coeff 0 := by
    rw [secondResidual_zero _ (by omega)]
    exact b_pos _
  have hq := jumpLength_pos m
  have h := uniform_preserves_powerConcave (secondResidual (2*m)) _
    (2*jumpLength m) (2*(m : ℤ)-1) (by omega) (by omega) hs hz hp
  rw [show 2*(m : ℤ)-1+1=2*(m : ℤ) by ring] at h
  change PowerConcave (2*(m : ℤ)) (uniform (2*jumpLength m) * secondResidual (2*m))
  rw [mul_comm (uniform (2*jumpLength m)) (secondResidual (2*m))]
  exact h

lemma strong_core_value (m : ℕ) (hm : 49 ≤ m)
    (hs : HasShape (secondResidual (2*m)) (2*center (2*m)-2))
    (hp : PowerConcave (2*(m : ℤ)-1) (secondResidual (2*m)))
    (z : ℤ) (hlo : (center (2*m) : ℤ)-2 ≤ z)
    (hhi : z ≤ (center (2*m) : ℤ)+jumpLength m-1) :
    4*amplitude (2*m+2) ≤ intCoeff (core m) z := by
  let c : ℤ := center (2*m)
  let S := secondResidual (2*m)
  let i := (z-(c-2)).toNat
  have hq := jumpLength_two_le m
  have hi : i ∈ range (2*jumpLength m) := by
    apply mem_range.mpr
    dsimp [i,c]
    omega
  have he : z-(i : ℤ)=c-2 := by dsimp [i,c]; omega
  have h1 := secondResidual_slope m hm hs hp (c-2) (by dsimp [c]; omega) (by rfl)
  have hn := intCoeff_nonneg S hs.nonneg (c-2-1)
  have h2 : 4*amplitude (2*m+2) ≤ intCoeff S (c-2) := by
    change _ ≤ intCoeff S (c-2)-intCoeff S (c-2-1) at h1
    omega
  have h3 : intCoeff S (z-i) ≤ ∑ j ∈ range (2*jumpLength m), intCoeff S (z-j) :=
    Finset.single_le_sum (f := fun j : ℕ => intCoeff S (z-(j : ℤ)))
      (fun j _ => intCoeff_nonneg S hs.nonneg (z-(j : ℤ))) hi
  rw [he] at h3
  unfold core
  rw [mul_comm (uniform (2*jumpLength m)) (secondResidual (2*m)), intCoeff_mul_uniform]
  exact h2.trans h3

lemma lower_core_diff (m : ℕ)
    (hs : HasShape (secondResidual (2*m)) (2*center (2*m)-2))
    (z : ℤ) (hz : z ≤ (center (2*m) : ℤ)-1) :
    0 ≤ firstDifference (secondResidual (2*m)) z := by
  have h := intCoeff_mono (secondResidual (2*m)) _ hs (z-1) (by omega)
  rw [show z-1+1=z by ring] at h
  exact sub_nonneg.mpr h

lemma core_curvature_large (m : ℕ) (hm : 49 ≤ m)
    (hs : HasShape (secondResidual (2*m)) (2*center (2*m)-2))
    (hp : PowerConcave (2*(m : ℤ)-1) (secondResidual (2*m)))
    (z : ℤ) (hlo : (center (2*m) : ℤ) ≤ z)
    (hhi : z ≤ (center (2*m) : ℤ)+jumpLength m-2) :
    4*amplitude (2*m+2) ≤ curvature (core m) z := by
  have hc := center_window (2*m) (by omega)
  have hq := jumpLength_le m
  have hq2 := jumpLength_two_le m
  let a : ℤ := z-2*(jumpLength m : ℤ)+1
  let b' : ℤ := 2*(center (2*m) : ℤ)-2-z
  have ha := lower_core_diff m hs a (by dsimp [a]; omega)
  have hb := secondResidual_slope m hm hs hp b' (by dsimp [b']; omega) (by dsimp [b']; omega)
  have hr := firstDifference_reflect (secondResidual (2*m)) (2*center (2*m)-2) hs (z+1)
  rw [show ((2*center (2*m)-2 : ℕ) : ℤ)-(z+1)+1=b' by dsimp [b']; omega] at hr
  unfold core
  rw [uniform_curvature, show z-(2*jumpLength m : ℕ)+1=a by dsimp [a]]
  omega

lemma core_curvature_boundary (m : ℕ) (hm : 49 ≤ m) (hq : jumpLength m = 2)
    (hs : HasShape (secondResidual (2*m)) (2*center (2*m)-2))
    (hp : PowerConcave (2*(m : ℤ)-1) (secondResidual (2*m))) :
    4*amplitude (2*m+2) ≤ curvature (core m) ((center (2*m) : ℤ)-1) := by
  have hc := center_window (2*m) (by omega)
  let c : ℤ := center (2*m)
  have ha := secondResidual_slope m hm hs hp (c-4) (by dsimp [c]; omega) (by dsimp [c]; omega)
  have hb := lower_core_diff m hs (c-1) (by rfl)
  have hr := firstDifference_reflect (secondResidual (2*m)) (2*center (2*m)-2) hs c
  rw [show ((2*center (2*m)-2 : ℕ) : ℤ)-c+1=c-1 by dsimp [c]; omega] at hr
  unfold core
  rw [uniform_curvature, hq]
  change _ ≤ firstDifference (secondResidual (2*m)) (c-1-(2*2 : ℕ)+1) -
    firstDifference (secondResidual (2*m)) (c-1+1)
  rw [show c-1-(2*2 : ℕ)+1=c-4 by omega, show c-1+1=c by ring]
  omega

lemma geom_pc_lower (m : ℕ) (hm : 49 ≤ m)
    (hs : HasShape (secondResidual (2*m)) (2*center (2*m)-2))
    (hp : PowerConcave (2*(m : ℤ)-1) (secondResidual (2*m)))
    (z : ℤ) (hz : z ≤ (center (2*m+2) : ℤ)-1) :
    PowerConcaveAt (2*(m : ℤ)) (intCoeff (geom m) (z-1))
      (intCoeff (geom m) z) (intCoeff (geom m) (z+1)) := by
  have hc := center_window (2*m) (by omega)
  have hq := jumpLength_two_le m
  have halign := center_step m
  let c : ℤ := center (2*m)
  have hupper : z ≤ c+jumpLength m-2 := by dsimp [c]; omega
  have he := geom_split m (by omega)
  have hcore := core_pc m hm hs hp z
  have hbelow (w : ℤ) (hw : w<c) : intCoeff (geom m) w = intCoeff (core m) w := by
    rw [he,intCoeff_add,correction_int_below m w (by dsimp [c] at hw; exact hw),add_zero]
  by_cases hlo : z+1<c
  · rw [hbelow (z-1) (by omega),hbelow z (by omega),hbelow (z+1) hlo]
    exact hcore
  have hnn (w : ℤ) (hwlo : c-2 ≤ w) (hwhi : w ≤ c+jumpLength m-1) :
      0 ≤ intCoeff (geom m) w := by
    have h1 := strong_core_value m hm hs hp w hwlo hwhi
    have h2 := (correction_int_bounds m w).1
    have hA := (amplitude_bounds (2*m+2)).1
    rw [he,intCoeff_add]
    omega
  have hcurv (h : 4*amplitude (2*m+2) ≤ curvature (core m) z) :
      PowerConcaveAt (2*(m : ℤ)) (intCoeff (geom m) (z-1))
        (intCoeff (geom m) z) (intCoeff (geom m) (z+1)) := by
    have hC := correction_curvature m z
    have hG : 0 ≤ curvature (geom m) z := by
      rw [he,curvature_add]
      omega
    apply pc_concave_int _ _ _ _ (by omega) (hnn _ (by omega) (by omega))
      (hnn _ (by omega) (by omega)) (hnn _ (by omega) (by omega))
    unfold curvature at hG
    omega
  by_cases hz' : c ≤ z
  · exact hcurv (core_curvature_large m hm hs hp z hz' hupper)
  have hzEq : z=c-1 := by omega
  rcases Nat.even_or_odd m with hEven | hOdd
  · apply hcurv
    rw [hzEq]
    exact core_curvature_boundary m hm (jumpLength_of_even m hEven) hs hp
  · rw [hbelow (z-1) (by omega),hbelow z (by omega)]
    refine pc_lower_right (2*(m : ℤ)) _ _ (intCoeff (geom m) (z+1))
      (intCoeff (core m) (z+1)) (by omega) ?_ ?_ ?_ hcore
    · unfold core
      rw [mul_comm (uniform (2*jumpLength m)) (secondResidual (2*m)), intCoeff_mul_uniform]
      exact sum_nonneg fun j _ => intCoeff_nonneg _ hs.nonneg _
    · unfold core
      rw [mul_comm (uniform (2*jumpLength m)) (secondResidual (2*m)), intCoeff_mul_uniform]
      exact sum_nonneg fun j _ => intCoeff_nonneg _ hs.nonneg _
    · have h : intCoeff (signedCorrection m) c ≤ 0 := by
        dsimp [c]
        exact correction_at_center_odd m hOdd
      rw [he,intCoeff_add,show z+1=c by omega]
      omega

lemma geom_sub_smoothing (m : ℕ) :
    geom m = residual (2*m+2) - ((1+X)^(2*m+1)*(numB (m+1)).comp (X^2)) := by
  unfold geom signedCorrection
  rw [residual_recurrence]
  ring

lemma geom_reflection (m : ℕ) (hm : 49 ≤ m) (z : ℤ) :
    intCoeff (geom m) (((2*center (2*m+2)-1 : ℕ) : ℤ)-z) =
      intCoeff (geom m) z := by
  have hc := center_window (2*m+2) (by omega)
  have hR := intCoeff_reflection (residual (2*m+2)) (2*center (2*m+2)-1)
    (residual_support _) (fun k hk => residual_symmetry _ k (by omega) hk) z
  have hshape := binomial_comp_square_shape (numB (m+1)) (2*center (m+1))
    (2*m+1) (by omega) (numB_shape (m+1) (by omega))
  have hh := center_double (m+1)
  rw [show 2*(m+1)=2*m+2 by omega] at hh
  have hD : 2*(2*center (m+1))+(2*m+1)=2*center (2*m+2)-1 := by omega
  rw [hD] at hshape
  have hS := intCoeff_reflection _ _ hshape.support hshape.symm z
  rw [geom_sub_smoothing,intCoeff_sub,intCoeff_sub,hR,hS]

/-- This discharges the geometric residual step from the second-residual
shape and PC invariant alone; the mixed residual term remains separate. -/
theorem geometric_pc_of_secondResidual (m : ℕ) (hm : 49 ≤ m)
    (hs : HasShape (secondResidual (2*m)) (2*center (2*m)-2))
    (hp : PowerConcave (2*(m : ℤ)-1) (secondResidual (2*m))) :
    PowerConcave (2*(m : ℤ)) (geom m) := by
  intro z
  have hc := center_window (2*m+2) (by omega)
  let D : ℤ := (2*center (2*m+2)-1 : ℕ)
  by_cases hlow : z ≤ (center (2*m+2) : ℤ)-1
  · exact geom_pc_lower m hm hs hp z hlow
  · have h := geom_pc_lower m hm hs hp (D-z) (by dsimp [D]; omega)
    have hr (w : ℤ) : intCoeff (geom m) (D-w) = intCoeff (geom m) w :=
      geom_reflection m hm w
    rw [show D-z-1=D-(z+1) by ring,show D-z+1=D-(z-1) by ring,hr,hr,hr] at h
    exact (powerConcaveAt_reverse _ _ _ _).mp h

end Swarm.BBFM7.SecondResidualGeometry
