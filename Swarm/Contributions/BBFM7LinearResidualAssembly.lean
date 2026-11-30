import Swarm.Contributions.BBFM7LinearResidualChord

open Polynomial Finset BinaryShape BinaryResearch
open Swarm.BBFM7.CentralChord

namespace Swarm.BBFM7.LinearResidualChord

set_option linter.deprecated false

lemma dyadic_range (n : ℕ) (hn : 16≤ n) :
    ∃ r : ℕ, 4≤r ∧ 2^r ≤ n ∧ n<2^(r+1) := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨4,by decide,by decide,by decide⟩
  | succ n hn ih =>
    obtain ⟨r,hr,hl,hu⟩ := ih
    by_cases h : n+1<2^(r+1)
    · exact ⟨r,hr,by omega,h⟩
    · have he : n+1=2^(r+1) := by omega
      have hp : 0<(2:ℕ)^(r+1) := by positivity
      refine ⟨r+1,by omega,by omega,?_⟩
      rw [he,pow_succ]
      omega

lemma strict_restrict (i r : ℕ) (hr : 5≤r) (hi : 2^r ≤ i) :
    StrictCentral (numB i) (center i) (2^r) ((2:ℤ)^(2*(i/2))) := by
  have h32 : (32:ℕ)≤2^r := by
    have h := pow_le_pow_right₀ (by decide : 1≤ (2:ℕ)) hr
    norm_num at h
    exact h
  obtain ⟨p,hp,hl,hu⟩ := dyadic_range (i/2) (by omega)
  have hW : 2^r ≤ (2:ℕ)^(p+1) := by
    by_contra! h
    have hlt : p+1<r := by
      by_contra! hle
      exact (not_lt_of_ge (pow_le_pow_right₀ (by decide : 1≤ (2:ℕ)) hle)) h
    have hb := pow_le_pow_right₀ (by decide : 1≤ (2:ℕ)) (show p+2≤r by omega)
    rw [show p+2=p+1+1 by omega,pow_succ] at hb
    omega
  have hs := source_strict_dyadic (i/2) p hp hl hu
  rw [← numB_even_part i,← center_even_part i] at hs
  intro a b hab hb habsum
  exact hs a b hab hb (by omega)

lemma scalar_q (q : ℕ) (hq : 32≤q) :
    320*(3*(q:ℤ)+2)^2*5^q≤(8:ℤ)^q := by
  induction q,hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have hqz : (32:ℤ)≤q := by exact_mod_cast hq
    have hh := mul_nonneg (show 0≤(q:ℤ)-32 by omega) (show 0≤(q:ℤ) by positivity)
    have hquad : 5*(3*(q:ℤ)+5)^2≤8*(3*(q:ℤ)+2)^2 := by
      nlinarith only [hh,hqz]
    rw [pow_succ (5:ℤ) q,pow_succ (8:ℤ) q]
    push_cast
    have h1 := mul_le_mul_of_nonneg_right hquad
      (show 0≤(320:ℤ)*5^q by positivity)
    have h2 := mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℤ)≤8)
    nlinarith only [h1,h2]

lemma scalar_m (m : ℕ) (hm : 96≤m) :
    320*(m:ℤ)^2*5^(m/3)≤(2:ℤ)^m := by
  let q:=m/3
  have hq : 32≤q := by dsimp [q]; omega
  have hmq : (m:ℤ)≤3*(q:ℤ)+2 := by dsimp [q]; omega
  have hs := mul_nonneg (sub_nonneg.mpr hmq)
    (show 0≤3*(q:ℤ)+2+(m:ℤ) by positivity)
  have hsq : (m:ℤ)^2≤(3*(q:ℤ)+2)^2 := by nlinarith only [hs]
  have hl := mul_le_mul_of_nonneg_right hsq (show 0≤(320:ℤ)*5^q by positivity)
  have hp : (2:ℤ)^(3*q)≤2^m :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [q]; omega)
  rw [pow_mul] at hp
  norm_num at hp
  have hbound := scalar_q q hq
  change 320*(m:ℤ)^2*5^q≤(2:ℤ)^m
  nlinarith only [hl,hbound,hp]

theorem weight_pays_prefix (m : ℕ) (hm : 96≤m) :
    4*(2:ℤ)^(2*m)*5^(m/3+1)≤topWeight m*(2:ℤ)^(2*(m/2)) := by
  have hW := topWeight_large m (by omega)
  have hw : 0≤topWeight m := by
    have hp : 0<(2:ℤ)^(2*m) := by positivity
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (show 0≤8*(m:ℤ)^2 by positivity) h.le
    omega
  have hm' := scalar_m m hm
  have hpow : (2:ℤ)^m≤2*2^(2*(m/2)) := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2)
      (show m≤2*(m/2)+1 by omega)
    rw [pow_succ] at h
    simpa only [mul_comm] using h
  have hK : 160*(m:ℤ)^2*5^(m/3)≤(2:ℤ)^(2*(m/2)) := by
    linarith only [hm',hpow]
  have h1 := mul_le_mul_of_nonneg_right hW
    (show 0≤(20:ℤ)*5^(m/3) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hK hw
  rw [pow_succ (5:ℤ)]
  nlinarith only [h1,h2]

/-- The exact source proof uses a known normalized mass estimate. This
parameter is discharged by MassNormalization.prefix_mass_le (PR #90);
it is not a new curvature or variation hypothesis. The two verified
dependency stacks are intentionally not merged in this research branch. -/
theorem residual_linear_of_prefix_bound (m r u : ℕ) (hm : 96≤m)
    (hr : 5≤r) (hW : 2^r ≤ m/3) (hu : 1≤u) (huW : u<2^r)
    (hmass : (prefixNumerator m (m/3+1)).eval 1≤
      (2:ℤ)^(2*m)*5^(m/3+1)) :
    0≤curvature (residual (2*m)) ((center (2*m):ℤ)-1-u) := by
  let j:=m/3+1
  let I:=Ico (j+1) (m+1)
  let U : ℤ[X]:=∑ i ∈ I,residualBlock m i
  let E:=residual (2*m)-U
  let z : ℤ:=(center (2*m):ℤ)-1-u
  let M : ℤ:=(2:ℤ)^(2*m)*5^(m/3+1)
  have hj : j≤m := by dsimp [j]; omega
  have hsplit : (1+X)*E=prefixNumerator m j-
      C ((-1:ℤ)^center (2*m)*amplitude (2*m))*X^center (2*m) := by
    dsimp [E,U,I]
    rw [mul_sub,residual_identity,mul_sum]
    have he : (∑ i ∈ Ico (j+1) (m+1),(1+X)*residualBlock m i)=
        ∑ i ∈ Ico (j+1) (m+1),sourceBlock m i := by
      apply sum_congr rfl
      intro i hi
      exact residualBlock_mul m i (by have := mem_Ico.mp hi; omega)
    rw [he,numB_unrolled,← sum_range_add_sum_Ico (sourceBlock m)
      (show j+1≤m+1 by omega),← prefixNumerator_eq_blocks m j hj]
    ring
  have hn (k : ℕ) : 0≤(prefixNumerator m j).coeff k :=
    coeff_mul_nonneg _ _ (tailFactor_nonneg m j) (numB_nonneg (2*j)) k
  have hstep (k : ℕ) (hk : k<center (2*m)) :
      E.coeff k+intCoeff E ((k:ℤ)-1)=(prefixNumerator m j).coeff k := by
    have h := congrArg (fun P : ℤ[X] => intCoeff P (k:ℤ)) hsplit
    have hmono : intCoeff (C ((-1:ℤ)^center (2*m)*amplitude (2*m))*X^center (2*m)) (k:ℤ) = 0 := by
      rw [intCoeff_nat,coeff_C_mul,coeff_X_pow,if_neg (by omega : k≠center (2*m)),mul_zero]
    rw [intCoeff_one_add_X_mul,intCoeff_sub (prefixNumerator m j) (C ((-1:ℤ)^center (2*m)*amplitude (2*m))*X^center (2*m)) (k:ℤ),intCoeff_nat,intCoeff_nat,hmono] at h
    simpa using h
  have hpart (k : ℕ) (hk : k<center (2*m)) :
      -(∑ i ∈ range (k+1),(prefixNumerator m j).coeff i)≤E.coeff k ∧
      E.coeff k≤∑ i ∈ range (k+1),(prefixNumerator m j).coeff i := by
    induction k with
    | zero =>
      have h := hstep 0 hk
      norm_num [intCoeff] at h ⊢
      have h0 := hn 0
      omega
    | succ k ih =>
      obtain ⟨hl,hh⟩:=ih (by omega)
      have h := hstep (k+1) hk
      rw [show ((k+1:ℕ):ℤ)-1=(k:ℤ) by omega,intCoeff_nat] at h
      rw [sum_range_succ]
      have h0:=hn (k+1)
      omega
  have hmassPart (k : ℕ) :
      (∑ i ∈ range (k+1),(prefixNumerator m j).coeff i)≤
        (prefixNumerator m j).eval 1 := by
    let P:=prefixNumerator m j
    have he : P.eval 1=∑ i ∈ range (P.natDegree+1),P.coeff i := by
      rw [Polynomial.eval_eq_sum_range]
      simp
    change (∑ i ∈ range (k+1),P.coeff i)≤P.eval 1
    rw [he]
    by_cases h : k≤P.natDegree
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => hn i)
    · have heq : (∑ i ∈ range (P.natDegree+1),P.coeff i)=
          ∑ i ∈ range (k+1),P.coeff i := by
        apply sum_subset (range_mono (by omega))
        intro i hi hnmem
        apply coeff_eq_zero_of_natDegree_lt
        simp only [mem_range] at hnmem
        omega
      rw [heq]
  have hE (k : ℕ) (hk : k<center (2*m)) : -M≤E.coeff k ∧ E.coeff k≤M := by
    obtain ⟨hl,hh⟩:=hpart k hk
    have h:= (hmassPart k).trans hmass
    change _≤M at h
    constructor <;> omega
  have hc := center_double m
  let k:=center (2*m)-1-u
  have hk : 1≤k := by dsimp [k]; omega
  have hkhi : k+1<center (2*m) := by dsimp [k]; omega
  have hkz : (k:ℤ)=z := by dsimp [k,z]; omega
  have hEc : -4*M≤curvature E z := by
    rw [← hkz,curvature,show (k:ℤ)-1=((k-1:ℕ):ℤ) by omega,
      show (k:ℤ)+1=((k+1:ℕ):ℤ) by omega]
    simp only [intCoeff_nat]
    have hl:=hE (k-1) (by omega)
    have hmid:=hE k (by omega)
    have hright:=hE (k+1) hkhi
    omega
  have hU : curvature (residualBlock m m) z≤curvature U z := by
    dsimp [U]
    rw [curvature_sum]
    exact Finset.single_le_sum (s:=I) (f:=fun i => curvature (residualBlock m i) z)
      (fun i hi => by
        have hib:=mem_Ico.mp hi
        have hwi : 2^r ≤ i := by dsimp [I,j] at hib; omega
        have hs:=strict_restrict i r hr hwi
        have h32 : (32:ℕ)≤2^r := by
          have hp:=pow_le_pow_right₀ (by decide : 1≤ (2:ℕ)) hr
          norm_num at hp
          exact hp
        have hch:=strict_to_chord _ _ _ _ (numB_shape i (by omega)) (by positivity) hs
        have hR:=upper_residual_chord m i (2^r) (by omega)
          (by dsimp [I,j] at hib; omega) hch
        have huwZ : (u:ℤ)<(2:ℤ)^r := by exact_mod_cast huW
        have hmidlo : 2*(center (2*m):ℤ)-2*((2^r : ℕ):ℤ)≤2*z+1 := by
          dsimp [z]
          linarith only [huwZ]
        have hmidhi : 2*z+1≤2*(center (2*m):ℤ) := by
          dsimp [z]
          have hu0 : 0≤(u:ℤ) := by positivity
          linarith only [hu0]
        exact chord_curvature _ _ _ _ hR hmidlo hmidhi)
      (mem_Ico.mpr (by dsimp [j]; omega))
  have htop:=top_residual_margin m (2^r) u (by omega) hu huW
    (strict_restrict m r hr (by omega))
  change _≤curvature (residualBlock m m) z at htop
  have hpay0:=weight_pays_prefix m hm
  have hpay : 4*M≤topWeight m*(2:ℤ)^(2*(m/2)) := by
    dsimp [M]
    simpa [mul_assoc] using hpay0
  have hrec : residual (2*m)=E+U := by dsimp [E]; ring
  calc
    0≤curvature E z+curvature U z := by linarith only [hEc,hU,htop,hpay]
    _=curvature (residual (2*m)) ((center (2*m):ℤ)-1-u) := by
      rw [hrec]
      change _=curvature (E+U) z
      simp only [curvature_eq_diff,firstDifference_add]
      ring

/-- Every positive power-concavity parameter, including the parameter
needed in the doubled-PC induction, holds on this band. -/
theorem residual_linear_pc_of_prefix_bound (m r u : ℕ) (hm : 96≤m)
    (hr : 5≤r) (hW : 2^r ≤ m/3) (hu : 1≤u) (huW : u<2^r)
    (p : ℤ) (hp : 1≤p)
    (hmass : (prefixNumerator m (m/3+1)).eval 1≤
      (2:ℤ)^(2*m)*5^(m/3+1)) :
    let R:=residual (2*m)
    let z:ℤ:=(center (2*m):ℤ)-1-u
    PowerConcaveAt p (intCoeff R (z-1)) (intCoeff R z) (intCoeff R (z+1)) := by
  let R:=residual (2*m)
  let z:ℤ:=(center (2*m):ℤ)-1-u
  change PowerConcaveAt p (intCoeff R (z-1)) (intCoeff R z) (intCoeff R (z+1))
  have hcurv:=residual_linear_of_prefix_bound m r u hm hr hW hu huW hmass
  change 0≤curvature R z at hcurv
  have hshape:HasShape R (2*center (2*m)-1):=(strong_even m (by omega)).residualShape
  have ha:=intCoeff_nonneg R hshape.nonneg (z-1)
  have hb:=intCoeff_nonneg R hshape.nonneg z
  have hc:=intCoeff_nonneg R hshape.nonneg (z+1)
  let a:=intCoeff R (z-1)
  let b:=intCoeff R z
  let c:=intCoeff R (z+1)
  change 0≤2*b-a-c at hcurv
  have hlc : a*c≤b^2 := by
    have hh:=mul_nonneg (show 0≤2*b-a-c by omega) (show 0≤2*b+a+c by dsimp [a,b,c]; linarith)
    nlinarith only [hh,sq_nonneg (a-c)]
  have h1:=mul_nonneg (show 0≤p-1 by omega) (sub_nonneg.mpr hlc)
  have h2:=mul_nonneg (show 0≤b by exact hb) hcurv
  change (b-a)*(c-b)≤p*(b^2-a*c)
  nlinarith only [h1,h2]

#print axioms residual_linear_of_prefix_bound
#print axioms residual_linear_pc_of_prefix_bound
end Swarm.BBFM7.LinearResidualChord
