import Swarm.Contributions.BBFM7BinomialDyadicPC
import BBFM.Binary.RefinementSmoothing
import BBFM.Binary.LogConcavity.UniformClosure

/-! A shorter ordinary-LC mask, proved from the nonlocal PC identity.
The new identity uses PC at q+1, not PC at q, for an order-(q+1)
refinement. The ordinary curvature is paid by the nonlocal defects and
a product of two monotone coefficient differences. -/

open Polynomial Finset BinaryShape BinaryResearch
open Swarm.BBFM7.NonlocalPC
namespace Swarm.BBFM7.ShortMask

theorem shortened_identity (s : Finset ℤ) (q h : ℤ) (u v f : ℤ → ℤ)
    (hU : 2*moment s u f =
      h*weighted s u (next f)+(q-h)*weighted s u f-q*weighted s v (next f))
    (hV : 2*moment s v f =
      (h-1)*weighted s v (next f)-q*weighted s u f+(q-h+1)*weighted s v f) :
    (q+1)*((weighted s u f+weighted s v (next f))^2-
      (weighted s u f+weighted s v f)*(weighted s u (next f)+weighted s v (next f))) =
      (∑ i ∈ s, ∑ j ∈ s, wedge u v i j*defect (q+1) f i j) +
      (weighted s u (next f)+weighted s v (next f)-weighted s u f-weighted s v f)*
        (weighted s v (next f)-weighted s u f) := by
  have he := dyadic_defect_from_moments s q h u v f hU hV
  rw [nonlocal_sum_formula s q u v f] at he
  unfold pcDefect at he
  rw [nonlocal_sum_formula s (q+1) u v f]
  linear_combination he

theorem shortened_split_curvature (s : Finset ℤ) (q : ℕ) (h : ℤ) (f : ℤ → ℤ)
    (hv : ∀ i, maskV q h i≠0 → i∈s ∧ i+1∈s)
    (hn : ∀ i, 0≤f i) (hc : Cross f)
    (hpc : ∀ z, PowerConcaveAt ((q:ℤ)+1) (f (z-1)) (f z) (f (z+1)))
    (hm1 : weighted s (maskU q h) f ≤ weighted s (maskV q h) (next f))
    (hm2 : weighted s (maskU q h) f+weighted s (maskV q h) f ≤
      weighted s (maskU q h) (next f)+weighted s (maskV q h) (next f)) :
    0≤(weighted s (maskU q h) f+weighted s (maskV q h) (next f))^2-
      (weighted s (maskU q h) f+weighted s (maskV q h) f)*
        (weighted s (maskU q h) (next f)+weighted s (maskV q h) (next f)) := by
  obtain ⟨hU,hV⟩ := binomial_moments s q h f hv
  have he := shortened_identity s (q:ℤ) h (maskU q h) (maskV q h) f hU hV
  have hs : 0≤∑ i ∈ s, ∑ j ∈ s,
      wedge (maskU q h) (maskV q h) i j*defect ((q:ℤ)+1) f i j := by
    apply sum_nonneg
    intro i hi
    apply sum_nonneg
    intro j hj
    by_cases hij : i≤j
    · exact mul_nonneg (mask_wedge_nonneg q h i j hij)
        (nonlocal_nonneg _ f (by omega) hn hc hpc i j hij)
    · rw [wedge_swap (maskU q h) (maskV q h) j i,defect_swap ((q:ℤ)+1) f j i]
      exact mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr (mask_wedge_nonneg q h j i (by omega)))
        (neg_nonpos.mpr (nonlocal_nonneg _ f (by omega) hn hc hpc j i (by omega)))
  have hp : 0≤
      (weighted s (maskU q h) (next f)+weighted s (maskV q h) (next f)-
        weighted s (maskU q h) f-weighted s (maskV q h) f)*
      (weighted s (maskV q h) (next f)-weighted s (maskU q h) f) :=
    mul_nonneg (by omega) (sub_nonneg.mpr hm1)
  have hh := add_nonneg hs hp
  rw [← he] at hh
  exact nonneg_of_mul_nonneg_right hh (by omega : 0<(q:ℤ)+1)

/-- Coefficient extraction in the same finite convolution used in #71. -/
lemma coeff_mask_sum (r k : ℕ) (P : ℤ[X]) :
    (((1+X)^r)*P.comp (X^2)).coeff k =
      ∑ j ∈ range (k/2+1), (r.choose (k-2*j):ℤ)*P.coeff j := by
  rw [mul_comm, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [comp_square_coeff, coeff_one_add_X_pow]
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => i/2) ?_ ?_ ?_ ?_
  · intro i hi
    rcases mem_filter.mp hi with ⟨hir,hi2⟩
    simp only [mem_range] at hir ⊢
    omega
  · intro i hi j hj he
    rcases mem_filter.mp hi with ⟨hir,hi2⟩
    rcases mem_filter.mp hj with ⟨hjr,hj2⟩
    omega
  · intro j hj
    refine ⟨2*j,mem_filter.mpr ⟨?_,by omega⟩,?_⟩
    · simp only [mem_range] at hj ⊢
      omega
    · omega
  · intro i hi
    rcases mem_filter.mp hi with ⟨hir,hi2⟩
    have he : 2*(i/2)=i := by omega
    rw [he]
    ring

lemma weighted_nat_coeff (s : Finset ℤ) (r k : ℕ) (P : ℤ[X])
    (hs : ∀ i : ℕ, i≤k/2 → (i:ℤ)∈s) :
    weighted s (fun i => chooseZ r ((k:ℤ)-2*i)) (intCoeff P) =
      (((1+X)^r)*P.comp (X^2)).coeff k := by
  classical
  let t : Finset ℤ := (range (k/2+1)).image (fun i : ℕ => (i:ℤ))
  have hts : t⊆s := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact hs j (by have := mem_range.mp hj; omega)
  unfold weighted
  rw [← sum_subset hts (fun i _ hi => by
    by_cases hz : i<0
    · simp [intCoeff,not_le.mpr hz]
    · have he : (i.toNat:ℤ)=i := by omega
      have hi' : k/2 < i.toNat := by
        by_contra! hn
        exact hi (mem_image.mpr ⟨i.toNat,mem_range.mpr (by omega),he⟩)
      change chooseZ r ((k:ℤ)-2*i) * intCoeff P i = 0
      rw [chooseZ_neg r (by omega : (k:ℤ)-2*i<0),zero_mul])]
  rw [coeff_mask_sum]
  dsimp [t]
  rw [Finset.sum_image (by intro a _ b _ hab; exact Nat.cast_injective hab)]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [show (k:ℤ)-2*(i:ℤ)=((k-2*i:ℕ):ℤ) by omega,intCoeff_nat]
  simp [chooseZ]

lemma cross_of_shape_pc (P : ℤ[X]) (d : ℕ) (p : ℤ) (hp : 1≤p)
    (hs : HasShape P d) (h0 : 0<P.coeff 0) (hpc : PowerConcave p P) :
    Cross (intCoeff P) := by
  have hLC (k : ℕ) (hk : 1≤k) :
      P.coeff (k-1)*P.coeff (k+1) ≤ P.coeff k^2 := by
    by_cases hkd : k≤d
    · have hh := hpc (k:ℤ)
      rw [show (k:ℤ)-1=((k-1:ℕ):ℤ) by omega,
        show (k:ℤ)+1=((k+1:ℕ):ℤ) by omega,intCoeff_nat,intCoeff_nat,intCoeff_nat] at hh
      exact powerConcaveAt_logconcave _ _ _ _ hp (hs.nonneg _)
        (BinaryLC.shape_positive P d hs h0 k hkd) (hs.nonneg _) hh
    · rw [hs.support (k+1) (by omega),mul_zero]
      positivity
  have hTP : BBFMCombinatorics.TP2 (fun z => (intCoeff P z:ℝ)) := by
    apply BinaryLC.TP2_of_positive_interval _ d
    · intro z
      exact_mod_cast intCoeff_nonneg P hs.nonneg z
    · intro z hz
      rcases hz with hz|hz
      · simp [intCoeff,not_le.mpr hz]
      · have hz0 : 0≤z := by omega
        simp [intCoeff,hz0,hs.support z.toNat (by omega)]
    · intro k hk
      rw [intCoeff_nat]
      exact_mod_cast BinaryLC.shape_positive P d hs h0 k hk
    · intro k hk
      simp only [intCoeff_nat]
      exact_mod_cast hLC k hk
  intro i j hij
  have hh := hTP 0 1 (i+1) (j+1) (by omega) (by omega)
  simp only [sub_zero, show i+1-1=i by ring, show j+1-1=j by ring] at hh
  exact_mod_cast (show (intCoeff P i:ℝ)*(intCoeff P (j+1):ℝ) ≤
    (intCoeff P (i+1):ℝ)*(intCoeff P j:ℝ) by simpa only [mul_comm] using hh)

/-- Ordinary log-concavity at every lower-half position after one fewer
Bernoulli factor than the standard PC-preserving mask. -/
theorem short_refinement_lower (P : ℤ[X]) (d q k : ℕ)
    (hq : 1≤q) (hk : 1≤k) (hhalf : 2*k≤2*d+q+1)
    (hs : HasShape P d) (h0 : 0<P.coeff 0)
    (hpc : PowerConcave ((q:ℤ)+1) P) :
    (((1+X)^(q+1))*P.comp (X^2)).coeff (k-1)*
      (((1+X)^(q+1))*P.comp (X^2)).coeff (k+1) ≤
      ((((1+X)^(q+1))*P.comp (X^2)).coeff k)^2 := by
  let h : ℤ := ((k-1:ℕ):ℤ)
  let s : Finset ℤ := Icc (-(q:ℤ)-2) ((k:ℤ)+3)
  let f := intCoeff P
  let H : ℤ[X] := (1+X)^q * P.comp (X^2)
  let Q : ℤ[X] := (1+X)^(q+1) * P.comp (X^2)
  have hu : ∀ i, maskU q h i≠0 → i∈s ∧ i+1∈s := by
    intro i hi
    have hb := chooseZ_bounds q (h-2*i) hi
    simp only [s,mem_Icc]
    dsimp [h] at hb
    omega
  have hv : ∀ i, maskV q h i≠0 → i∈s ∧ i+1∈s := by
    intro i hi
    have hb := chooseZ_bounds q (h-2*i-1) hi
    simp only [s,mem_Icc]
    dsimp [h] at hb
    omega
  have hnat (j : ℕ) (hj : j≤k+1) : ∀ i : ℕ, i≤j/2 → (i:ℤ)∈s := by
    intro i hi
    simp only [s,mem_Icc]
    omega
  have hh1 : h+1=(k:ℤ) := by dsimp [h]; omega
  have hh2 : h+2=((k+1:ℕ):ℤ) := by dsimp [h]; omega
  have hU : weighted s (maskU q h) f=H.coeff (k-1) :=
    weighted_nat_coeff s q (k-1) P (hnat (k-1) (by omega))
  have hV : weighted s (maskV q h) (next f)=H.coeff k := by
    rw [← shift_weighted s (maskV q h) f hv]
    have he : (fun i => maskV q h (i-1)) = fun i => chooseZ q ((k:ℤ)-2*i) := by
      funext i
      unfold maskV
      congr 1
      omega
    rw [he]
    exact weighted_nat_coeff s q k P (hnat k (by omega))
  have hQ0 : binomialRefinedAt s q f h=Q.coeff (k-1) :=
    weighted_nat_coeff s (q+1) (k-1) P (hnat (k-1) (by omega))
  have hQ1 : binomialRefinedAt s q f (h+1)=Q.coeff k := by
    rw [hh1]
    exact weighted_nat_coeff s (q+1) k P (hnat k (by omega))
  have hQ2 : binomialRefinedAt s q f (h+2)=Q.coeff (k+1) := by
    rw [hh2]
    exact weighted_nat_coeff s (q+1) (k+1) P (hnat (k+1) (by omega))
  obtain ⟨hA,hB,hC⟩ := binomial_refined_split s q h f hu hv
  change binomialRefinedAt s q f h = weighted s (maskU q h) f+weighted s (maskV q h) f at hA
  change binomialRefinedAt s q f (h+1) = weighted s (maskU q h) f+weighted s (maskV q h) (next f) at hB
  change binomialRefinedAt s q f (h+2) = weighted s (maskU q h) (next f)+weighted s (maskV q h) (next f) at hC
  rw [hQ0] at hA
  rw [hQ1] at hB
  rw [hQ2] at hC
  have hHshape : HasShape H (2*d+q) := binomial_comp_square_shape P d q hq hs
  have hQshape : HasShape Q (2*d+q+1) := by
    convert binomial_comp_square_shape P d (q+1) (by omega) hs using 1
    omega
  have hm1 : weighted s (maskU q h) f≤weighted s (maskV q h) (next f) := by
    rw [hU,hV]
    simpa only [Nat.sub_add_cancel hk] using hHshape.mono (k-1) (by omega)
  have hm2 : weighted s (maskU q h) f+weighted s (maskV q h) f≤
      weighted s (maskU q h) (next f)+weighted s (maskV q h) (next f) := by
    rw [←hA,←hC]
    by_cases hc : 2*k<2*d+q+1
    · have he := hQshape.mono (k-1) (by omega)
      rw [Nat.sub_add_cancel hk] at he
      exact he.trans (hQshape.mono k hc)
    · have he := hQshape.symm (k-1) (by omega)
      rw [show 2*d+q+1-(k-1)=k+1 by omega] at he
      exact he.le
  have hh := shortened_split_curvature s q h f hv (intCoeff_nonneg P hs.nonneg)
    (cross_of_shape_pc P d _ (by omega) hs h0 hpc) hpc hm1 hm2
  rw [←hA,←hB,←hC] at hh
  exact sub_nonneg.mp hh

/-- The entire ordinary LC sequence, not merely a near-edge statement. -/
theorem short_refinement_lc (P : ℤ[X]) (d q : ℕ) (hq : 1≤q)
    (hs : HasShape P d) (h0 : 0<P.coeff 0)
    (hpc : PowerConcave ((q:ℤ)+1) P) :
    CoeffLogConcave (((1+X)^(q+1))*P.comp (X^2)) := by
  let Q : ℤ[X] := (1+X)^(q+1) * P.comp (X^2)
  let D := 2*d+q+1
  have hQ : HasShape Q D := by
    convert binomial_comp_square_shape P d (q+1) (by omega) hs using 1
    dsimp [D]
    omega
  intro k hk
  change Q.coeff (k-1)*Q.coeff (k+1)≤Q.coeff k^2
  by_cases ht : D≤k
  · rw [hQ.support (k+1) (by omega),mul_zero]
    positivity
  by_cases hl : 2*k≤D
  · exact short_refinement_lower P d q k hq hk hl hs h0 hpc
  · let j := D-k
    have hj : 1≤j := by dsimp [j]; omega
    have hjhalf : 2*j≤D := by dsimp [j]; omega
    have hh := short_refinement_lower P d q j hq hj hjhalf hs h0 hpc
    change Q.coeff (j-1)*Q.coeff (j+1)≤Q.coeff j^2 at hh
    rw [hQ.symm (k-1) (by omega),hQ.symm k (by omega),hQ.symm (k+1) (by omega)]
    have h1 : D-(k-1)=j+1 := by dsimp [j]; omega
    have h2 : D-(k+1)=j-1 := by dsimp [j]; omega
    rw [h1,h2]
    simpa only [j,mul_comm] using hh

end Swarm.BBFM7.ShortMask

#print axioms Swarm.BBFM7.ShortMask.short_refinement_lc
