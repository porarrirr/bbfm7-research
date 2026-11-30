import Swarm.Contributions.BBFM7MarkedTwoStep
import BBFM.Binary.LogConcavity.BinomialRefinementMLR
import BBFM.Binary.LogConcavity.LocalToTP2
import BBFM.Binary.Positivity

open Finset Polynomial BinaryResearch BinaryRefinementMLR

namespace Swarm.BBFM7.ParityFlux
noncomputable section

lemma binomial_pos (L : ℕ) (z : ℤ) (hz : 0 ≤ z) (hL : z ≤ (L : ℤ)) :
    0 < intBinomial L z := by
  rw [intBinomial, if_pos hz]
  exact_mod_cast Nat.choose_pos (show z.toNat ≤ L by omega)

/-- Stride two has the same likelihood-ratio order as stride one, including
both zero boundaries. No condition on the lower numerator is needed. -/
theorem binomial_two_minor (L : ℕ) (a b : ℤ) (hab : a ≤ b) :
    intBinomial L a * intBinomial L (b+2) ≤
      intBinomial L (a+2) * intBinomial L b := by
  by_cases ha : 0 ≤ a
  · by_cases hb : b+2 ≤ (L : ℤ)
    · have h₁ := intBinomial_adjacent_minor L a b hab
      have h₂ := intBinomial_adjacent_minor L (a+1) (b+1) (by omega)
      have ha' := binomial_pos L (a+1) (by omega) (by omega)
      have hb' := binomial_pos L (b+1) (by omega) (by omega)
      have hh := mul_le_mul h₁ h₂
        (mul_nonneg (intBinomial_nonneg _ _) (intBinomial_nonneg _ _))
        (mul_nonneg (intBinomial_nonneg _ _) (intBinomial_nonneg _ _))
      have hh' : intBinomial L a * intBinomial L (b+2) *
          (intBinomial L (a+1)*intBinomial L (b+1)) ≤
          intBinomial L (a+2)*intBinomial L b *
            (intBinomial L (a+1)*intBinomial L (b+1)) := by
        rw [show a+1+1=a+2 by ring, show b+1+1=b+2 by ring] at hh
        convert hh using 1 <;> ring
      exact (mul_le_mul_iff_right₀ (mul_pos ha' hb')).mp hh'
    · have hpos : 0 ≤ b+2 := by omega
      have hzero : intBinomial L (b+2)=0 := by
        rw [intBinomial, if_pos hpos, Nat.choose_eq_zero_of_lt (by omega)]
        norm_num
      rw [hzero, mul_zero]
      exact mul_nonneg (intBinomial_nonneg _ _) (intBinomial_nonneg _ _)
  · rw [intBinomial, if_neg ha, zero_mul]
    exact mul_nonneg (intBinomial_nonneg _ _) (intBinomial_nonneg _ _)

lemma kernel_two_minor (L k i j : ℕ) (hij : i ≤ j) :
    kernel L k j * kernel L (k+2) i ≤
      kernel L k i * kernel L (k+2) j := by
  simp only [kernel_eq_intBinomial]
  have h := binomial_two_minor L ((k:ℤ)-2*j) ((k:ℤ)-2*i) (by omega)
  convert h using 1 <;> push_cast <;> ring_nf

/-- The aligned two-step kernel is literally unchanged. This is stronger
than the shifted adjacent minor, which still compares two masks. -/
theorem kernel_shift_exact (L k i : ℕ) :
    kernel L (k+2) (i+1) = kernel L k i := by
  simp only [kernel_eq_intBinomial]
  congr 1
  push_cast
  ring

lemma kernel_nonneg (L k i : ℕ) : 0 ≤ kernel L k i := by
  rw [kernel_eq_intBinomial]
  exact intBinomial_nonneg _ _

def mass (f : ℕ → ℝ) (L k i : ℕ) : ℝ := f i * kernel L k i

def cdf (f : ℕ → ℝ) (L k u : ℕ) : ℝ :=
  ∑ i ∈ range u, mass f L k i

def stay (f : ℕ → ℝ) (L k N u : ℕ) : ℝ :=
  cdf f L k N * cdf f L (k+2) (u+1) -
    cdf f L (k+2) N * cdf f L k u

def advance (f : ℕ → ℝ) (L k N u : ℕ) : ℝ :=
  cdf f L (k+2) N * cdf f L k (u+1) -
    cdf f L k N * cdf f L (k+2) (u+1)

lemma cdf_succ (f : ℕ → ℝ) (L k u : ℕ) :
    cdf f L k (u+1)=cdf f L k u+mass f L k u := by
  simp only [cdf, sum_range_succ]

lemma sum_shift (g : ℕ → ℝ) (u : ℕ) :
    (∑ i ∈ range (u+1), g i)=g 0+∑ i ∈ range u,g (i+1) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    ring

lemma sum_cut (g : ℕ → ℝ) (N u : ℕ) (hu : u ≤ N) :
    (∑ i ∈ range u,g i)+(∑ j ∈ (range N).filter (fun j => ¬ j<u),g j)=
      ∑ j ∈ range N,g j := by
  have he : (range N).filter (fun j => j<u)=range u := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [← he, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  by_cases h : j<u <;> simp [h]

lemma sum_pair (s t : Finset ℕ) (f g : ℕ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, f i*g j) =
      (∑ i ∈ s,f i)*(∑ j ∈ t,g j) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]

/-- The finite boundary term is kept explicitly, rather than assuming
the posterior has full support. -/
lemma cut_identity (s t : Finset ℕ) (W V : ℕ → ℝ) (E : ℝ) :
    ((∑ i ∈ s,W i)+(∑ j ∈ t,W j))*(E+∑ i ∈ s,V i) -
      (E+(∑ i ∈ s,V i)+(∑ j ∈ t,V j))*(∑ i ∈ s,W i) =
      E*(∑ j ∈ t,W j)+
        ∑ i ∈ s,∑ j ∈ t,(V i*W j-W i*V j) := by
  simp only [sum_sub_distrib, sum_pair]
  ring

lemma cdf_aligned (f : ℕ → ℝ) (L k u : ℕ) :
    cdf f L (k+2) (u+1)=mass f L (k+2) 0+
      ∑ i ∈ range u, f (i+1)*kernel L k i := by
  unfold cdf
  rw [sum_shift]
  simp only [mass,kernel_shift_exact]

lemma total_aligned (f : ℕ → ℝ) (L k N : ℕ) (hfN : f N=0) :
    cdf f L (k+2) N=mass f L (k+2) 0+
      ∑ i ∈ range N,f (i+1)*kernel L k i := by
  have h := cdf_aligned f L k N
  rw [cdf_succ, mass, hfN, zero_mul, add_zero] at h
  exact h

/-- The stay mass is *exactly* a weighted sum of lower-source Toeplitz
minors and a single endpoint term. The identity has no curvature premise. -/
theorem stay_source_minors (f : ℕ → ℝ) (L k N u : ℕ)
    (hu : u≤N) (hfN : f N=0) :
    stay f L k N u =
      mass f L (k+2) 0 *
        (∑ j ∈ (range N).filter (fun j => ¬ j<u),mass f L k j) +
      ∑ i ∈ range u,∑ j ∈ (range N).filter (fun j => ¬ j<u),
        kernel L k i * kernel L k j * (f (i+1)*f j-f i*f (j+1)) := by
  let W := mass f L k
  let V := fun i => f (i+1)*kernel L k i
  let E := mass f L (k+2) 0
  let t := (range N).filter (fun j => ¬ j<u)
  have hW := sum_cut W N u hu
  have hV := sum_cut V N u hu
  unfold stay
  rw [cdf_aligned f L k u,total_aligned f L k N hfN]
  change (∑ i ∈ range N,W i)*(E+∑ i ∈ range u,V i) -
    (E+∑ i ∈ range N,V i)*(∑ i ∈ range u,W i) = _
  rw [← hW,← hV]
  calc
    _ = E*(∑ j ∈ t,W j)+∑ i ∈ range u,∑ j ∈ t,(V i*W j-W i*V j) := by
      have h := cut_identity (range u) t W V E
      convert h using 1 <;> ring
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      dsimp [V,W,mass]
      ring

/-- Conversely, advancement is paid solely by the stride-two binomial
minors. The lower input is required only to be nonnegative. -/
theorem advance_binomial_minors (f : ℕ → ℝ) (L k N u : ℕ) (hu : u<N) :
    advance f L k N u =
      ∑ i ∈ range (u+1),∑ j ∈ (range N).filter (fun j => ¬ j<u+1),
        f i*f j*(kernel L k i*kernel L (k+2) j-
          kernel L (k+2) i*kernel L k j) := by
  let W := mass f L (k+2)
  let V := mass f L k
  let t := (range N).filter (fun j => ¬ j<u+1)
  have hW := sum_cut W N (u+1) (by omega)
  have hV := sum_cut V N (u+1) (by omega)
  unfold advance cdf
  change (∑ i ∈ range N,W i)*(∑ i ∈ range (u+1),V i) -
    (∑ i ∈ range N,V i)*(∑ i ∈ range (u+1),W i) = _
  rw [← hW,← hV]
  have h := cut_identity (range (u+1)) t W V 0
  simp only [zero_add,zero_mul] at h
  rw [h]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  dsimp [W,V,mass]
  ring

theorem stay_nonneg (f : ℕ → ℝ) (L k N u : ℕ)
    (hu : u≤N) (hfN : f N=0) (hf : ∀ i,0≤f i)
    (hLC : ∀ i j, i≤j → f (i+1)*f j≥f i*f (j+1)) :
    0≤stay f L k N u := by
  rw [stay_source_minors f L k N u hu hfN]
  apply add_nonneg
  · exact mul_nonneg (mul_nonneg (hf _) (kernel_nonneg _ _ _))
      (sum_nonneg (fun j _ => mul_nonneg (hf j) (kernel_nonneg _ _ _)))
  · apply sum_nonneg
    intro i hi
    apply sum_nonneg
    intro j hj
    have hi' := mem_range.mp hi
    have hj' := (mem_filter.mp hj).2
    exact mul_nonneg (mul_nonneg (kernel_nonneg _ _ _) (kernel_nonneg _ _ _))
      (sub_nonneg.mpr (hLC i j (by omega)))

theorem advance_nonneg (f : ℕ → ℝ) (L k N u : ℕ)
    (hu : u<N) (hf : ∀ i,0≤f i) : 0≤advance f L k N u := by
  rw [advance_binomial_minors f L k N u hu]
  apply sum_nonneg
  intro i hi
  apply sum_nonneg
  intro j hj
  have hi' := mem_range.mp hi
  have hj' := (mem_filter.mp hj).2
  have hm := kernel_two_minor L k i j (by omega)
  exact mul_nonneg (mul_nonneg (hf i) (hf j)) (sub_nonneg.mpr (by simpa [mul_comm] using hm))

theorem row_balance (f : ℕ → ℝ) (L k N u : ℕ) :
    stay f L k N u+advance f L k N u=
      cdf f L (k+2) N * mass f L k u := by
  unfold stay advance
  rw [cdf_succ f L k u]
  ring

theorem column_balance (f : ℕ → ℝ) (L k N u : ℕ) :
    stay f L k N (u+1)+advance f L k N u =
      cdf f L k N*mass f L (k+2) (u+1) := by
  unfold stay advance
  rw [cdf_succ f L (k+2) (u+1)]
  ring

theorem column_zero (f : ℕ → ℝ) (L k N : ℕ) :
    stay f L k N 0=cdf f L k N*mass f L (k+2) 0 := by
  unfold stay cdf
  simp

/-- Nonnegative coupling weights for the actual smaller numerator.
Only its log-concavity (the existing induction input) is used. -/
theorem actual_source_flow (m L k u : ℕ) (hm : 2≤m)
    (hLC : CoeffLogConcave (numB m)) (hu : u<2*center m+1) :
    let f := fun i => ((numB m).coeff i : ℝ)
    0≤stay f L k (2*center m+1) u ∧
      0≤advance f L k (2*center m+1) u := by
  let f := fun i => ((numB m).coeff i : ℝ)
  have hf : ∀ i,0≤f i := fun i => by dsimp [f]; exact_mod_cast numB_nonneg m i
  have hfN : f (2*center m+1)=0 := by dsimp [f]; rw [numB_support m _ (by omega)]; norm_num
  have hc : ∀ i j, i≤j → f i*f (j+1)≤f (i+1)*f j := by
    intro i j hij
    by_cases hj : j+1≤2*center m
    · exact BinaryLC.shifted_cross f (2*center m)
        (fun a ha => by dsimp [f]; exact_mod_cast numB_coeff_pos m hm a ha)
        (fun a ha => by dsimp [f]; exact_mod_cast hLC a ha)
        i j 1 hij hj
    · have hzero : f (j+1)=0 := by dsimp [f]; rw [numB_support m _ (by omega)]; norm_num
      rw [hzero,mul_zero]
      exact mul_nonneg (hf _) (hf _)
  exact ⟨stay_nonneg f L k _ u (by omega) hfN hf hc,
    advance_nonneg f L k _ u hu hf⟩

end
end Swarm.BBFM7.ParityFlux

#print axioms Swarm.BBFM7.ParityFlux.stay_source_minors
#print axioms Swarm.BBFM7.ParityFlux.advance_binomial_minors
#print axioms Swarm.BBFM7.ParityFlux.actual_source_flow
