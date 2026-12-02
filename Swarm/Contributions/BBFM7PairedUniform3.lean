import BBFM.Binary.BlockMonotonicity
import BBFM.Binary.UniformProducts
import BBFM.Binary.Results

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7.PairedUniform3

noncomputable section

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.deprecated false


lemma uniform_three : (uniform 3 : ℤ[X]) = 1 + X + X^2 := by
  norm_num [uniform, Finset.sum_range_succ] <;> ring

lemma uniform_three_comp :
    (1+X : ℤ[X]) * (uniform 3).comp (X^2) =
      uniform 3 * (1+X^3) := by
  rw [uniform_three]
  simp only [add_comp, one_comp, pow_comp, X_comp]
  ring

lemma uniform_three_nonneg (k : ℕ) : 0 ≤ (uniform 3 : ℤ[X]).coeff k := by
  rw [uniform_coeff]
  split_ifs <;> norm_num

lemma cube_mask_nonneg (k : ℕ) : 0 ≤ ((1+X^3 : ℤ[X])).coeff k := by
  simp only [coeff_add, coeff_one, coeff_X_pow]
  split_ifs <;> norm_num

lemma coeff_mul_pos_at (P Q : ℤ[X])
    (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k)
    (i j : ℕ) (hi : 0 < P.coeff i) (hj : 0 < Q.coeff j) :
    0 < (P*Q).coeff (i+j) := by
  rw [coeff_mul]
  have hm : (i,j) ∈ antidiagonal (i+j) := Finset.mem_antidiagonal.mpr rfl
  have hl : P.coeff i * Q.coeff j ≤
      ∑ x ∈ antidiagonal (i+j), P.coeff x.1 * Q.coeff x.2 :=
    Finset.single_le_sum (f := fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2)
      (fun x _ => mul_nonneg (hP x.1) (hQ x.2)) hm
  exact (mul_pos hi hj).trans_le hl

lemma binomial_positive (r k : ℕ) (hk : k ≤ r) :
    0 < ((1+X : ℤ[X])^r).coeff k := by
  rw [coeff_one_add_X_pow]
  exact_mod_cast Nat.choose_pos hk

lemma cube_binomial_positive (r k : ℕ) (hr : 3 ≤ r) (hk : k ≤ r+3) :
    0 < (((1+X : ℤ[X])^r)*(1+X^3)).coeff k := by
  by_cases h : k ≤ r
  · have h0 : 0 < ((1+X^3 : ℤ[X])).coeff 0 := by norm_num [coeff_add, coeff_one, coeff_X_pow]
    simpa only [Nat.add_zero] using coeff_mul_pos_at ((1+X)^r) (1+X^3)
      (binomial_coeff_nonneg r) cube_mask_nonneg k 0 (binomial_positive r k h) h0
  · have h3 : 0 < ((1+X^3 : ℤ[X])).coeff 3 := by norm_num [coeff_add, coeff_one, coeff_X_pow]
    have hh := coeff_mul_pos_at ((1+X)^r) (1+X^3)
      (binomial_coeff_nonneg r) cube_mask_nonneg (k-3) 3
      (binomial_positive r (k-3) (by omega)) h3
    rwa [show k-3+3=k by omega] at hh

/-- Every even numerator, including n=2, has a positive-interval quotient
by the same ordinary three-term uniform polynomial. -/
theorem positive_uniform_three_factor (m : ℕ) : 1 ≤ m →
    ∃ Q : ℤ[X], numB (2*m) = uniform 3 * Q ∧
      (∀ k, 0 ≤ Q.coeff k) ∧
      (∀ k, k ≤ 2*center (2*m)-2 → 0 < Q.coeff k) ∧
      (∀ k, 2*center (2*m)-2 < k → Q.coeff k = 0) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hsmall : m = 1
    · subst m
      have hrec := numB_even_recurrence 0
      change numB 2 = jump 0 * numB 0 + (1+X)^2*(numB 1).comp (X^2) at hrec
      have h1 : numB 1 = 1 := by
        have h := numB_odd 0
        change numB 1 = numB 0 at h
        rw [numB_zero] at h
        exact h
      have hj : jump 0 = 1+X^2 := jump_even_index 0
      have hc : center 2 = 1 := by norm_num [center, Finset.sum_range_succ]
      refine ⟨C 2, ?_, ?_, ?_, ?_⟩
      · change numB 2 = uniform 3 * C 2
        rw [hrec, numB_zero, h1, hj, uniform_three]
        simp only [mul_one, one_comp]
        norm_num <;> ring
      · intro k
        rw [coeff_C]
        split_ifs <;> norm_num
      · intro k hk
        have hk0 : k = 0 := by change k ≤ 2*center 2-2 at hk; omega
        subst k
        norm_num
      · intro k hk
        have hk0 : k ≠ 0 := by change 2*center 2-2 < k at hk; omega
        rw [coeff_C, if_neg hk0]
    · obtain ⟨P,hP,hPn,hPp,hPs⟩ := ih (m-1) (by omega) (by omega)
      obtain ⟨H,hH,hHn,hHp,hHs⟩ := ih (m/2) (by omega) (by omega)
      let K : ℤ[X] := (1+X)^(2*m-1)*(1+X^3)
      let Q : ℤ[X] := jump (m-1)*P + K*H.comp (X^2)
      have hK : ∀ k, 0 ≤ K.coeff k := by
        exact coeff_mul_nonneg _ _ (binomial_coeff_nonneg _) cube_mask_nonneg
      have hcomp : ∀ k, 0 ≤ (H.comp (X^2)).coeff k :=
        nonneg_comp_X_pow H 2 (by decide) hHn
      have hgeom : ∀ k, 0 ≤ (jump (m-1)*P).coeff k :=
        coeff_mul_nonneg _ _ (fun k => (jump_coeff_bounded _ k).1) hPn
      have hQ : ∀ k, 0 ≤ Q.coeff k := by
        intro k
        dsimp only [Q]
        rw [coeff_add]
        exact add_nonneg (hgeom k) (coeff_mul_nonneg _ _ hK hcomp k)
      have hh : numB m = uniform 3 * H := by
        rw [numB_even_part m, hH]
      have hmask : (1+X : ℤ[X])^(2*m)*(uniform 3).comp (X^2) =
          uniform 3*K := by
        rw [show 2*m=(2*m-1)+1 by omega, pow_add, pow_one, mul_assoc, uniform_three_comp]
        dsimp only [K]
        ring
      have hfactor : numB (2*m) = uniform 3*Q := by
        have hr := numB_even_recurrence (m-1)
        rw [show 2*(m-1)+2=2*m by omega, show m-1+1=m by omega] at hr
        rw [hr, hP, hh, mul_comp, ← mul_assoc ((1+X : ℤ[X])^(2*m)) ( (uniform 3).comp (X^2)), hmask]
        dsimp only [Q]
        ring
      refine ⟨Q,hfactor,hQ,?_,?_⟩
      · intro k hk
        let d := 2*center (2*(m/2))-2
        let i := min (k/2) d
        let j := k-2*i
        have hcen := center_double m
        rw [center_even_part m] at hcen
        have hcenH : 1 ≤ center (2*(m/2)) := by rw [center_double]; omega
        have hkd : k ≤ 2*d+(2*m-1)+3 := by dsimp only [d]; omega
        have hi : i ≤ d := min_le_right _ _
        have hi' : i ≤ k/2 := min_le_left _ _
        have hij : 2*i+j=k := by dsimp only [j]; omega
        have hj : j ≤ (2*m-1)+3 := by
          rcases le_total (k/2) d with h | h
          · have he : i=k/2 := min_eq_left h
            dsimp only [j]
            omega
          · have he : i=d := min_eq_right h
            dsimp only [j]
            omega
        have hposH : 0 < (H.comp (X^2)).coeff (2*i) := by
          rw [comp_square_coeff, if_pos (show 2 ∣ 2*i from ⟨i,rfl⟩),
            show 2*i/2=i by omega]
          exact hHp i hi
        have hposK : 0 < K.coeff j := cube_binomial_positive _ _ (by omega) hj
        have hpos := coeff_mul_pos_at K (H.comp (X^2)) hK hcomp j (2*i) hposK hposH
        rw [show j+2*i=k by omega] at hpos
        dsimp only [Q]
        rw [coeff_add]
        exact add_pos_of_nonneg_of_pos (hgeom k) hpos
      · intro k hk
        by_contra hne
        have hpos : 0 < Q.coeff k := lt_of_le_of_ne (hQ k) (Ne.symm hne)
        have htop : 0 < (uniform 3 : ℤ[X]).coeff 2 := by rw [uniform_coeff]; norm_num
        have h := coeff_mul_pos_at (uniform 3) Q uniform_three_nonneg hQ 2 k htop hpos
        have hc : 1 ≤ center (2*m) := by rw [center_double]; omega
        rw [← hfactor, numB_support _ _ (by omega)] at h
        omega

/-- The two smoothing terms at consecutive half-indices 2r and 2r+1
share exactly the same half-source numerator. Their sum is an ordinary
uniform convolution instead of two separately mixed dyadic kernels. -/
theorem paired_source_recurrence (r : ℕ) (hr : 1 ≤ r) :
    numB (4*r+2) =
      jump (2*r)*jump (2*r-1)*numB (4*r-2) +
        C 2*(uniform 3*((1+X)^(4*r)*(numB (2*r)).comp (X^2))) := by
  have h1 := numB_even_recurrence (2*r)
  have h2 := numB_even_recurrence (2*r-1)
  rw [show 2*(2*r)+2=4*r+2 by omega, show 2*(2*r)=4*r by omega] at h1
  rw [show 2*(2*r-1)+2=4*r by omega, show 2*(2*r-1)=4*r-2 by omega,
    show 2*r-1+1=2*r by omega] at h2
  rw [h1,h2,jump_even_index,numB_odd,uniform_three,pow_add]
  norm_num <;> ring

/-- The identical grouping works for the exact signed-corrected residual. -/
theorem paired_residual_recurrence (r : ℕ) (hr : 1 ≤ r) :
    residual (4*r+2) =
      jump (2*r)*(jump (2*r-1)*residual (4*r-2) + signedCorrection (2*r-1)) +
      signedCorrection (2*r) +
        C 2*(uniform 3*((1+X)^(4*r-1)*(numB (2*r)).comp (X^2))) := by
  have h1 := residual_step (2*r+1) (by omega)
  have h2 := residual_step (2*r) (by omega)
  rw [show 2*(2*r+1)=4*r+2 by omega, show 2*r+1-1=2*r by omega,
    show 2*(2*r)=4*r by omega] at h1
  rw [show 2*(2*r)=4*r by omega, show 2*(2*r-1)=4*r-2 by omega] at h2
  rw [h1,h2]
  unfold smoothing
  rw [show 2*(2*r+1)-1=(4*r-1)+2 by omega,
    show 2*(2*r)-1=4*r-1 by omega, jump_even_index, numB_odd,
    uniform_three, pow_add]
  norm_num <;> ring

lemma powerConcave_C_mul (p c : ℤ) (P : ℤ[X]) (h : PowerConcave p P) :
    PowerConcave p (C c * P) := by
  intro z
  have hc (t : ℤ) : intCoeff (C c * P) t = c*intCoeff P t := by
    unfold intCoeff
    split_ifs <;> simp [coeff_C_mul]
  rw [hc,hc,hc]
  have hh := h z
  unfold PowerConcaveAt at hh ⊢
  have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg c)
  nlinarith only [hm]

/-- Pairing gives a one-unit stronger PC parameter for the new smoothing
summand, conditional only on the strictly smaller source PC invariant. -/
theorem paired_residual_smoothing_pc (r : ℕ) (hr : 1 ≤ r)
    (hhalf : PowerConcave (2*(r:ℤ)-1) (numB (2*r))) :
    PowerConcave (4*(r:ℤ)-1)
      (C 2*(uniform 3*((1+X)^(4*r-1)*(numB (2*r)).comp (X^2)))) := by
  let S : ℤ[X] := (1+X)^(4*r-1)*(numB (2*r)).comp (X^2)
  have hs : HasShape S (2*(2*center (2*r))+(4*r-1)) :=
    binomial_comp_square_shape _ _ _ (by omega) (numB_shape _ (by omega))
  have hz : 0 < S.coeff 0 := by
    dsimp only [S]
    rw [mul_coeff_zero, comp_square_coeff]
    norm_num [coeff_one_add_X_pow]
    exact numB_coeff_pos _ (by omega) 0 (by omega)
  have hpc := extended_refinement_powerConcave (numB (2*r)) (2*center (2*r))
    (2*r-1) (4*r-1) (by omega) (center_degree_lower _) (by omega)
    (numB_shape _ (by omega)) (numB_coeff_pos _ (by omega) 0 (by omega))
    (by rw [show ((2*r-1 : ℕ) : ℤ)=2*(r:ℤ)-1 by omega]; exact hhalf)
  have hpc' : PowerConcave (4*(r:ℤ)-2) S := by
    rw [show 4*(r:ℤ)-2=((4*r-1 : ℕ) : ℤ)-1 by omega]
    exact hpc
  have hu := BinaryUniformPower.uniform_preserves_powerConcave S _ 3
    (4*(r:ℤ)-2) (by omega) (by omega) hs hz hpc'
  have he : 4*(r:ℤ)-2+1=4*(r:ℤ)-1 := by ring
  rw [he,mul_comm S] at hu
  exact powerConcave_C_mul _ 2 _ hu

/-- An exact mass-weighted defect identity. Unlike the mixed-defect bound,
it spends both self-defects as well as their cross term. -/
def defect (p a b c : ℤ) : ℤ := p*(b^2-a*c)-(b-a)*(c-b)

theorem mass_defect_identity (p a b c A B C : ℤ) :
    b*B*defect p (a+A) (b+B) (c+C) =
      (b+B)*(B*defect p a b c+b*defect p A B C) -
        (p-1)*(a*B-A*b)*(C*b-c*B) := by
  unfold defect
  ring

theorem powerConcaveAt_add_of_slope_budget (p a b c A B C : ℤ)
    (hb : 0 < b) (hB : 0 < B)
    (h : (p-1)*(a*B-A*b)*(C*b-c*B) ≤
      (b+B)*(B*defect p a b c+b*defect p A B C)) :
    PowerConcaveAt p (a+A) (b+B) (c+C) := by
  have he := mass_defect_identity p a b c A B C
  have hn : 0 ≤ b*B*defect p (a+A) (b+B) (c+C) := by linarith only [he,h]
  have hn' : 0 ≤ defect p (a+A) (b+B) (c+C) * (b*B) := by
    simpa only [mul_comm] using hn
  have hd := nonneg_of_mul_nonneg_left hn' (mul_pos hb hB)
  unfold defect at hd
  unfold PowerConcaveAt
  linarith only [hd]

/-- Ordinary uniform convolution transfers LC of the exact positive quotient. -/
theorem sourceLC_of_uniform_three_quotient (m : ℕ) (hm : 1 ≤ m)
    (hquot : ∀ Q : ℤ[X], numB (2*m) = uniform 3*Q → CoeffLogConcave Q) :
    CoeffLogConcave (numB (2*m)) := by
  obtain ⟨Q,hQ,hn,hp,hs⟩ := positive_uniform_three_factor m hm
  have hl := hquot Q hQ
  rw [hQ]
  intro k hk
  exact BinaryLC.logconcave_uniform_mul Q (2*center (2*m)-2) 3 hs hp hl k hk

lemma lc006 : CoeffLogConcave (numB 6) := by
  intro k hk
  by_cases h : k ≤ 10
  · rw [← BinaryCertificate.Bases.numerator006, BinaryCertificate.listPoly_coeff,
      BinaryCertificate.listPoly_coeff, BinaryCertificate.listPoly_coeff]
    interval_cases k <;> decide +kernel
  · have hc : center 6 = 5 := by decide +kernel
    rw [numB_support 6 (k+1) (by omega), mul_zero]
    positivity

lemma lc008 : CoeffLogConcave (numB 8) := by
  intro k hk
  by_cases h : k ≤ 24
  · rw [← BinaryCertificate.Bases.numerator008, BinaryCertificate.listPoly_coeff,
      BinaryCertificate.listPoly_coeff, BinaryCertificate.listPoly_coeff]
    interval_cases k <;> decide +kernel
  · have hc : center 8 = 12 := by decide +kernel
    rw [numB_support 8 (k+1) (by omega), mul_zero]
    positivity

/-- A new sufficient condition for the unchanged registered conjecture.
The quotient LC for all m≥5 is still a mathematical hypothesis. -/
theorem corrected_of_uniform_three_quotient
    (hquot : ∀ m : ℕ, 5 ≤ m → ∀ Q : ℤ[X],
      numB (2*m) = uniform 3*Q → CoeffLogConcave Q) :
    BBFM.RevisedConjecture7 := by
  change CorrectedBinaryLogConcavity
  intro n hn
  rw [numB_even_part n]
  by_cases h : 5 ≤ n/2
  · exact sourceLC_of_uniform_three_quotient (n/2) (by omega) (hquot (n/2) h)
  · have he : n/2=3 ∨ n/2=4 := by omega
    rcases he with h3 | h4
    · rw [h3, show 2 * 3 = 6 by rfl]
      exact lc006
    · rw [h4, show 2 * 4 = 8 by rfl]
      exact lc008

end
end Swarm.BBFM7.PairedUniform3
