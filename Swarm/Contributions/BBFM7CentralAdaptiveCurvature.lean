import Swarm.Contributions.BBFM7CentralUnconditionalCurvature

/-!
# Adaptive coarse-prefix curvature on the actual source path law

The fixed 32-prefix cutoff of #345 is unnecessary. For any cutoff c,
the actual discarded coarse mass is at most 63*(4/9)^(2*c+1).
The original relative Turan margin and full band are preserved if the
total omitted mass and signed curvature are paid using the actual witness
radius and curvature constant. Public #345 lemmas are imported; its private
path/moment proof steps are reproduced below with the new cutoff. No
polynomial coefficient outside the retained cutoff is required to satisfy
a quadratic envelope.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.SourcePathKernel.JointMoments
open Swarm.BBFM7.SourcePathKernel.JointMoments.Exponential
open Swarm.BBFM7.SourcePathKernel.JointMoments.Exponential.Stopped
open Swarm.BBFM7.LiteralUniformClassification
open Swarm.BBFM7.AlgebraicCentralMoment
open Swarm.BBFM7.TiltedUniformLoss
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.CentralMomentPayment
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.CentralFineMoments
open scoped BigOperators

open Swarm.BBFM7.CentralUnconditionalCurvature

namespace Swarm.BBFM7.CentralAdaptiveCurvature

noncomputable section

def badBudget (c : ℕ) : ℝ :=
  63 * (4 / 9 : ℝ) ^ (2*c+1) + 16 * 63 * (4 / 9 : ℝ) ^ 257 + 1 / (10 : ℝ) ^ 20

lemma adaptive_cutoff_implies_last_lag (s m a b c : ℕ) (hs : 1 ≤ s) (hba : b ≤ a) (ha : a ≤ m)
    {γ : List ℕ} (hγ : γ ∈ pathList s m a b)
    (hcut : pathCoarse a γ < levelRow s m - c) :
    2*c+1 ≤ pathL m γ (s - 1) := by
  obtain ⟨_, _, _, _, hlast⟩ := mem_pathList_admissible s m a b hba ha hγ
  have hco := hlast hs
  have hm : levelRow s m = levelRow (s - 1) m / 2 := by
    rw [levelRow_eq_div, levelRow_eq_div, Nat.div_div_eq_div_mul]
    congr 1
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
  unfold pathL
  omega

theorem actual_adaptive_cutoff_fail_prob (s m q c : ℕ) (hs : 1 ≤ s) (hq : q ≤ 2)
    (hb : if q = 0 then True else 1 ≤ m) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hy : 3 / 8 ≤ z ^ (2 ^ s)) :
    let P := pathList s m m (if q = 0 then 0 else 1)
    (∑ idx : Fin P.length,
      if pathCoarse m P[idx] < levelRow s m - c then pathWeight z m q s m P[idx] else 0) ≤
      63 * (4 / 9 : ℝ) ^ (2*c+1) := by
  intro P
  have hba : (if q = 0 then 0 else 1) ≤ m := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · simp [hq0] at hb ⊢; exact hb
  have hle :
      (∑ idx : Fin P.length,
        if pathCoarse m P[idx] < levelRow s m - c then pathWeight z m q s m P[idx] else 0) ≤
      ∑ idx : Fin P.length,
        pathWeight z m q s m P[idx] * (if 2*c+1 ≤ pathL m P[idx] (s - 1) then (1 : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro idx _
    have hw := pathWeight_nonneg z hz.le m q s m le_rfl hq hb P[idx]
    by_cases hcut : pathCoarse m P[idx] < levelRow s m - c
    · have hmem : P[idx] ∈ pathList s m m (if q = 0 then 0 else 1) := List.getElem_mem idx.isLt
      have hl : 2*c+1 ≤ pathL m P[idx] (s - 1) :=
        adaptive_cutoff_implies_last_lag s m m (if q = 0 then 0 else 1) c hs hba le_rfl hmem hcut
      rw [ite_eq_left hcut, ite_eq_left hl, mul_one]
    · rw [ite_eq_right hcut]
      have h01 : (0 : ℝ) ≤ if 2*c+1 ≤ pathL m P[idx] (s - 1) then 1 else 0 := by
        by_cases h65 : 2*c+1 ≤ pathL m P[idx] (s - 1)
        · rw [ite_eq_left h65]; norm_num
        · rw [ite_eq_right h65]
      exact mul_nonneg hw h01
  refine hle.trans ?_
  rw [← list_map_sum_eq_fin_sum P
    (fun γ => pathWeight z m q s m γ * (if 2*c+1 ≤ pathL m γ (s - 1) then (1 : ℝ) else 0))]
  rw [pathList_expect_eq_pathExpect s (s - 1) m m q (by omega) le_rfl hq hb z hz.le
    (fun l => if 2*c+1 ≤ l then (1 : ℝ) else 0)]
  have hf : ∀ r ≤ s - 1, 3 / 5 ≤ levelTilt r z ∧ levelTilt r z ≤ 1 ∧ 3 / 8 ≤ (levelTilt r z) ^ 2 := by
    intro r hr
    exact fine_tilt_range s z hz hz1 hy r (by omega)
  exact tail_probability_le (s - 1) m (if q = 0 then 0 else 1) (2*c+1) z hf

private lemma coeff_comp_X_pow (A : ℝ[X]) (W : ℕ) (hW : 0 < W) (n : ℕ) :
    (A.comp (X ^ W)).coeff n = if W ∣ n then A.coeff (n / W) else 0 := by
  conv_lhs => rw [A.as_sum_support_C_mul_X_pow]
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    ← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hdiv : W ∣ n
  · rw [ite_eq_left hdiv]
    obtain ⟨q, rfl⟩ := hdiv
    rw [Nat.mul_div_cancel_left q hW]
    by_cases hq : q ∈ A.support
    · rw [Finset.sum_eq_single q]
      · simp [mul_comm]
      · intro b _ hbq
        simp [hbq.symm, ne_of_gt hW]
      · intro h; exact (h hq).elim
    · rw [Polynomial.notMem_support_iff.mp hq]
      apply Finset.sum_eq_zero
      intro b hb
      have hbq : b ≠ q := fun h => hq (h ▸ hb)
      simp [hbq.symm, ne_of_gt hW]
  · rw [ite_eq_right hdiv]
    apply Finset.sum_eq_zero
    intro b _
    have hne : n ≠ W * b := fun h => hdiv ⟨b, h⟩
    simp [hne]

private lemma polyMass_pathFullPoly (z : ℝ) (m q s a : ℕ) (γ : List ℕ) :
    polyMass (pathFullPoly z m q s a γ) =
      polyMass (pathFinePoly z m q s γ) *
        polyMass (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse a γ)) (z ^ (2 ^ s))) := by
  unfold pathFullPoly pathCoarsePoly
  rw [polyMass_mul, polyMass_comp_X_pow]

private lemma pathWeight_eq_div (z : ℝ) (m q s : ℕ) (γ : List ℕ) :
    pathWeight z m q s m γ =
      polyMass (pathFullPoly z m q s m γ) / polyMass (tiltedPoly (sourceFamily m q) z) := rfl

structure AdaptiveEnvelope (M : ℕ) (y : ℝ) where
  cutoff : ℕ
  B : ℝ
  R2 : ℝ
  gamma : ℝ
  h : ℝ
  Dminus : ℝ
  Dplus : ℝ
  xi : ℕ → ℝ
  hB : (2 : ℝ) ^ (-44 : ℤ) ≤ B
  hR0 : 0 ≤ R2
  hRmax : R2 < 10 ^ 9
  hh : 1 / 2 ≤ h
  hgamma : 0 ≤ gamma
  hDm : 0 ≤ Dminus
  hDp : 0 ≤ Dplus
  hmiss : R2 * badBudget cutoff < 1 / 2
  hloss : (4 / (3 / 8 : ℝ) ^ 3) * badBudget cutoff < B / 2
  henv : ∀ a, M - cutoff ≤ a → a ≤ M → ∀ j : ℤ,
    polyMass (tiltedPoly (prefixNumerator M a) y) * B * (R2 - ((j : ℝ) - xi a) ^ 2) ≤
      second (coeffZ (tiltedPoly (prefixNumerator M a) y)) j
  hxi : ∀ a, M - cutoff ≤ a → a ≤ M →
    -Dminus ≤ xi M - xi a ∧ xi M - xi a ≤ ((M - a : ℕ) : ℝ) + Dplus
  hradius :
    (Real.sqrt (((M : ℝ) + 1) / 2 + 1 + (Dminus + gamma) ^ 2 +
      (5 / 2 + max 0 (Dplus + 1 / 2 - gamma)) ^ 2) + h + 1 / 2) ^ 2 ≤ R2 - 9

/-- Any certificate satisfying the original #162 radius `(sqrt S_old + h + 1/2)^2 ≤ R2 - 2`
automatically satisfies the 9-unit slack requirement via `nine_units_slack`. -/
def AdaptiveEnvelope.ofOldSlack (M cutoff : ℕ) (y B R2 gamma h Dminus Dplus : ℝ) (xi : ℕ → ℝ)
    (hB : (2 : ℝ) ^ (-44 : ℤ) ≤ B) (hR0 : 0 ≤ R2) (hRmax : R2 < 10 ^ 9)
    (hh : 1 / 2 ≤ h) (hgamma : 0 ≤ gamma) (hDm : 0 ≤ Dminus) (hDp : 0 ≤ Dplus)
    (hmiss : R2 * badBudget cutoff < 1 / 2)
    (hloss : (4 / (3 / 8 : ℝ) ^ 3) * badBudget cutoff < B / 2)
    (henv : ∀ a, M - cutoff ≤ a → a ≤ M → ∀ j : ℤ,
      polyMass (tiltedPoly (prefixNumerator M a) y) * B * (R2 - ((j : ℝ) - xi a) ^ 2) ≤
        second (coeffZ (tiltedPoly (prefixNumerator M a) y)) j)
    (hxi : ∀ a, M - cutoff ≤ a → a ≤ M →
      -Dminus ≤ xi M - xi a ∧ xi M - xi a ≤ ((M - a : ℕ) : ℝ) + Dplus)
    (hold : (Real.sqrt (((M : ℝ) + 1) / 2 + 2 + (Dminus + gamma) ^ 2 +
      (7 / 2 + max 0 (Dplus + 1 / 2 - gamma)) ^ 2) + h + 1 / 2) ^ 2 ≤ R2 - 2) :
    AdaptiveEnvelope M y where
  cutoff := cutoff
  B := B
  R2 := R2
  gamma := gamma
  h := h
  Dminus := Dminus
  Dplus := Dplus
  xi := xi
  hB := hB
  hR0 := hR0
  hRmax := hRmax
  hh := hh
  hgamma := hgamma
  hDm := hDm
  hDp := hDp
  hmiss := hmiss
  hloss := hloss
  henv := henv
  hxi := hxi
  hradius := by
    set U := max (0 : ℝ) (Dplus + 1 / 2 - gamma)
    set Sold := ((M : ℝ) + 1) / 2 + 2 + (Dminus + gamma) ^ 2 + (7 / 2 + U) ^ 2
    set Snew := ((M : ℝ) + 1) / 2 + 1 + (Dminus + gamma) ^ 2 + (5 / 2 + U) ^ 2
    exact nine_units_slack U Sold Snew (Real.sqrt Sold) (Real.sqrt Snew) h R2
      (le_max_left _ _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by linarith)
      (by dsimp [Sold, Snew]; linarith)
      (Real.sq_sqrt (by dsimp [Sold]; positivity))
      (Real.sq_sqrt (by dsimp [Snew]; positivity))
      hold

/-! ### 4. Modular helper lemmas for the central curvature proof -/

private lemma fineVarScaled_nonneg (m q s : ℕ) (z : ℝ) (hz : 0 ≤ z) (γ : List ℕ) :
    0 ≤ fineVarScaled m q s z γ := by
  unfold fineVarScaled fineVariance levelVariance bitVar bitProb
  apply div_nonneg _ (sq_nonneg _)
  apply Finset.sum_nonneg
  intro i _
  have hp0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t / (1 + t) * (1 - t / (1 + t)) := fun t ht => by
    have h1 : 0 < 1 + t := by linarith
    exact mul_nonneg (div_nonneg ht h1.le) (sub_nonneg.mpr ((div_le_one h1).2 (by linarith)))
  exact add_nonneg
    (mul_nonneg (by positivity) (hp0 _ (pow_nonneg hz _)))
    (mul_nonneg (by positivity) (hp0 _ (pow_nonneg hz _)))

private lemma sum_support_coeff_eq_polyMass (G : ℝ[X]) :
    (∑ r ∈ G.support, G.coeff r) = polyMass G := by
  unfold polyMass
  rw [Polynomial.eval_eq_sum]
  simp [Polynomial.sum_def]

/-- Step A: Pointwise per-path curvature lower bound for both good and bad paths. -/
private lemma per_path_curv_bound (s m q : ℕ) (hM : 256 ≤ levelRow s m)
    (hq : q ≤ 2) (hb : if q = 0 then True else 1 ≤ m)
    (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (hy : 3 / 8 ≤ z ^ (2 ^ s))
    (env : AdaptiveEnvelope (levelRow s m) (z ^ (2 ^ s)))
    (k : ℕ) (γ : List ℕ) (hmem : γ ∈ pathList s m m (if q = 0 then 0 else 1))
    (goodG goodB : ℝ[X])
    (hgood_spec : (firstDefIndex s m γ = s ∧ levelRow s m - env.cutoff ≤ pathCoarse m γ) →
      LiteralUniformClassification.Nonneg goodG ∧
      LiteralUniformClassification.Nonneg goodB ∧
      pathFinePoly z m q s γ =
        LiteralUniformClassification.pure (2 ^ s) ^ 3 * goodG + tilt (2 ^ s) z ^ 3 * goodB ∧
      polyMass (tilt (2 ^ s) z ^ 3 * goodB) ≤
        (1 / (10 : ℝ) ^ 20) * polyMass (pathFinePoly z m q s γ)) :
    let Fz := tiltedPoly (sourceFamily m q) z
    let Q := tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m γ)) (z ^ (2 ^ s))
    let isGood := firstDefIndex s m γ = s ∧ levelRow s m - env.cutoff ≤ pathCoarse m γ
    let w := pathWeight z m q s m γ
    let wGood := if isGood then (polyMass goodG * polyMass Q) / polyMass Fz else 0
    let goodSqErr := if isGood then
      (polyMass Q / polyMass Fz) *
        ∑ r ∈ goodG.support,
          goodG.coeff r *
            ((((k : ℤ) + 1 - (r : ℤ)) / ((2 ^ s : ℕ) : ℤ) - 1 : ℤ) - env.xi (pathCoarse m γ)) ^ 2
      else 0
    let badCharge :=
      if isGood then (4 / (3 / 8 : ℝ) ^ 3) * ((1 / (10 : ℝ) ^ 20) * w)
      else if firstDefIndex s m γ < s then (4 / (3 / 8 : ℝ) ^ 3) * (w * pathStopCost s m γ)
      else (4 / (3 / 8 : ℝ) ^ 3) * w
    env.B * (env.R2 * wGood - goodSqErr) - badCharge ≤
      ((2 : ℝ) ^ s) ^ 3 * (second (coeffZ (pathFullPoly z m q s m γ)) (k : ℤ) / polyMass Fz) := by
  intro Fz Q isGood w wGood goodSqErr badCharge
  have hW_pos : 0 < 2 ^ s := by positivity
  have hWr_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hW_cast : ((2 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ s := by push_cast; rfl
  have hba : (if q = 0 then 0 else 1) ≤ m := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · simp [hq0] at hb ⊢; exact hb
  have hadm := mem_pathList_admissible s m m (if q = 0 then 0 else 1) hba le_rfl hmem
  have hF_pos : 0 < polyMass Fz := polyMass_prefixFamily_pos m m q le_rfl hq hb z hz.le
  have hw_nn : 0 ≤ w := pathWeight_nonneg z hz.le m q s m le_rfl hq hb γ
  have hQ_nn : LiteralDeficiency.Nonneg Q :=
    tiltedPoly_nonneg _ (prefixNumerator_nonnegative _ _) (z ^ (2 ^ s)) (pow_nonneg hz.le _)
  have hQ_comp_nn : LiteralDeficiency.Nonneg (Q.comp (X ^ (2 ^ s))) := by
    intro t
    rw [coeff_comp_X_pow Q (2 ^ s) hW_pos]
    split_ifs
    · exact hQ_nn _
    · exact le_rfl
  have hQ_mass_nn : 0 ≤ polyMass Q := by
    rw [polyMass_tiltedPoly]
    exact mass_nonnegative (z ^ (2 ^ s)) (pow_nonneg hz.le _) _ (prefixNumerator_nonnegative _ _)
  by_cases hgood : isGood
  · obtain ⟨hG_nn, hB_nn, hsplit, hB_mass⟩ := hgood_spec hgood
    have hfull :
        pathFullPoly z m q s m γ =
          LiteralUniformClassification.pure (2 ^ s) ^ 3 * goodG * Q.comp (X ^ (2 ^ s)) +
          tilt (2 ^ s) z ^ 3 * (goodB * Q.comp (X ^ (2 ^ s))) := by
      unfold pathFullPoly pathCoarsePoly
      rw [hsplit]
      change (LiteralUniformClassification.pure (2 ^ s) ^ 3 * goodG + tilt (2 ^ s) z ^ 3 * goodB) *
        Q.comp (X ^ (2 ^ s)) = _
      ring
    have hsec_add :
        second (coeffZ (pathFullPoly z m q s m γ)) (k : ℤ) =
          second (coeffZ (LiteralUniformClassification.pure (2 ^ s) ^ 3 * goodG * Q.comp (X ^ (2 ^ s)))) (k : ℤ) +
          second (coeffZ (tilt (2 ^ s) z ^ 3 * (goodB * Q.comp (X ^ (2 ^ s))))) (k : ℤ) := by
      rw [hfull]
      have hc : coeffZ (LiteralUniformClassification.pure (2 ^ s) ^ 3 * goodG * Q.comp (X ^ (2 ^ s)) +
          tilt (2 ^ s) z ^ 3 * (goodB * Q.comp (X ^ (2 ^ s)))) =
          fun t => coeffZ (LiteralUniformClassification.pure (2 ^ s) ^ 3 * goodG * Q.comp (X ^ (2 ^ s))) t +
            coeffZ (tilt (2 ^ s) z ^ 3 * (goodB * Q.comp (X ^ (2 ^ s)))) t :=
        funext (fun t => coeffZ_add _ _ t)
      rw [hc, CentralUnconditionalCurvature.second_add]
    have hgood_part :
        env.B * (env.R2 * wGood - goodSqErr) ≤
          ((2 : ℝ) ^ s) ^ 3 *
            (second (coeffZ (LiteralUniformClassification.pure (2 ^ s) ^ 3 * goodG * Q.comp (X ^ (2 ^ s)))) (k : ℤ) /
              polyMass Fz) := by
      have h3 := three_uniform_shift_delta2 goodG Q (2 ^ s) hW_pos (k : ℤ)
      rw [hW_cast] at h3
      have hsum_env :
          ∑ r ∈ goodG.support,
            goodG.coeff r *
              (polyMass Q * env.B *
                (env.R2 - ((((k : ℤ) + 1 - (r : ℤ)) / ((2 ^ s : ℕ) : ℤ) - 1 : ℤ) - env.xi (pathCoarse m γ)) ^ 2)) ≤
          ∑ r ∈ goodG.support,
            goodG.coeff r * second (coeffZ Q) (((k : ℤ) + 1 - (r : ℤ)) / ((2 ^ s : ℕ) : ℤ) - 1) := by
        apply Finset.sum_le_sum
        intro r _
        exact mul_le_mul_of_nonneg_left
          (env.henv (pathCoarse m γ) hgood.2 hadm.2.2.2.1 _) (hG_nn r)
      have hsum_alg :
          (∑ r ∈ goodG.support,
            goodG.coeff r *
              (polyMass Q * env.B *
                (env.R2 - ((((k : ℤ) + 1 - (r : ℤ)) / ((2 ^ s : ℕ) : ℤ) - 1 : ℤ) - env.xi (pathCoarse m γ)) ^ 2))) =
          polyMass Fz * (env.B * (env.R2 * wGood - goodSqErr)) := by
        dsimp only [wGood, goodSqErr]
        rw [ite_eq_left hgood, ite_eq_left hgood]
        have h1 :
            (∑ r ∈ goodG.support,
              goodG.coeff r *
                (polyMass Q * env.B *
                  (env.R2 - ((((k : ℤ) + 1 - (r : ℤ)) / ((2 ^ s : ℕ) : ℤ) - 1 : ℤ) - env.xi (pathCoarse m γ)) ^ 2))) =
            polyMass Q * env.B * env.R2 * (∑ r ∈ goodG.support, goodG.coeff r) -
            polyMass Q * env.B *
              ∑ r ∈ goodG.support, goodG.coeff r *
                ((((k : ℤ) + 1 - (r : ℤ)) / ((2 ^ s : ℕ) : ℤ) - 1 : ℤ) - env.xi (pathCoarse m γ)) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro r _; ring
        rw [h1, sum_support_coeff_eq_polyMass]
        field_simp [ne_of_gt hF_pos]
      rw [hsum_alg, ← h3] at hsum_env
      rw [← mul_div_assoc, le_div_iff₀ hF_pos, mul_comm]
      exact hsum_env
    have hexcept_part :
        |((2 : ℝ) ^ s) ^ 3 * (second (coeffZ (tilt (2 ^ s) z ^ 3 * (goodB * Q.comp (X ^ (2 ^ s))))) (k : ℤ) /
          polyMass Fz)| ≤ badCharge := by
      have hR_nn : LiteralDeficiency.Nonneg (goodB * Q.comp (X ^ (2 ^ s))) :=
        LiteralDeficiency.nn_mul hB_nn hQ_comp_nn
      have hpay := (polynomial_payment (goodB * Q.comp (X ^ (2 ^ s))) hR_nn (2 ^ s) z hW_pos hz hz1 (k : ℤ)).1
      rw [← tilt_eq_tiltPoly (2 ^ s) z] at hpay
      have hmass_eq :
          LiteralDeficiency.mass (tilt (2 ^ s) z ^ 3 * (goodB * Q.comp (X ^ (2 ^ s)))) =
            polyMass (tilt (2 ^ s) z ^ 3 * goodB) * polyMass Q := by
        change (tilt (2 ^ s) z ^ 3 * (goodB * Q.comp (X ^ (2 ^ s)))).eval 1 = _
        simp only [polyMass, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_comp,
          Polynomial.eval_X, one_pow]
        ring
      rw [hmass_eq] at hpay
      have hy_pos : (0 : ℝ) < z ^ (2 ^ s) := pow_pos hz (2 ^ s)
      have hy3 : (3 / 8 : ℝ) ^ 3 ≤ (z ^ (2 ^ s)) ^ 3 := pow_le_pow_left₀ (by norm_num) hy 3
      have hW3_eq : ((2 : ℝ) ^ s) ^ 3 * (4 / (((2 ^ s : ℕ) : ℝ) * z ^ (2 ^ s)) ^ 3) = 4 / (z ^ (2 ^ s)) ^ 3 := by
        rw [hW_cast, mul_pow]
        field_simp [ne_of_gt hWr_pos, ne_of_gt hy_pos]
      have h4y : 4 / (z ^ (2 ^ s)) ^ 3 ≤ 4 / (3 / 8 : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy3
      have hmass_le :
          polyMass (tilt (2 ^ s) z ^ 3 * goodB) * polyMass Q ≤
            (1 / (10 : ℝ) ^ 20) * polyMass (pathFullPoly z m q s m γ) := by
        have h1 := mul_le_mul_of_nonneg_right hB_mass hQ_mass_nn
        rw [polyMass_pathFullPoly]; linarith
      have hm_nn : 0 ≤ polyMass (pathFullPoly z m q s m γ) := by
        have h1 : 0 ≤ w * polyMass Fz := mul_nonneg hw_nn hF_pos.le
        have h2 : w * polyMass Fz = polyMass (pathFullPoly z m q s m γ) := by
          dsimp only [w]
          rw [pathWeight_eq_div]
          exact div_mul_cancel₀ _ (ne_of_gt hF_pos)
        linarith
      dsimp only [badCharge]
      rw [ite_eq_left hgood, abs_mul, abs_div, abs_of_pos (pow_pos hWr_pos 3), abs_of_pos hF_pos]
      calc
        ((2 : ℝ) ^ s) ^ 3 *
            (|second (coeffZ (tilt (2 ^ s) z ^ 3 * (goodB * Q.comp (X ^ (2 ^ s))))) (k : ℤ)| / polyMass Fz)
          ≤ ((2 : ℝ) ^ s) ^ 3 * ((polyMass (tilt (2 ^ s) z ^ 3 * goodB) * polyMass Q *
              (4 / (((2 ^ s : ℕ) : ℝ) * z ^ (2 ^ s)) ^ 3)) / polyMass Fz) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpay hF_pos.le) (by positivity)
        _ = (polyMass (tilt (2 ^ s) z ^ 3 * goodB) * polyMass Q / polyMass Fz) *
              (((2 : ℝ) ^ s) ^ 3 * (4 / (((2 ^ s : ℕ) : ℝ) * z ^ (2 ^ s)) ^ 3)) := by ring
        _ = (polyMass (tilt (2 ^ s) z ^ 3 * goodB) * polyMass Q / polyMass Fz) * (4 / (z ^ (2 ^ s)) ^ 3) := by
            rw [hW3_eq]
        _ ≤ ((1 / (10 : ℝ) ^ 20) * polyMass (pathFullPoly z m q s m γ) / polyMass Fz) *
              (4 / (3 / 8 : ℝ) ^ 3) := by
            apply mul_le_mul (div_le_div_of_nonneg_right hmass_le hF_pos.le) h4y (by positivity)
            positivity
        _ = (4 / (3 / 8 : ℝ) ^ 3) * ((1 / (10 : ℝ) ^ 20) * w) := by
            dsimp only [w]; rw [pathWeight_eq_div]; ring
    have hexcept_neg := (abs_le.mp hexcept_part).1
    rw [hsec_add, add_div, mul_add]
    linarith
  · dsimp only [wGood, goodSqErr, badCharge]
    rw [ite_eq_right hgood, ite_eq_right hgood, ite_eq_right hgood]
    set τ := firstDefIndex s m γ
    have hτ_le : τ ≤ s := firstDefIndex_le s m γ
    have hpref : ∀ r < τ, 6 ≤ levelRow r m ∧ pathJ γ r ≤ levelRow r m ∧
        levelRow r m - pathJ γ r ≤ levelRow r m / 2 := by
      intro r hr
      have hrs : r < s := lt_of_lt_of_le hr hτ_le
      refine ⟨by have := levelRow_ge_512 s m r hM hrs; omega, hadm.2.1 r hrs, ?_⟩
      exact firstDefIndex_prefix_sufficient s m γ r hr
    have hdef := literal_first_deficiency (fun r => levelRow r m) (pathJ γ) τ s q z hz hz1 hτ_le hq
      hpref (pathCoarsePoly z m s m γ) hQ_comp_nn (k : ℤ)
    have hpath_eq :
        LiteralDeficiency.path (C z * X) (fun r => 2 * pathJ γ r - if r = 0 then q else 0)
          (fun r => levelRow r m - pathJ γ r) s * pathCoarsePoly z m s m γ =
        pathFullPoly z m q s m γ := by
      unfold pathFullPoly pathFinePoly pathS pathL
      rw [fine_eq_deficiency_path]
    rw [hpath_eq] at hdef
    have hcurv_abs := hdef.1
    have hzt : 3 / 8 ≤ z ^ (2 ^ τ) :=
      hy.trans (pow_index_antitone z hz.le hz1 (pow_two_mono τ s hτ_le))
    have hzt_pos : 0 < z ^ (2 ^ τ) := by linarith
    have h2τ_pos : (0 : ℝ) < (2 : ℝ) ^ τ := by positivity
    have h2split : (2 : ℝ) ^ s = (2 : ℝ) ^ τ * (2 : ℝ) ^ (s - τ) := by
      rw [← pow_add, show τ + (s - τ) = s by omega]
    have hscale :
        ((2 : ℝ) ^ s) ^ 3 * (4 / (((2 ^ τ : ℕ) : ℝ) * z ^ (2 ^ τ)) ^ 3) ≤
          (4 / (3 / 8 : ℝ) ^ 3) * (8 : ℝ) ^ (s - τ) := by
      have h8 : ((2 : ℝ) ^ (s - τ)) ^ 3 = (8 : ℝ) ^ (s - τ) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hcalc : ((2 : ℝ) ^ s) ^ 3 * (4 / (((2 ^ τ : ℕ) : ℝ) * z ^ (2 ^ τ)) ^ 3) =
          (4 / (z ^ (2 ^ τ)) ^ 3) * (8 : ℝ) ^ (s - τ) := by
        push_cast
        rw [h2split, mul_pow, mul_pow, h8]
        field_simp [ne_of_gt h2τ_pos, ne_of_gt hzt_pos]
      rw [hcalc]
      have h4z : 4 / (z ^ (2 ^ τ)) ^ 3 ≤ 4 / (3 / 8 : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hzt 3)
      exact mul_le_mul_of_nonneg_right h4z (by positivity)
    have hneg :
        -(((2 : ℝ) ^ s) ^ 3 * (polyMass (pathFullPoly z m q s m γ) *
          (4 / (((2 ^ τ : ℕ) : ℝ) * z ^ (2 ^ τ)) ^ 3) / polyMass Fz)) ≤
        ((2 : ℝ) ^ s) ^ 3 * (second (coeffZ (pathFullPoly z m q s m γ)) (k : ℤ) / polyMass Fz) := by
      have h1 := (abs_le.mp hcurv_abs).1
      have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hF_pos.le) (pow_nonneg hWr_pos.le 3)
      have hm_eq : LiteralDeficiency.mass (pathFullPoly z m q s m γ) = polyMass (pathFullPoly z m q s m γ) := rfl
      rw [hm_eq] at h2
      have hrew_neg :
          ((2 : ℝ) ^ s) ^ 3 * (-(polyMass (pathFullPoly z m q s m γ) *
            (4 / (((2 ^ τ : ℕ) : ℝ) * z ^ (2 ^ τ)) ^ 3)) / polyMass Fz) =
          -(((2 : ℝ) ^ s) ^ 3 * (polyMass (pathFullPoly z m q s m γ) *
            (4 / (((2 ^ τ : ℕ) : ℝ) * z ^ (2 ^ τ)) ^ 3) / polyMass Fz)) := by ring
      linarith
    have hcharge :
        ((2 : ℝ) ^ s) ^ 3 * (polyMass (pathFullPoly z m q s m γ) *
          (4 / (((2 ^ τ : ℕ) : ℝ) * z ^ (2 ^ τ)) ^ 3) / polyMass Fz) ≤
        if τ < s then (4 / (3 / 8 : ℝ) ^ 3) * (w * pathStopCost s m γ)
        else (4 / (3 / 8 : ℝ) ^ 3) * w := by
      have hrew :
          ((2 : ℝ) ^ s) ^ 3 * (polyMass (pathFullPoly z m q s m γ) *
            (4 / (((2 ^ τ : ℕ) : ℝ) * z ^ (2 ^ τ)) ^ 3) / polyMass Fz) =
          w * (((2 : ℝ) ^ s) ^ 3 * (4 / (((2 ^ τ : ℕ) : ℝ) * z ^ (2 ^ τ)) ^ 3)) := by
        dsimp only [w]; rw [pathWeight_eq_div]; ring
      rw [hrew]
      by_cases hlt : τ < s
      · rw [ite_eq_left hlt, pathStopCost_eq_of_lt s m γ hadm.1, ite_eq_left hlt]
        have := mul_le_mul_of_nonneg_left hscale hw_nn
        linarith
      · have heq : τ = s := by omega
        rw [ite_eq_right hlt]
        have hscale' : ((2 : ℝ) ^ s) ^ 3 * (4 / (((2 ^ τ : ℕ) : ℝ) * z ^ (2 ^ τ)) ^ 3) ≤
            4 / (3 / 8 : ℝ) ^ 3 := by
          simpa [heq] using hscale
        have := mul_le_mul_of_nonneg_left hscale' hw_nn
        linarith
    linarith

set_option maxHeartbeats 400000 in
/-- Step B & C: Bound total missing good mass `1 - ∑ wGood` and total bad curvature loss `∑ badCharge`. -/
private lemma bad_mass_and_charge_bounds (s m q c : ℕ) (hs : 1 ≤ s) (hM : 256 ≤ levelRow s m)
    (hq : q ≤ 2) (hb : if q = 0 then True else 1 ≤ m)
    (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (hy : 3 / 8 ≤ z ^ (2 ^ s))
    (goodG goodB : Fin (pathList s m m (if q = 0 then 0 else 1)).length → ℝ[X])
    (hgood_spec : ∀ idx : Fin (pathList s m m (if q = 0 then 0 else 1)).length,
      (firstDefIndex s m (pathList s m m (if q = 0 then 0 else 1))[idx] = s ∧
        levelRow s m - c ≤ pathCoarse m (pathList s m m (if q = 0 then 0 else 1))[idx]) →
      pathFinePoly z m q s (pathList s m m (if q = 0 then 0 else 1))[idx] =
        LiteralUniformClassification.pure (2 ^ s) ^ 3 * goodG idx + tilt (2 ^ s) z ^ 3 * goodB idx ∧
      polyMass (tilt (2 ^ s) z ^ 3 * goodB idx) ≤
        (1 / (10 : ℝ) ^ 20) * polyMass (pathFinePoly z m q s (pathList s m m (if q = 0 then 0 else 1))[idx])) :
    let P := pathList s m m (if q = 0 then 0 else 1)
    let Fz := tiltedPoly (sourceFamily m q) z
    let isGood : Fin P.length → Prop := fun idx =>
      firstDefIndex s m P[idx] = s ∧ levelRow s m - c ≤ pathCoarse m P[idx]
    let w : Fin P.length → ℝ := fun idx => pathWeight z m q s m P[idx]
    let wGood : Fin P.length → ℝ := fun idx =>
      if isGood idx then
        (polyMass (goodG idx) * polyMass (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s)))) /
          polyMass Fz
      else 0
    let badCharge : Fin P.length → ℝ := fun idx =>
      if isGood idx then (4 / (3 / 8 : ℝ) ^ 3) * ((1 / (10 : ℝ) ^ 20) * w idx)
      else if firstDefIndex s m P[idx] < s then (4 / (3 / 8 : ℝ) ^ 3) * (w idx * pathStopCost s m P[idx])
      else (4 / (3 / 8 : ℝ) ^ 3) * w idx
    1 - (∑ idx : Fin P.length, wGood idx) ≤
      63 * (4 / 9 : ℝ) ^ (2*c+1) + 16 * 63 * (4 / 9 : ℝ) ^ 257 + 1 / (10 : ℝ) ^ 20 ∧
    (∑ idx : Fin P.length, badCharge idx) ≤
      (4 / (3 / 8 : ℝ) ^ 3) *
        (63 * (4 / 9 : ℝ) ^ (2*c+1) + 16 * 63 * (4 / 9 : ℝ) ^ 257 + 1 / (10 : ℝ) ^ 20) := by
  classical
  intro P Fz isGood w wGood badCharge
  have hW_pos : 0 < 2 ^ s := by positivity
  have hba : (if q = 0 then 0 else 1) ≤ m := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · simp [hq0] at hb ⊢; exact hb
  have hF_pos : 0 < polyMass Fz := polyMass_prefixFamily_pos m m q le_rfl hq hb z hz.le
  have hw_nn : ∀ idx : Fin P.length, 0 ≤ w idx := fun idx =>
    pathWeight_nonneg z hz.le m q s m le_rfl hq hb P[idx]
  have hw_sum : (∑ idx : Fin P.length, w idx) = 1 := by
    rw [← list_map_sum_eq_fin_sum P (pathWeight z m q s m),
      pathWeight_sum_eq_one s m m q hs le_rfl hq hb z hz.le]
  have hcut := actual_adaptive_cutoff_fail_prob s m q c hs hq hb z hz hz1 hy
  have hfc := actual_first_deficiency_cost s m q hs hM hq hb z hz hz1 hy
  constructor
  · have hdiff : 1 - (∑ idx : Fin P.length, wGood idx) = ∑ idx : Fin P.length, (w idx - wGood idx) := by
      rw [Finset.sum_sub_distrib, hw_sum]
    rw [hdiff]
    have hpt :
        ∀ idx : Fin P.length,
          w idx - wGood idx ≤
            (if pathCoarse m P[idx] < levelRow s m - c then w idx else 0) +
            w idx * pathStopCost s m P[idx] +
            (1 / (10 : ℝ) ^ 20) * w idx := by
      intro idx
      have hw0 := hw_nn idx
      have hsc0 := pathStopCost_nonneg s m P[idx]
      have hmem : P[idx] ∈ P := List.getElem_mem idx.isLt
      have hadm := mem_pathList_admissible s m m (if q = 0 then 0 else 1) hba le_rfl hmem
      have hcut_nn : 0 ≤ if pathCoarse m P[idx] < levelRow s m - c then w idx else 0 := by
        by_cases hc : pathCoarse m P[idx] < levelRow s m - c
        · rw [ite_eq_left hc]; exact hw0
        · rw [ite_eq_right hc]
      by_cases hgood : isGood idx
      · obtain ⟨hsplit, hB_mass⟩ := hgood_spec idx hgood
        have hQ_mass_nn : 0 ≤ polyMass (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s))) := by
          rw [polyMass_tiltedPoly]
          exact mass_nonnegative (z ^ (2 ^ s)) (pow_nonneg hz.le _) _ (prefixNumerator_nonnegative _ _)
        have hpm : polyMass (pathFinePoly z m q s P[idx]) =
            polyMass (goodG idx) + polyMass (tilt (2 ^ s) z ^ 3 * goodB idx) := by
          rw [hsplit]
          have hp1 : (LiteralUniformClassification.pure (2 ^ s)).eval 1 = 1 :=
            LiteralUniformClassification.mass_pure (2 ^ s) hW_pos
          simp only [polyMass, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            hp1, one_pow, one_mul]
        have hfull_m := polyMass_pathFullPoly z m q s m P[idx]
        have hdiff_g : w idx - wGood idx ≤ (1 / (10 : ℝ) ^ 20) * w idx := by
          dsimp only [wGood]
          rw [ite_eq_left hgood]
          have heq : w idx - polyMass (goodG idx) *
              polyMass (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s))) / polyMass Fz =
              polyMass (tilt (2 ^ s) z ^ 3 * goodB idx) *
              polyMass (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s))) / polyMass Fz := by
            dsimp only [w]; rw [pathWeight_eq_div, hfull_m, hpm]; ring
          rw [heq]
          have h1 := mul_le_mul_of_nonneg_right hB_mass hQ_mass_nn
          have h2 := div_le_div_of_nonneg_right h1 hF_pos.le
          have h3 : (1 / (10 : ℝ) ^ 20) * polyMass (pathFinePoly z m q s P[idx]) *
              polyMass (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s))) / polyMass Fz =
              (1 / (10 : ℝ) ^ 20) * w idx := by
            dsimp only [w]; rw [pathWeight_eq_div, hfull_m]; ring
          linarith only [h2, h3]
        nlinarith only [hdiff_g, hcut_nn, hw0, hsc0]
      · dsimp only [wGood]
        rw [ite_eq_right hgood, sub_zero]
        by_cases hlt : firstDefIndex s m P[idx] < s
        · have hsc_ge : 1 ≤ pathStopCost s m P[idx] := by
            rw [pathStopCost_eq_of_lt s m P[idx] hadm.1, ite_eq_left hlt]
            exact one_le_pow₀ (by norm_num)
          nlinarith only [hw0, hsc_ge, hcut_nn]
        · have hfeq : firstDefIndex s m P[idx] = s := by
            have := firstDefIndex_le s m P[idx]; omega
          have hcut' : pathCoarse m P[idx] < levelRow s m - c := by
            by_contra hc; exact hgood ⟨hfeq, by omega⟩
          rw [ite_eq_left hcut']
          nlinarith only [hw0, hsc0]
    calc
      (∑ idx : Fin P.length, (w idx - wGood idx))
        ≤ (∑ idx : Fin P.length, if pathCoarse m P[idx] < levelRow s m - c then w idx else 0) +
          (∑ idx : Fin P.length, w idx * pathStopCost s m P[idx]) +
          (1 / (10 : ℝ) ^ 20) * (∑ idx : Fin P.length, w idx) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum (fun idx _ => hpt idx)
      _ ≤ 63 * (4 / 9 : ℝ) ^ (2*c+1) + 16 * 63 * (4 / 9 : ℝ) ^ 257 + 1 / (10 : ℝ) ^ 20 := by
            rw [hw_sum, mul_one]
            exact add_le_add (add_le_add hcut hfc) le_rfl
  · have hpt :
        ∀ idx : Fin P.length,
          badCharge idx ≤
            (4 / (3 / 8 : ℝ) ^ 3) *
              ((if pathCoarse m P[idx] < levelRow s m - c then w idx else 0) +
                w idx * pathStopCost s m P[idx] +
                (1 / (10 : ℝ) ^ 20) * w idx) := by
      intro idx
      have hw0 := hw_nn idx
      have hsc0 := pathStopCost_nonneg s m P[idx]
      have hcut_nn : 0 ≤ if pathCoarse m P[idx] < levelRow s m - c then w idx else 0 := by
        by_cases hc : pathCoarse m P[idx] < levelRow s m - c
        · rw [ite_eq_left hc]; exact hw0
        · rw [ite_eq_right hc]
      dsimp only [badCharge]
      by_cases hgood : isGood idx
      · rw [ite_eq_left hgood]
        apply mul_le_mul_of_nonneg_left _ (by norm_num); nlinarith only [hw0, hsc0, hcut_nn]
      · rw [ite_eq_right hgood]
        by_cases hlt : firstDefIndex s m P[idx] < s
        · rw [ite_eq_left hlt]
          apply mul_le_mul_of_nonneg_left _ (by norm_num); nlinarith only [hw0, hsc0, hcut_nn]
        · rw [ite_eq_right hlt]
          have hfeq : firstDefIndex s m P[idx] = s := by
            have := firstDefIndex_le s m P[idx]; omega
          have hcut' : pathCoarse m P[idx] < levelRow s m - c := by
            by_contra hc; exact hgood ⟨hfeq, by omega⟩
          rw [ite_eq_left hcut']
          apply mul_le_mul_of_nonneg_left _ (by norm_num); nlinarith only [hw0, hsc0]
    calc
      (∑ idx : Fin P.length, badCharge idx)
        ≤ (4 / (3 / 8 : ℝ) ^ 3) *
            ((∑ idx : Fin P.length, if pathCoarse m P[idx] < levelRow s m - c then w idx else 0) +
              (∑ idx : Fin P.length, w idx * pathStopCost s m P[idx]) +
              (1 / (10 : ℝ) ^ 20) * (∑ idx : Fin P.length, w idx)) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
            apply Finset.sum_le_sum
            intro idx _
            have := hpt idx
            linarith
      _ ≤ _ := by
            rw [hw_sum, mul_one]
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact add_le_add (add_le_add hcut hfc) le_rfl

set_option maxHeartbeats 1200000 in
/-- Step D (part 1): Unrounded shifted quadratic moment bound `≤ (sqrt Snew + h)^2`. -/
private lemma good_unrounded_sq_err_bound (s m q : ℕ) (hs : 1 ≤ s)
    (hq : q ≤ 2) (hb : if q = 0 then True else 1 ≤ m)
    (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (hy : 3 / 8 ≤ z ^ (2 ^ s))
    (env : AdaptiveEnvelope (levelRow s m) (z ^ (2 ^ s)))
    (k : ℕ)
    (hwin : |(k : ℝ) - (refFineMean m s z + (2 : ℝ) ^ s * (env.xi (levelRow s m) - env.gamma))| ≤
      (2 : ℝ) ^ s * env.h)
    (goodG : Fin (pathList s m m (if q = 0 then 0 else 1)).length → ℝ[X])
    (hsq_spec : ∀ idx : Fin (pathList s m m (if q = 0 then 0 else 1)).length,
      (firstDefIndex s m (pathList s m m (if q = 0 then 0 else 1))[idx] = s ∧
        levelRow s m - env.cutoff ≤ pathCoarse m (pathList s m m (if q = 0 then 0 else 1))[idx]) →
      ∀ x : ℝ, squareMoment (goodG idx) (x - 3 * (2 : ℝ) ^ s / 2 + 3 / 2) ≤
        polyMass (pathFinePoly z m q s (pathList s m m (if q = 0 then 0 else 1))[idx]) *
          (fineVariance z (pathS (pathList s m m (if q = 0 then 0 else 1))[idx] q)
            (pathL m (pathList s m m (if q = 0 then 0 else 1))[idx]) s +
            (fineMean z (pathS (pathList s m m (if q = 0 then 0 else 1))[idx] q)
              (pathL m (pathList s m m (if q = 0 then 0 else 1))[idx]) s - x) ^ 2)) :
    let P := pathList s m m (if q = 0 then 0 else 1)
    let Fz := tiltedPoly (sourceFamily m q) z
    let Wr : ℝ := (2 : ℝ) ^ s
    let isGood : Fin P.length → Prop := fun idx =>
      firstDefIndex s m P[idx] = s ∧ levelRow s m - env.cutoff ≤ pathCoarse m P[idx]
    let U := max (0 : ℝ) (env.Dplus + 1 / 2 - env.gamma)
    let Snew := ((levelRow s m : ℝ) + 1) / 2 + 1 + (env.Dminus + env.gamma) ^ 2 + (5 / 2 + U) ^ 2
    (∑ idx : Fin P.length,
      if isGood idx then
        (polyMass (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s))) / polyMass Fz) *
          ∑ r ∈ (goodG idx).support,
            (goodG idx).coeff r *
              (((k : ℝ) - (r : ℝ) - 3 * (Wr - 1) / 2) / Wr - env.xi (pathCoarse m P[idx])) ^ 2
      else 0) ≤ (Real.sqrt Snew + env.h) ^ 2 := by
  classical
  intro P Fz Wr isGood U Snew
  set A := Real.sqrt Snew
  have hWr_pos : 0 < Wr := by positivity
  have hSnew_pos : 0 < Snew := by dsimp [Snew]; positivity
  have hA_pos : 0 < A := Real.sqrt_pos.mpr hSnew_pos
  have hA_sq : A ^ 2 = Snew := Real.sq_sqrt hSnew_pos.le
  have hba : (if q = 0 then 0 else 1) ≤ m := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · simp [hq0] at hb ⊢; exact hb
  have hF_pos : 0 < polyMass Fz := polyMass_prefixFamily_pos m m q le_rfl hq hb z hz.le
  let w : Fin P.length → ℝ := fun idx => pathWeight z m q s m P[idx]
  have hw_nn : ∀ idx : Fin P.length, 0 ≤ w idx := fun idx =>
    pathWeight_nonneg z hz.le m q s m le_rfl hq hb P[idx]
  have hw_sum : (∑ idx : Fin P.length, w idx) = 1 := by
    rw [← list_map_sum_eq_fin_sum P (pathWeight z m q s m),
      pathWeight_sum_eq_one s m m q hs le_rfl hq hb z hz.le]
  set shift : ℝ := (refFineMean m s z + Wr * (env.xi (levelRow s m) - env.gamma) - (k : ℝ)) / Wr
  have hshift : -env.h ≤ shift ∧ shift ≤ env.h := by
    have habs : |shift| ≤ env.h := by
      dsimp [shift]
      rw [abs_div, abs_of_pos hWr_pos, div_le_iff₀ hWr_pos, abs_sub_comm]
      linarith
    exact abs_le.mp habs
  have hper_path :
      ∀ idx : Fin P.length,
        (if isGood idx then
          (polyMass (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s))) / polyMass Fz) *
            ∑ r ∈ (goodG idx).support,
              (goodG idx).coeff r *
                (((k : ℝ) - (r : ℝ) - 3 * (Wr - 1) / 2) / Wr - env.xi (pathCoarse m P[idx])) ^ 2
        else 0) ≤
        w idx * (fineVarScaled m q s z P[idx] +
          (if isGood idx then
            (-(fineDeficit m q s z P[idx] + (env.xi (levelRow s m) - env.xi (pathCoarse m P[idx])) - env.gamma) + shift) ^ 2
          else 0)) := by
    intro idx
    by_cases hgood : isGood idx
    · rw [ite_eq_left hgood, ite_eq_left hgood]
      set Q := tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s))
      have hQ_mass_nn : 0 ≤ polyMass Q := by
        rw [polyMass_tiltedPoly]
        exact mass_nonnegative (z ^ (2 ^ s)) (pow_nonneg hz.le _) _ (prefixNumerator_nonnegative _ _)
      set x : ℝ := (k : ℝ) - Wr * env.xi (pathCoarse m P[idx])
      have hsq_x := hsq_spec idx hgood x
      have hsum_eq :
          (∑ r ∈ (goodG idx).support,
            (goodG idx).coeff r *
              (((k : ℝ) - (r : ℝ) - 3 * (Wr - 1) / 2) / Wr - env.xi (pathCoarse m P[idx])) ^ 2) =
          squareMoment (goodG idx) (x - 3 * Wr / 2 + 3 / 2) / Wr ^ 2 := by
        rw [square_coeff, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro r _
        dsimp [x]
        field_simp [ne_of_gt hWr_pos]
        ring
      rw [hsum_eq]
      have hdiff_eq :
          (fineMean z (pathS P[idx] q) (pathL m P[idx]) s - x) / Wr =
            -(fineDeficit m q s z P[idx] + (env.xi (levelRow s m) - env.xi (pathCoarse m P[idx])) - env.gamma) + shift := by
        dsimp [x, fineDeficit, shift, Wr]
        field_simp [ne_of_gt hWr_pos]
        ring
      have hdiv_sq :
          (fineVariance z (pathS P[idx] q) (pathL m P[idx]) s +
            (fineMean z (pathS P[idx] q) (pathL m P[idx]) s - x) ^ 2) / Wr ^ 2 =
          fineVarScaled m q s z P[idx] +
            (-(fineDeficit m q s z P[idx] + (env.xi (levelRow s m) - env.xi (pathCoarse m P[idx])) - env.gamma) + shift) ^ 2 := by
        unfold fineVarScaled
        rw [add_div, ← div_pow, hdiff_eq]
      have hw_eq : w idx = polyMass (pathFinePoly z m q s P[idx]) * polyMass Q / polyMass Fz := by
        dsimp only [w, Q]
        rw [pathWeight_eq_div, polyMass_pathFullPoly]
      have hstep1 :
          (polyMass Q / polyMass Fz) * (squareMoment (goodG idx) (x - 3 * Wr / 2 + 3 / 2) / Wr ^ 2) ≤
          (polyMass Q / polyMass Fz) *
            ((polyMass (pathFinePoly z m q s P[idx]) *
              (fineVariance z (pathS P[idx] q) (pathL m P[idx]) s +
                (fineMean z (pathS P[idx] q) (pathL m P[idx]) s - x) ^ 2)) / Wr ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq_x (sq_nonneg Wr))
          (div_nonneg hQ_mass_nn hF_pos.le)
      have hstep2 :
          (polyMass Q / polyMass Fz) *
            ((polyMass (pathFinePoly z m q s P[idx]) *
              (fineVariance z (pathS P[idx] q) (pathL m P[idx]) s +
                (fineMean z (pathS P[idx] q) (pathL m P[idx]) s - x) ^ 2)) / Wr ^ 2) =
          w idx * ((fineVariance z (pathS P[idx] q) (pathL m P[idx]) s +
            (fineMean z (pathS P[idx] q) (pathL m P[idx]) s - x) ^ 2) / Wr ^ 2) := by
        rw [hw_eq]; ring
      rw [hstep2, hdiv_sq] at hstep1
      exact hstep1
    · rw [ite_eq_right hgood, ite_eq_right hgood, add_zero]
      exact mul_nonneg (hw_nn idx) (fineVarScaled_nonneg m q s z hz.le P[idx])
  let off : Fin P.length → ℝ := fun idx =>
    if isGood idx then env.xi (levelRow s m) - env.xi (pathCoarse m P[idx]) else 0
  have hoff_bounds :
      ∀ idx ∈ (Finset.univ : Finset (Fin P.length)),
        0 ≤ fineDeficit m q s z P[idx] ∧
        -env.Dminus ≤ off idx ∧
        off idx ≤ (pathL m P[idx] (s - 1) : ℝ) / 2 + env.Dplus + 1 / 2 := by
    intro idx _
    have hmem : P[idx] ∈ P := List.getElem_mem idx.isLt
    have hadm := mem_pathList_admissible s m m (if q = 0 then 0 else 1) hba le_rfl hmem
    have hqj : q = 0 ∨ 1 ≤ pathJ P[idx] 0 := by
      by_cases hq0 : q = 0
      · left; exact hq0
      · right; simpa [hq0] using hadm.2.2.1 hs
    refine ⟨fineDeficit_nonneg m q s hs hq z hz hz1 hy P[idx] hadm.2.1 hqj, ?_, ?_⟩
    · dsimp only [off]
      by_cases hgood : isGood idx
      · rw [ite_eq_left hgood]; exact (env.hxi (pathCoarse m P[idx]) hgood.2 hadm.2.2.2.1).1
      · rw [ite_eq_right hgood]; linarith [env.hDm]
    · dsimp only [off]
      by_cases hgood : isGood idx
      · rw [ite_eq_left hgood]
        have h1 := (env.hxi (pathCoarse m P[idx]) hgood.2 hadm.2.2.2.1).2
        have h2 := coarse_loss_le_half_last_lag s m m (if q = 0 then 0 else 1) hs hba le_rfl hmem
        linarith only [h1, h2]
      · rw [ite_eq_right hgood]
        have := env.hDp
        positivity
  have hcoarse_pay :=
    coarse_offset_payment Finset.univ w
      (fun idx => fineDeficit m q s z P[idx])
      (fun idx => (pathL m P[idx] (s - 1) : ℝ))
      off
      (fun idx => fineVarScaled m q s z P[idx])
      env.Dminus env.Dplus env.gamma (((levelRow s m : ℝ) + 1) / 2 + 1)
      (fun idx _ => hw_nn idx) (le_of_eq hw_sum)
      (fun idx hi => (hoff_bounds idx hi).1)
      (fun idx _ => Nat.cast_nonneg _)
      env.hDm env.hgamma
      (fun idx hi => (hoff_bounds idx hi).2.1)
      (fun idx hi => (hoff_bounds idx hi).2.2)
      (actual_fine_deficit_sq_le_one s m q hs hq hb z hz hz1 hy)
      (actual_lag_sq_le_nine s (s - 1) m q (by omega) hq hb z hz hz1 hy)
      (actual_fine_variance_le s m q hs hq hb z hz hz1 hy)
  let Xv : Fin P.length → ℝ := fun idx =>
    Real.sqrt (fineVarScaled m q s z P[idx] + (fineDeficit m q s z P[idx] + off idx - env.gamma) ^ 2)
  have hX_sq : wavg Finset.univ w (fun idx => (Xv idx) ^ 2) ≤ A ^ 2 := by
    rw [hA_sq]
    have hcongr : wavg Finset.univ w (fun idx => (Xv idx) ^ 2) =
        wavg Finset.univ w (fun idx => fineVarScaled m q s z P[idx] +
          (fineDeficit m q s z P[idx] + off idx - env.gamma) ^ 2) := by
      apply avg_congr
      intro idx _
      exact Real.sq_sqrt (add_nonneg (fineVarScaled_nonneg m q s z hz.le P[idx]) (sq_nonneg _))
    rw [hcongr]
    exact hcoarse_pay
  have hpt_sq :
      ∀ idx ∈ (Finset.univ : Finset (Fin P.length)),
        fineVarScaled m q s z P[idx] +
          (if isGood idx then
            (-(fineDeficit m q s z P[idx] + (env.xi (levelRow s m) - env.xi (pathCoarse m P[idx])) - env.gamma) + shift) ^ 2
          else 0) ≤ (Xv idx + |shift|) ^ 2 := by
    intro idx _
    have hV_nn := fineVarScaled_nonneg m q s z hz.le P[idx]
    have hX_nn : 0 ≤ Xv idx := Real.sqrt_nonneg _
    have hX2 : (Xv idx) ^ 2 = fineVarScaled m q s z P[idx] +
        (fineDeficit m q s z P[idx] + off idx - env.gamma) ^ 2 :=
      Real.sq_sqrt (add_nonneg hV_nn (sq_nonneg _))
    by_cases hgood : isGood idx
    · rw [ite_eq_left hgood]
      have hoff_eq : off idx = env.xi (levelRow s m) - env.xi (pathCoarse m P[idx]) := by
        dsimp only [off]; rw [ite_eq_left hgood]
      rw [← hoff_eq]
      set Y := fineDeficit m q s z P[idx] + off idx - env.gamma
      have hYX : |Y| ≤ Xv idx := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith)
      have hcross : -2 * Y * shift ≤ 2 * Xv idx * |shift| := by
        have h1 : -(Y * shift) ≤ |Y| * |shift| := by
          calc -(Y * shift) ≤ |Y * shift| := neg_le_abs _
            _ = |Y| * |shift| := abs_mul _ _
        have h2 : |Y| * |shift| ≤ Xv idx * |shift| :=
          mul_le_mul_of_nonneg_right hYX (abs_nonneg _)
        linarith
      have habs_sq : |shift| ^ 2 = shift ^ 2 := sq_abs shift
      nlinarith
    · rw [ite_eq_right hgood, add_zero]
      nlinarith [sq_nonneg (fineDeficit m q s z P[idx] + off idx - env.gamma),
        mul_nonneg hX_nn (abs_nonneg shift), sq_nonneg |shift|]
  have hmono := avg_mono Finset.univ w _ (fun idx => (Xv idx + |shift|) ^ 2)
    (fun idx _ => hw_nn idx) hpt_sq
  have hsh2 : wavg Finset.univ w (fun _ => |shift| ^ 2) ≤ env.h ^ 2 := by
    rw [avg_const, hw_sum, one_mul, sq_abs]
    nlinarith [hshift.1, hshift.2]
  have hmink := square_add_le Finset.univ w Xv (fun _ => |shift|) A env.h
    (fun idx _ => hw_nn idx) hA_pos (by linarith [env.hh]) hX_sq hsh2
  exact (Finset.sum_le_sum (fun idx _ => hper_path idx)).trans (hmono.trans hmink)

set_option maxHeartbeats 400000 in
/-- Step D (part 2): Add rounding error `|err| ≤ 1/2` to obtain `∑ goodSqErr ≤ env.R2 - 9`. -/
private lemma good_sq_err_bound (s m q : ℕ) (hs : 1 ≤ s)
    (hq : q ≤ 2) (hb : if q = 0 then True else 1 ≤ m)
    (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (hy : 3 / 8 ≤ z ^ (2 ^ s))
    (env : AdaptiveEnvelope (levelRow s m) (z ^ (2 ^ s)))
    (k : ℕ)
    (hwin : |(k : ℝ) - (refFineMean m s z + (2 : ℝ) ^ s * (env.xi (levelRow s m) - env.gamma))| ≤
      (2 : ℝ) ^ s * env.h)
    (goodG goodB : Fin (pathList s m m (if q = 0 then 0 else 1)).length → ℝ[X])
    (hgood_spec : ∀ idx : Fin (pathList s m m (if q = 0 then 0 else 1)).length,
      (firstDefIndex s m (pathList s m m (if q = 0 then 0 else 1))[idx] = s ∧
        levelRow s m - env.cutoff ≤ pathCoarse m (pathList s m m (if q = 0 then 0 else 1))[idx]) →
      LiteralUniformClassification.Nonneg (goodG idx) ∧
      LiteralUniformClassification.Nonneg (goodB idx) ∧
      pathFinePoly z m q s (pathList s m m (if q = 0 then 0 else 1))[idx] =
        LiteralUniformClassification.pure (2 ^ s) ^ 3 * goodG idx + tilt (2 ^ s) z ^ 3 * goodB idx ∧
      ∀ x : ℝ, squareMoment (goodG idx) (x - 3 * (2 : ℝ) ^ s / 2 + 3 / 2) ≤
        polyMass (pathFinePoly z m q s (pathList s m m (if q = 0 then 0 else 1))[idx]) *
          (fineVariance z (pathS (pathList s m m (if q = 0 then 0 else 1))[idx] q)
            (pathL m (pathList s m m (if q = 0 then 0 else 1))[idx]) s +
            (fineMean z (pathS (pathList s m m (if q = 0 then 0 else 1))[idx] q)
              (pathL m (pathList s m m (if q = 0 then 0 else 1))[idx]) s - x) ^ 2)) :
    let P := pathList s m m (if q = 0 then 0 else 1)
    let Fz := tiltedPoly (sourceFamily m q) z
    let isGood : Fin P.length → Prop := fun idx =>
      firstDefIndex s m P[idx] = s ∧ levelRow s m - env.cutoff ≤ pathCoarse m P[idx]
    (∑ idx : Fin P.length,
      if isGood idx then
        (polyMass (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s))) / polyMass Fz) *
          ∑ r ∈ (goodG idx).support,
            (goodG idx).coeff r *
              ((((k : ℤ) + 1 - (r : ℤ)) / ((2 ^ s : ℕ) : ℤ) - 1 : ℤ) - env.xi (pathCoarse m P[idx])) ^ 2
      else 0) ≤ env.R2 - 9 := by
  classical
  intro P Fz isGood
  have hW_pos : 0 < 2 ^ s := by positivity
  have hW_cast : ((2 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ s := by push_cast; rfl
  have hF_pos : 0 < polyMass Fz := polyMass_prefixFamily_pos m m q le_rfl hq hb z hz.le
  let Wr : ℝ := (2 : ℝ) ^ s
  set U := max (0 : ℝ) (env.Dplus + 1 / 2 - env.gamma)
  set Snew := ((levelRow s m : ℝ) + 1) / 2 + 1 + (env.Dminus + env.gamma) ^ 2 + (5 / 2 + U) ^ 2
  set A := Real.sqrt Snew
  set Ah : ℝ := A + env.h
  have hSnew_pos : 0 < Snew := by dsimp [Snew]; positivity
  have hA_pos : 0 < A := Real.sqrt_pos.mpr hSnew_pos
  have hAh_pos : 0 < Ah := by dsimp [Ah]; linarith [env.hh]
  let w : Fin P.length → ℝ := fun idx => pathWeight z m q s m P[idx]
  have hw_nn : ∀ idx : Fin P.length, 0 ≤ w idx := fun idx =>
    pathWeight_nonneg z hz.le m q s m le_rfl hq hb P[idx]
  have hw_sum : (∑ idx : Fin P.length, w idx) = 1 := by
    rw [← list_map_sum_eq_fin_sum P (pathWeight z m q s m),
      pathWeight_sum_eq_one s m m q hs le_rfl hq hb z hz.le]
  let wGood : Fin P.length → ℝ := fun idx =>
    if isGood idx then
      (polyMass (goodG idx) * polyMass (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s)))) /
        polyMass Fz
    else 0
  have hunrounded := good_unrounded_sq_err_bound s m q hs hq hb z hz hz1 hy env k hwin goodG
    (fun idx h => (hgood_spec idx h).2.2.2)
  have hpt_round :
      ∀ idx : Fin P.length,
        (if isGood idx then
          (polyMass (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s))) / polyMass Fz) *
            ∑ r ∈ (goodG idx).support,
              (goodG idx).coeff r *
                ((((k : ℤ) + 1 - (r : ℤ)) / ((2 ^ s : ℕ) : ℤ) - 1 : ℤ) - env.xi (pathCoarse m P[idx])) ^ 2
        else 0) ≤
          ((Ah + 1 / 2) / Ah) *
            (if isGood idx then
              (polyMass (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s))) / polyMass Fz) *
                ∑ r ∈ (goodG idx).support,
                  (goodG idx).coeff r *
                    (((k : ℝ) - (r : ℝ) - 3 * (Wr - 1) / 2) / Wr - env.xi (pathCoarse m P[idx])) ^ 2
            else 0) +
          ((Ah + 1 / 2) / (1 / 2)) * (wGood idx * (1 / 2) ^ 2) := by
    intro idx
    by_cases hgood : isGood idx
    · obtain ⟨hG_nn, _, _, _⟩ := hgood_spec idx hgood
      set Q := tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s))
      have hQ_mass_nn : 0 ≤ polyMass Q := by
        rw [polyMass_tiltedPoly]
        exact mass_nonnegative (z ^ (2 ^ s)) (pow_nonneg hz.le _) _ (prefixNumerator_nonnegative _ _)
      dsimp only [wGood]
      rw [ite_eq_left hgood, ite_eq_left hgood, ite_eq_left hgood]
      have hterm_r :
          ∀ r ∈ (goodG idx).support,
            (goodG idx).coeff r *
              ((((k : ℤ) + 1 - (r : ℤ)) / ((2 ^ s : ℕ) : ℤ) - 1 : ℤ) - env.xi (pathCoarse m P[idx])) ^ 2 ≤
            (goodG idx).coeff r *
              (((Ah + 1 / 2) / Ah) *
                (((k : ℝ) - (r : ℝ) - 3 * (Wr - 1) / 2) / Wr - env.xi (pathCoarse m P[idx])) ^ 2 +
                ((Ah + 1 / 2) / (1 / 2)) * (1 / 2) ^ 2) := by
        intro r _
        apply mul_le_mul_of_nonneg_left _ (hG_nn r)
        set u : ℝ := ((k : ℝ) - (r : ℝ) - 3 * (Wr - 1) / 2) / Wr - env.xi (pathCoarse m P[idx])
        set j : ℤ := ((k : ℤ) + 1 - (r : ℤ)) / ((2 ^ s : ℕ) : ℤ) - 1
        set e : ℝ := ((k : ℝ) - (r : ℝ) - 3 * (Wr - 1) / 2) / Wr - (j : ℝ)
        have he := rounding_error_bound (2 ^ s) hW_pos (k : ℤ) r
        rw [hW_cast] at he
        simp only [Int.cast_natCast] at he
        have he2 : e ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith only [he.1, he.2]
        have hident : (j : ℝ) - env.xi (pathCoarse m P[idx]) = u - e := by dsimp [u, e]; ring
        rw [hident]
        have hcs : (u - e) ^ 2 ≤ ((Ah + 1 / 2) / Ah) * u ^ 2 + ((Ah + 1 / 2) / (1 / 2)) * e ^ 2 := by
          have hsq : 0 ≤ (1 / 2 * u + Ah * e) ^ 2 / (Ah * (1 / 2)) :=
            div_nonneg (sq_nonneg _) (by positivity)
          have hdiff :
              ((Ah + 1 / 2) / Ah) * u ^ 2 + ((Ah + 1 / 2) / (1 / 2)) * e ^ 2 - (u - e) ^ 2 =
                (1 / 2 * u + Ah * e) ^ 2 / (Ah * (1 / 2)) := by
            field_simp [ne_of_gt hAh_pos]; ring
          linarith only [hsq, hdiff]
        have hscale_e : ((Ah + 1 / 2) / (1 / 2)) * e ^ 2 ≤ ((Ah + 1 / 2) / (1 / 2)) * (1 / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left he2 (by positivity)
        linarith only [hcs, hscale_e]
      have hsum_r := Finset.sum_le_sum hterm_r
      have hsum_rhs :
          (∑ r ∈ (goodG idx).support,
            (goodG idx).coeff r *
              (((Ah + 1 / 2) / Ah) *
                (((k : ℝ) - (r : ℝ) - 3 * (Wr - 1) / 2) / Wr - env.xi (pathCoarse m P[idx])) ^ 2 +
                ((Ah + 1 / 2) / (1 / 2)) * (1 / 2) ^ 2)) =
          ((Ah + 1 / 2) / Ah) *
            (∑ r ∈ (goodG idx).support, (goodG idx).coeff r *
              (((k : ℝ) - (r : ℝ) - 3 * (Wr - 1) / 2) / Wr - env.xi (pathCoarse m P[idx])) ^ 2) +
          ((Ah + 1 / 2) / (1 / 2)) * (polyMass (goodG idx) * (1 / 2) ^ 2) := by
        rw [← sum_support_coeff_eq_polyMass, Finset.mul_sum, Finset.sum_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _; ring
      rw [hsum_rhs] at hsum_r
      have hmul := mul_le_mul_of_nonneg_left hsum_r (div_nonneg hQ_mass_nn hF_pos.le)
      have halg : (polyMass Q / polyMass Fz) *
          (((Ah + 1 / 2) / Ah) *
            (∑ r ∈ (goodG idx).support, (goodG idx).coeff r *
              (((k : ℝ) - (r : ℝ) - 3 * (Wr - 1) / 2) / Wr - env.xi (pathCoarse m P[idx])) ^ 2) +
            ((Ah + 1 / 2) / (1 / 2)) * (polyMass (goodG idx) * (1 / 2) ^ 2)) =
          ((Ah + 1 / 2) / Ah) *
            ((polyMass Q / polyMass Fz) *
              ∑ r ∈ (goodG idx).support, (goodG idx).coeff r *
                (((k : ℝ) - (r : ℝ) - 3 * (Wr - 1) / 2) / Wr - env.xi (pathCoarse m P[idx])) ^ 2) +
          ((Ah + 1 / 2) / (1 / 2)) *
            (polyMass (goodG idx) * polyMass Q / polyMass Fz * (1 / 2) ^ 2) := by ring
      rw [halg] at hmul
      exact hmul
    · dsimp only [wGood]
      rw [ite_eq_right hgood, ite_eq_right hgood, ite_eq_right hgood]
      norm_num
  have hgood_sum_le : (∑ idx : Fin P.length, wGood idx) ≤ 1 := by
    rw [← hw_sum]
    apply Finset.sum_le_sum
    intro idx _
    by_cases hgood : isGood idx
    · obtain ⟨_, hB_nn, hsplit, _⟩ := hgood_spec idx hgood
      set Q := tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s))
      have hQ_mass_nn : 0 ≤ polyMass Q := by
        rw [polyMass_tiltedPoly]
        exact mass_nonnegative (z ^ (2 ^ s)) (pow_nonneg hz.le _) _ (prefixNumerator_nonnegative _ _)
      dsimp only [wGood]
      rw [ite_eq_left hgood]
      have hpm : polyMass (pathFinePoly z m q s P[idx]) =
          polyMass (goodG idx) + polyMass (tilt (2 ^ s) z ^ 3 * goodB idx) := by
        rw [hsplit]
        have hp1 : (LiteralUniformClassification.pure (2 ^ s)).eval 1 = 1 :=
          LiteralUniformClassification.mass_pure (2 ^ s) hW_pos
        simp only [polyMass, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          hp1, one_pow, one_mul]
      have hB_m_nn : 0 ≤ polyMass (tilt (2 ^ s) z ^ 3 * goodB idx) := by
        have ht_m : (tilt (2 ^ s) z).eval 1 = 1 := by
          rw [tilt_eq_tiltPoly]; exact mass_tiltPoly (2 ^ s) z hW_pos hz hz1
        have hB_m : 0 ≤ polyMass (goodB idx) := by
          unfold polyMass
          rw [Polynomial.eval_eq_sum_range]
          exact Finset.sum_nonneg fun i _ => mul_nonneg (hB_nn i) (by norm_num)
        simp only [polyMass, Polynomial.eval_mul, Polynomial.eval_pow, ht_m, one_pow, one_mul]
        exact hB_m
      have hw_eq : w idx = polyMass (pathFinePoly z m q s P[idx]) * polyMass Q / polyMass Fz := by
        dsimp only [w, Q]
        rw [pathWeight_eq_div, polyMass_pathFullPoly]
      rw [hw_eq, hpm]
      apply div_le_div_of_nonneg_right _ hF_pos.le
      nlinarith only [hB_m_nn, hQ_mass_nn]
    · dsimp only [wGood]; rw [ite_eq_right hgood]; exact hw_nn idx
  have hrounded :
      (∑ idx : Fin P.length,
        if isGood idx then
          (polyMass (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s))) / polyMass Fz) *
            ∑ r ∈ (goodG idx).support,
              (goodG idx).coeff r *
                ((((k : ℤ) + 1 - (r : ℤ)) / ((2 ^ s : ℕ) : ℤ) - 1 : ℤ) - env.xi (pathCoarse m P[idx])) ^ 2
        else 0) ≤ (Ah + 1 / 2) ^ 2 := by
    calc
      _ ≤ ((Ah + 1 / 2) / Ah) *
            (∑ idx : Fin P.length,
              if isGood idx then
                (polyMass (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s))) / polyMass Fz) *
                  ∑ r ∈ (goodG idx).support,
                    (goodG idx).coeff r *
                      (((k : ℝ) - (r : ℝ) - 3 * (Wr - 1) / 2) / Wr - env.xi (pathCoarse m P[idx])) ^ 2
              else 0) +
          ((Ah + 1 / 2) / (1 / 2)) * ((∑ idx : Fin P.length, wGood idx) * (1 / 2) ^ 2) := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum (fun idx _ => hpt_round idx)
      _ ≤ ((Ah + 1 / 2) / Ah) * Ah ^ 2 + ((Ah + 1 / 2) / (1 / 2)) * (1 * (1 / 2) ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_left hunrounded (by positivity : 0 ≤ (Ah + 1 / 2) / Ah)
            have h2 := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hgood_sum_le (by norm_num : (0 : ℝ) ≤ (1 / 2) ^ 2))
              (by positivity : 0 ≤ (Ah + 1 / 2) / (1 / 2))
            linarith only [h1, h2]
      _ = (Ah + 1 / 2) ^ 2 := by
            field_simp [ne_of_gt hAh_pos]
  exact hrounded.trans env.hradius

/-- Step F: Convert the curvature lower bound `8 * 2^(-44) < W^3 * Δ² F_z[k]` and
peak bound `W * F_z[k] ≤ 3` into positivity, relative Turán margin `1 / (2^28 * m^2)`,
and strict log-concavity for the untitled integer coefficients of `sourceFamily m q`. -/
private lemma turan_of_central_curvature (s m q : ℕ) (hs : 1 ≤ s) (hM : 256 ≤ levelRow s m)
    (hq : q ≤ 2) (hb : if q = 0 then True else 1 ≤ m)
    (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (hy : 3 / 8 ≤ z ^ (2 ^ s))
    (k : ℕ) (hk : 1 ≤ k)
    (hcurv_num : (8 : ℝ) / 2 ^ 44 <
      ((2 : ℝ) ^ s) ^ 3 *
        second (fun t => coeffZ (tiltedPoly (sourceFamily m q) z) t /
          polyMass (tiltedPoly (sourceFamily m q) z)) (k : ℤ)) :
    let F := sourceFamily m q
    0 < (F.coeff k : ℝ) ∧
    (F.coeff k : ℝ) ^ 2 <
      (2 : ℝ) ^ 28 * (m : ℝ) ^ 2 * ((F.coeff k : ℝ) ^ 2 - (F.coeff (k - 1) : ℝ) * (F.coeff (k + 1) : ℝ)) ∧
    F.coeff (k - 1) * F.coeff (k + 1) < F.coeff k ^ 2 := by
  intro F
  let Fz := tiltedPoly F z
  let Wr : ℝ := (2 : ℝ) ^ s
  have hWr_pos : 0 < Wr := by positivity
  have hF_pos : 0 < polyMass Fz :=
    polyMass_prefixFamily_pos m m q le_rfl hq hb z hz.le
  have ha_nn : 0 ≤ coeffZ Fz ((k : ℤ) - 1) / polyMass Fz := by
    have hk1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    rw [hk1]
    exact div_nonneg (tiltedPoly_nonneg F (prefixFamily_nonneg m m q) z hz.le (k - 1)) hF_pos.le
  have hc_nn : 0 ≤ coeffZ Fz ((k : ℤ) + 1) / polyMass Fz := by
    have hk1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [hk1]
    exact div_nonneg (tiltedPoly_nonneg F (prefixFamily_nonneg m m q) z hz.le (k + 1)) hF_pos.le
  have hm_ge : 256 * Wr ≤ (m : ℝ) := by
    have hnat : 256 * 2 ^ s ≤ m := by
      rw [levelRow_eq_div] at hM
      have := Nat.div_mul_le_self m (2 ^ s)
      nlinarith
    dsimp only [Wr]
    exact_mod_cast hnat
  have hdens : Wr * (coeffZ Fz (k : ℤ) / polyMass Fz) ≤ 3 :=
    actual_central_peak_bound s m q hs hM hq hb z hz hz1 hy (k : ℤ)
  obtain ⟨hb_pos, hturan_z⟩ :=
    central_turan (coeffZ Fz ((k : ℤ) - 1) / polyMass Fz)
      (coeffZ Fz (k : ℤ) / polyMass Fz)
      (coeffZ Fz ((k : ℤ) + 1) / polyMass Fz) Wr (m : ℝ)
      ha_nn hc_nn hWr_pos hm_ge hdens hcurv_num
  have hcb : coeffZ Fz (k : ℤ) / polyMass Fz = (F.coeff k : ℝ) * (z ^ k / polyMass Fz) := by
    change (tiltedPoly F z).coeff k / polyMass Fz = _
    rw [tiltedPoly_coeff]; ring
  have hca : coeffZ Fz ((k : ℤ) - 1) / polyMass Fz = (F.coeff (k - 1) : ℝ) * (z ^ (k - 1) / polyMass Fz) := by
    have hk1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    rw [hk1]
    change (tiltedPoly F z).coeff (k - 1) / polyMass Fz = _
    rw [tiltedPoly_coeff]; ring
  have hcc : coeffZ Fz ((k : ℤ) + 1) / polyMass Fz = (F.coeff (k + 1) : ℝ) * (z ^ (k + 1) / polyMass Fz) := by
    have hk1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [hk1]
    change (tiltedPoly F z).coeff (k + 1) / polyMass Fz = _
    rw [tiltedPoly_coeff]; ring
  have hscale_pos : 0 < z ^ k / polyMass Fz := div_pos (pow_pos hz k) hF_pos
  have hFk_pos : 0 < (F.coeff k : ℝ) := by
    rw [hcb] at hb_pos
    exact pos_of_mul_pos_left hb_pos hscale_pos.le
  have hpow_prod : z ^ (k - 1) * z ^ (k + 1) = (z ^ k) ^ 2 := by
    rw [← pow_add, show k - 1 + (k + 1) = 2 * k by omega, mul_comm, pow_mul]
  have hFk_turan :
      (F.coeff k : ℝ) ^ 2 <
        (2 : ℝ) ^ 28 * (m : ℝ) ^ 2 *
          ((F.coeff k : ℝ) ^ 2 - (F.coeff (k - 1) : ℝ) * (F.coeff (k + 1) : ℝ)) := by
    rw [hcb, hca, hcc] at hturan_z
    have hlhs : ((F.coeff k : ℝ) * (z ^ k / polyMass Fz)) ^ 2 =
        (z ^ k / polyMass Fz) ^ 2 * (F.coeff k : ℝ) ^ 2 := by ring
    have hrhs :
        ((F.coeff k : ℝ) * (z ^ k / polyMass Fz)) ^ 2 -
          (F.coeff (k - 1) : ℝ) * (z ^ (k - 1) / polyMass Fz) *
            ((F.coeff (k + 1) : ℝ) * (z ^ (k + 1) / polyMass Fz)) =
        (z ^ k / polyMass Fz) ^ 2 *
          ((F.coeff k : ℝ) ^ 2 - (F.coeff (k - 1) : ℝ) * (F.coeff (k + 1) : ℝ)) := by
      have h1 : (z ^ (k - 1) / polyMass Fz) * (z ^ (k + 1) / polyMass Fz) =
          (z ^ k / polyMass Fz) ^ 2 := by
        rw [div_mul_div_comm, hpow_prod, ← pow_two, ← div_pow]
      calc
        ((F.coeff k : ℝ) * (z ^ k / polyMass Fz)) ^ 2 -
            (F.coeff (k - 1) : ℝ) * (z ^ (k - 1) / polyMass Fz) *
              ((F.coeff (k + 1) : ℝ) * (z ^ (k + 1) / polyMass Fz))
          = (z ^ k / polyMass Fz) ^ 2 * (F.coeff k : ℝ) ^ 2 -
              ((z ^ (k - 1) / polyMass Fz) * (z ^ (k + 1) / polyMass Fz)) *
                ((F.coeff (k - 1) : ℝ) * (F.coeff (k + 1) : ℝ)) := by ring
        _ = _ := by rw [h1]; ring
    rw [hrhs, hlhs] at hturan_z
    have hsq_pos : 0 < (z ^ k / polyMass Fz) ^ 2 := sq_pos_of_pos hscale_pos
    nlinarith only [hturan_z, hsq_pos]
  have hFk_lc : F.coeff (k - 1) * F.coeff (k + 1) < F.coeff k ^ 2 := by
    have hpos_diff : 0 < (F.coeff k : ℝ) ^ 2 - (F.coeff (k - 1) : ℝ) * (F.coeff (k + 1) : ℝ) := by
      have hN : 0 < (2 : ℝ) ^ 28 * (m : ℝ) ^ 2 := by
        have hm0 : 0 < (m : ℝ) := by linarith only [hm_ge, hWr_pos]
        positivity
      nlinarith only [hFk_turan, hN, sq_pos_of_pos hFk_pos]
    have hR : ((F.coeff (k - 1) * F.coeff (k + 1) : ℤ) : ℝ) < ((F.coeff k ^ 2 : ℤ) : ℝ) := by
      push_cast; linarith only [hpos_diff]
    exact_mod_cast hR
  exact ⟨hFk_pos, hFk_turan, hFk_lc⟩

/-! ### 5. Main Unconditional Central-Region Curvature & Turán Theorem -/

set_option maxHeartbeats 400000 in
/-- **Main Unconditional Central-Region Curvature and Relative Turán Theorem**.

For the actual binary numerator `numB (2 * m)` (`q = 0`) and positive core
`(1 + X)^(2 - q) * corePrefix m m` (`q = 1, 2`), for every `s ≥ 1` with
`M = m / 2^s ≥ 256`, every tilt `z ∈ (0, 1]` with `y = z^(2^s) ∈ [3/8, 1]`,
every verified coarse-prefix quadratic envelope `env : AdaptiveEnvelope M y`,
and every integer `k ≥ 1` within `2^s * env.h` of `refFineMean m s z + 2^s * (env.xi M - env.gamma)`:

1. The normalized tilted centered second difference satisfies
   `8 * env.B < W^3 * Δ² F_z[k]`.
2. The literal integer coefficient `(sourceFamily m q).coeff k` is strictly positive.
3. The literal integer coefficients satisfy the strengthened relative Turán margin
   `((F.coeff k : ℝ))^2 < 2^28 * m^2 * ((F.coeff k : ℝ)^2 - F.coeff (k-1) * F.coeff (k+1))`
   (8x stronger than `1 / (2^31 * m^2)`).
4. In particular, `(F.coeff (k - 1)) * (F.coeff (k + 1)) < (F.coeff k)^2`. -/
theorem actual_central_curvature_and_turan (s m q : ℕ) (hs : 1 ≤ s) (hM : 256 ≤ levelRow s m)
    (hq : q ≤ 2) (hb : if q = 0 then True else 1 ≤ m)
    (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (hy : 3 / 8 ≤ z ^ (2 ^ s))
    (env : AdaptiveEnvelope (levelRow s m) (z ^ (2 ^ s)))
    (k : ℕ) (hk : 1 ≤ k)
    (hwin : |(k : ℝ) - (refFineMean m s z + (2 : ℝ) ^ s * (env.xi (levelRow s m) - env.gamma))| ≤
      (2 : ℝ) ^ s * env.h) :
    let F := sourceFamily m q
    let Fz := tiltedPoly F z
    8 * env.B < ((2 : ℝ) ^ s) ^ 3 * second (fun t => coeffZ Fz t / polyMass Fz) (k : ℤ) ∧
    0 < (F.coeff k : ℝ) ∧
    (F.coeff k : ℝ) ^ 2 <
      (2 : ℝ) ^ 28 * (m : ℝ) ^ 2 * ((F.coeff k : ℝ) ^ 2 - (F.coeff (k - 1) : ℝ) * (F.coeff (k + 1) : ℝ)) ∧
    F.coeff (k - 1) * F.coeff (k + 1) < F.coeff k ^ 2 := by
  classical
  intro F Fz
  let Wr : ℝ := (2 : ℝ) ^ s
  let P := pathList s m m (if q = 0 then 0 else 1)
  have hWr_pos : 0 < Wr := by positivity
  have hba : (if q = 0 then 0 else 1) ≤ m := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · simp [hq0] at hb ⊢; exact hb
  have hF_pos : 0 < polyMass Fz :=
    polyMass_prefixFamily_pos m m q le_rfl hq hb z hz.le
  have hB_pos : 0 < env.B := lt_of_lt_of_le (by norm_num) env.hB
  let isGood : Fin P.length → Prop := fun idx =>
    firstDefIndex s m P[idx] = s ∧ levelRow s m - env.cutoff ≤ pathCoarse m P[idx]
  -- Extract per-path 131-mask classification for every good path via Classical.choose
  have hclass_exists :
      ∀ idx : Fin P.length, isGood idx →
        ∃ G B : ℝ[X],
          LiteralUniformClassification.Nonneg G ∧ LiteralUniformClassification.Nonneg B ∧
          pathFinePoly z m q s P[idx] =
            LiteralUniformClassification.pure (2 ^ s) ^ 3 * G + tilt (2 ^ s) z ^ 3 * B ∧
          polyMass (tilt (2 ^ s) z ^ 3 * B) ≤ (1 / (10 : ℝ) ^ 20) * polyMass (pathFinePoly z m q s P[idx]) ∧
          ∀ x : ℝ, squareMoment G (x - 3 * Wr / 2 + 3 / 2) ≤
            polyMass (pathFinePoly z m q s P[idx]) *
              (fineVariance z (pathS P[idx] q) (pathL m P[idx]) s +
                (fineMean z (pathS P[idx] q) (pathL m P[idx]) s - x) ^ 2) := by
    intro idx hgood
    have hmem : P[idx] ∈ P := List.getElem_mem idx.isLt
    have hadm := mem_pathList_admissible s m m (if q = 0 then 0 else 1) hba le_rfl hmem
    have hs131 : ∀ r < s, 131 ≤ pathS P[idx] q r := by
      intro r hr
      have hm512 : 512 ≤ levelRow r m := levelRow_ge_512 s m r hM hr
      have hlhalf : pathL m P[idx] r ≤ levelRow r m / 2 :=
        firstDefIndex_prefix_sufficient s m P[idx] r (by omega)
      have h510 := sufficient_singletons (levelRow r m) (pathL m P[idx] r) q hm512 hlhalf hq
      have hjr := hadm.2.1 r hr
      unfold pathS pathL at *
      by_cases hr0 : r = 0 <;> simp [hr0] at * <;> omega
    obtain ⟨G, B, hG, hB, heq, hbad, hsq⟩ :=
      literal_residual_payment z (3 / 8) (pathS P[idx] q) (pathL m P[idx]) s hz hz1
        (Or.inl rfl) hy hs131
    refine ⟨G, B, hG, hB, heq, hbad, ?_⟩
    intro x
    unfold pathFinePoly
    change squareMoment G (x - 3 * Wr / 2 + 3 / 2) ≤
      LiteralUniformClassification.mass (fine (C z * X) (pathS P[idx] q) (pathL m P[idx]) s) * _
    simpa [Wr, Nat.cast_pow, Nat.cast_ofNat] using hsq x
  let goodG : Fin P.length → ℝ[X] := fun idx =>
    if h : isGood idx then (hclass_exists idx h).choose else 0
  let goodB : Fin P.length → ℝ[X] := fun idx =>
    if h : isGood idx then (hclass_exists idx h).choose_spec.choose else 0
  have hgoodG_spec :
      ∀ idx : Fin P.length, (h : isGood idx) →
        LiteralUniformClassification.Nonneg (goodG idx) ∧
        LiteralUniformClassification.Nonneg (goodB idx) ∧
        pathFinePoly z m q s P[idx] =
          LiteralUniformClassification.pure (2 ^ s) ^ 3 * goodG idx + tilt (2 ^ s) z ^ 3 * goodB idx ∧
        polyMass (tilt (2 ^ s) z ^ 3 * goodB idx) ≤ (1 / (10 : ℝ) ^ 20) * polyMass (pathFinePoly z m q s P[idx]) ∧
        ∀ x : ℝ, squareMoment (goodG idx) (x - 3 * Wr / 2 + 3 / 2) ≤
          polyMass (pathFinePoly z m q s P[idx]) *
            (fineVariance z (pathS P[idx] q) (pathL m P[idx]) s +
              (fineMean z (pathS P[idx] q) (pathL m P[idx]) s - x) ^ 2) := by
    intro idx h
    dsimp [goodG, goodB]
    rw [dite_eq_left h, dite_eq_left h]
    exact (hclass_exists idx h).choose_spec.choose_spec
  let w : Fin P.length → ℝ := fun idx => pathWeight z m q s m P[idx]
  let wGood : Fin P.length → ℝ := fun idx =>
    if isGood idx then
      (polyMass (goodG idx) * polyMass (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s)))) /
        polyMass Fz
    else 0
  let goodSqErr : Fin P.length → ℝ := fun idx =>
    if isGood idx then
      (polyMass (tiltedPoly (prefixNumerator (levelRow s m) (pathCoarse m P[idx])) (z ^ (2 ^ s))) / polyMass Fz) *
        ∑ r ∈ (goodG idx).support,
          (goodG idx).coeff r *
            ((((k : ℤ) + 1 - (r : ℤ)) / ((2 ^ s : ℕ) : ℤ) - 1 : ℤ) - env.xi (pathCoarse m P[idx])) ^ 2
    else 0
  let badCharge : Fin P.length → ℝ := fun idx =>
    if isGood idx then (4 / (3 / 8 : ℝ) ^ 3) * ((1 / (10 : ℝ) ^ 20) * w idx)
    else if firstDefIndex s m P[idx] < s then (4 / (3 / 8 : ℝ) ^ 3) * (w idx * pathStopCost s m P[idx])
    else (4 / (3 / 8 : ℝ) ^ 3) * w idx
  -- Invoke modular Steps A, B+C, D
  have hpath_curv :
      ∀ idx : Fin P.length,
        env.B * (env.R2 * wGood idx - goodSqErr idx) - badCharge idx ≤
          Wr ^ 3 * (second (coeffZ (pathFullPoly z m q s m P[idx])) (k : ℤ) / polyMass Fz) := fun idx =>
    per_path_curv_bound s m q hM hq hb z hz hz1 hy env k P[idx] (List.getElem_mem idx.isLt)
      (goodG idx) (goodB idx) (fun h =>
        let hs' := hgoodG_spec idx h
        ⟨hs'.1, hs'.2.1, hs'.2.2.1, hs'.2.2.2.1⟩)
  obtain ⟨hmiss_le, hloss_le⟩ :=
    bad_mass_and_charge_bounds s m q env.cutoff hs hM hq hb z hz hz1 hy goodG goodB
      (fun idx h => let hs' := hgoodG_spec idx h; ⟨hs'.2.2.1, hs'.2.2.2.1⟩)
  have hmom_le : (∑ idx : Fin P.length, goodSqErr idx) ≤ env.R2 - 9 :=
    good_sq_err_bound s m q hs hq hb z hz hz1 hy env k hwin goodG goodB
      (fun idx h => let hs' := hgoodG_spec idx h; ⟨hs'.1, hs'.2.1, hs'.2.2.1, hs'.2.2.2.2⟩)
  -- Step E: Combine Steps A-D via `strict_curvature_budget`
  have hcurv_total :
      8 * env.B < Wr ^ 3 * second (fun t => coeffZ Fz t / polyMass Fz) (k : ℤ) := by
    have hsum_poly : (P.map (pathFullPoly z m q s m)).sum = Fz :=
      pathList_poly_sum s m m q hs le_rfl hq hb z
    have hsec_eq :
        Wr ^ 3 * second (fun t => coeffZ Fz t / polyMass Fz) (k : ℤ) =
          ∑ idx : Fin P.length,
            Wr ^ 3 * (second (coeffZ (pathFullPoly z m q s m P[idx])) (k : ℤ) / polyMass Fz) := by
      have hc : (fun t => coeffZ Fz t / polyMass Fz) =
          fun t => ∑ idx : Fin P.length, coeffZ (pathFullPoly z m q s m P[idx]) t / polyMass Fz := by
        funext t
        rw [← Finset.sum_div, ← hsum_poly, coeffZ_list_sum, List.map_map, list_map_sum_eq_fin_sum]
        rfl
      rw [hc, second_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro idx _
      rw [second_div_const]
    have hdelta_le :
        env.B * (env.R2 * (∑ idx : Fin P.length, wGood idx) - (∑ idx : Fin P.length, goodSqErr idx)) -
          (∑ idx : Fin P.length, badCharge idx) ≤
        Wr ^ 3 * second (fun t => coeffZ Fz t / polyMass Fz) (k : ℤ) := by
      rw [hsec_eq]
      calc
        env.B * (env.R2 * (∑ idx : Fin P.length, wGood idx) - (∑ idx : Fin P.length, goodSqErr idx)) -
            (∑ idx : Fin P.length, badCharge idx)
          = ∑ idx : Fin P.length, (env.B * (env.R2 * wGood idx - goodSqErr idx) - badCharge idx) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        _ ≤ _ := Finset.sum_le_sum (fun idx _ => hpath_curv idx)
    have hmiss_strict : env.R2 * (1 - ∑ idx : Fin P.length, wGood idx) < 1 / 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmiss_le env.hR0) env.hmiss
    have hloss_strict : (∑ idx : Fin P.length, badCharge idx) < env.B / 2 :=
      lt_of_le_of_lt hloss_le env.hloss
    exact strict_curvature_budget env.B env.R2 (∑ idx : Fin P.length, wGood idx)
      (∑ idx : Fin P.length, goodSqErr idx) (∑ idx : Fin P.length, badCharge idx)
      (Wr ^ 3 * second (fun t => coeffZ Fz t / polyMass Fz) (k : ℤ))
      hB_pos env.hR0 hmiss_strict hloss_strict hmom_le hdelta_le
  -- Step F: Apply `turan_of_central_curvature`
  have hB8 : (8 : ℝ) / 2 ^ 44 ≤ 8 * env.B := by
    have h1 : (8 : ℝ) * (2 : ℝ) ^ (-44 : ℤ) ≤ 8 * env.B :=
      mul_le_mul_of_nonneg_left env.hB (by norm_num)
    have h2 : (8 : ℝ) / 2 ^ 44 = 8 * (2 : ℝ) ^ (-44 : ℤ) := by norm_num
    exact h2 ▸ h1
  have ht := turan_of_central_curvature s m q hs hM hq hb z hz hz1 hy k hk (lt_of_le_of_lt hB8 hcurv_total)
  exact ⟨hcurv_total, ht.1, ht.2.1, ht.2.2⟩

/-- Helper taking an explicit coarse tilt `y = z^(2^s)` to avoid dependent transport. -/
private lemma actual_central_curvature_and_turan_y (s m q : ℕ) (hs : 1 ≤ s) (hM : 256 ≤ levelRow s m)
    (hq : q ≤ 2) (hb : if q = 0 then True else 1 ≤ m)
    (z y : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (hy_eq : y = z ^ (2 ^ s)) (hy : 3 / 8 ≤ y)
    (env : AdaptiveEnvelope (levelRow s m) y)
    (k : ℕ) (hk : 1 ≤ k)
    (hwin : |(k : ℝ) - (refFineMean m s z + (2 : ℝ) ^ s * (env.xi (levelRow s m) - env.gamma))| ≤
      (2 : ℝ) ^ s * env.h) :
    let F := sourceFamily m q
    0 < (F.coeff k : ℝ) ∧
    (F.coeff k : ℝ) ^ 2 <
      (2 : ℝ) ^ 28 * (m : ℝ) ^ 2 * ((F.coeff k : ℝ) ^ 2 - (F.coeff (k - 1) : ℝ) * (F.coeff (k + 1) : ℝ)) ∧
    F.coeff (k - 1) * F.coeff (k + 1) < F.coeff k ^ 2 := by
  subst hy_eq
  have h := actual_central_curvature_and_turan s m q hs hM hq hb z hz hz1 hy env k hk hwin
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Specialization to the literal upstream binary numerator `numB (2 * m)`. -/
theorem actual_numB_central_turan (s m : ℕ) (hs : 1 ≤ s) (hM : 256 ≤ levelRow s m)
    (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (hy : 3 / 8 ≤ z ^ (2 ^ s))
    (env : AdaptiveEnvelope (levelRow s m) (z ^ (2 ^ s)))
    (k : ℕ) (hk : 1 ≤ k)
    (hwin : |(k : ℝ) - (refFineMean m s z + (2 : ℝ) ^ s * (env.xi (levelRow s m) - env.gamma))| ≤
      (2 : ℝ) ^ s * env.h) :
    0 < ((numB (2 * m)).coeff k : ℝ) ∧
    ((numB (2 * m)).coeff k : ℝ) ^ 2 <
      (2 : ℝ) ^ 28 * (m : ℝ) ^ 2 *
        (((numB (2 * m)).coeff k : ℝ) ^ 2 -
          ((numB (2 * m)).coeff (k - 1) : ℝ) * ((numB (2 * m)).coeff (k + 1) : ℝ)) ∧
    (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) < ((numB (2 * m)).coeff k) ^ 2 := by
  have h := actual_central_curvature_and_turan s m 0 hs hM (by omega) trivial z hz hz1 hy env k hk hwin
  rw [sourceFamily_zero] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Full center-to-shoulder band coverage theorem: combining `actual_central_curvature_and_turan`
with `CentralIntervalChain.source_certificate_covers`, any finite overlapping rational tilt
chain `(y_0 = 1, ..., y_n)` with verified `AdaptiveEnvelope`s unconditionally establishes
positivity, relative Turán margin `1 / (2^28 * m^2)`, and strict log-concavity for EVERY
integer `k` from `CentralIntervalChain.fineMean m (s + t) zstar - 5 * m / 128` to
`BinaryResearch.center (2 * m) - q / 2`. -/
theorem actual_central_band_turan (s t m q n : ℕ) (hs : 1 ≤ s) (hM : 256 ≤ levelRow s m)
    (hq : q ≤ 2) (hb : if q = 0 then True else 1 ≤ m) (ht : m < 2 ^ (s + t))
    (z : ℕ → ℝ) (y : ℕ → ℝ) (env : ∀ j, AdaptiveEnvelope (levelRow s m) (y j))
    (zstar : ℝ)
    (hzpos : ∀ j ≤ n, 0 < z j) (hz1 : ∀ j ≤ n, z j ≤ 1)
    (hy : ∀ j ≤ n, y j = (z j) ^ (2 ^ s))
    (hy38 : ∀ j ≤ n, 3 / 8 ≤ y j)
    (hz0 : z 0 = 1)
    (hlastz : z n ≤ zstar)
    (hadj : ∀ j < n,
      |(env (j + 1)).xi (levelRow s m) - (env (j + 1)).gamma -
        ((env j).xi (levelRow s m) - (env j).gamma)| +
        ((levelRow s m : ℝ) + 1) / 2 * (|y (j + 1) - y j| / min (y (j + 1)) (y j)) ≤
        (env j).h + (env (j + 1)).h)
    (hinit : |(BinaryResearch.center (2 * levelRow s m) : ℝ) -
        ((env 0).xi (levelRow s m) - (env 0).gamma)| + 1 ≤ (env 0).h)
    (hfinal : (env n).xi (levelRow s m) - (env n).gamma - (env n).h ≤
      CentralIntervalChain.fineMean (levelRow s m) t (y n) -
        5 * ((levelRow s m : ℝ) + 1) / 128)
    (k : ℕ) (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m (s + t) zstar - 5 * (m : ℝ) / 128 ≤ (k : ℝ))
    (hkhi : (k : ℝ) ≤ (BinaryResearch.center (2 * m) : ℝ) - (q : ℝ) / 2) :
    let F := sourceFamily m q
    0 < (F.coeff k : ℝ) ∧
    (F.coeff k : ℝ) ^ 2 <
      (2 : ℝ) ^ 28 * (m : ℝ) ^ 2 * ((F.coeff k : ℝ) ^ 2 - (F.coeff (k - 1) : ℝ) * (F.coeff (k + 1) : ℝ)) ∧
    F.coeff (k - 1) * F.coeff (k + 1) < F.coeff k ^ 2 := by
  have hsteps : ∀ i < n,
      |((env (i + 1)).xi (levelRow s m) - (env (i + 1)).gamma) -
        ((env i).xi (levelRow s m) - (env i).gamma)| +
        ((levelRow s m : ℝ) + 1) / 2 *
          (|(z (i + 1)) ^ (2 ^ s) - (z i) ^ (2 ^ s)| /
            min ((z (i + 1)) ^ (2 ^ s)) ((z i) ^ (2 ^ s))) ≤
      (env i).h + (env (i + 1)).h := by
    intro i hi
    rw [← hy i (by omega), ← hy (i + 1) (by omega)]
    exact hadj i hi
  have hfinal' : (env n).xi (levelRow s m) - (env n).gamma - (env n).h ≤
      CentralIntervalChain.fineMean (levelRow s m) t ((z n) ^ (2 ^ s)) -
        5 * ((levelRow s m : ℝ) + 1) / 128 := by
    rw [← hy n le_rfl]
    exact hfinal
  have hcov := CentralIntervalChain.source_certificate_covers m s t (2 ^ s) (levelRow s m) n
    rfl (levelRow_eq_div s m) ht z
    (fun j => (env j).xi (levelRow s m) - (env j).gamma)
    (fun j => (env j).h) hzpos hz0 zstar (q : ℝ) (k : ℝ)
    (by positivity) (by exact_mod_cast hq) hlastz hinit hfinal' hsteps hklo hkhi
  obtain ⟨j, hj, hwin⟩ := hcov
  have hwin' :
      |(k : ℝ) - (refFineMean m s (z j) + (2 : ℝ) ^ s * ((env j).xi (levelRow s m) - (env j).gamma))| ≤
        (2 : ℝ) ^ s * (env j).h := by
    unfold CentralIntervalChain.intervalCenter at hwin
    rw [refFineMean_eq_central]
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hwin
  exact actual_central_curvature_and_turan_y s m q hs hM hq hb
    (z j) (y j) (hzpos j hj) (hz1 j hj) (hy j hj) (hy38 j hj) (env j) k hk hwin'

end

#print axioms actual_central_curvature_and_turan
#print axioms actual_numB_central_turan
#print axioms actual_central_band_turan

end Swarm.BBFM7.CentralAdaptiveCurvature
