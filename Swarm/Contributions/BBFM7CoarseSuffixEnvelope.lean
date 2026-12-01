import Swarm.Contributions.BBFM7CoarseSuffixTruncation

/-! Retain the envelope multiplying the truncation error: #160 subtracts
2e-6 times the path envelope, not a bare absolute 2e-6. -/

open Finset Polynomial BinaryResearch
open Swarm.BBFM7.LiteralDyadicPaths
open Swarm.BBFM7.SourceFourierTail
open Swarm.BBFM7.CoarseSuffixTruncation

namespace Swarm.BBFM7.CoarseSuffixEnvelope

noncomputable section

def env (b : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | d+1, m, w => b m w * env b d (m/2) (2*w)

theorem env_pos (b : ℕ → ℕ → ℝ) (hb : ∀ m w, 0 < b m w)
    (d m w : ℕ) : 0 < env b d m w := by
  induction d generalizing m w with
  | zero => simp [env]
  | succ d ih =>
    rw [env]
    exact mul_pos (hb m w) (ih _ _)

def scaledGroup (b : ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℂ)
    (m j w : ℕ) : ℂ := g m j w/(b m w:ℂ)

lemma cw_scale (r : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (hb : ∀ m w, 0 < b m w)
    (g : ℕ → ℕ → ℕ → ℂ) (m j w : ℕ) :
    cw r g m j w = (b m w:ℂ)*cw r (scaledGroup b g) m j w := by
  have hn : (b m w:ℂ) ≠ 0 := by exact_mod_cast (hb m w).ne'
  have he : (b m w:ℂ)*(g m j w/(b m w:ℂ)) = g m j w := by
    rw [mul_comm, div_mul_cancel₀ _ hn]
  unfold cw scaledGroup
  calc
    _ = (↑(r w^(m-j)):ℂ)*((b m w:ℂ)*(g m j w/(b m w:ℂ))) := by rw [he]
    _ = _ := by ring

theorem full_scale (r : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (hb : ∀ m w, 0 < b m w)
    (g : ℕ → ℕ → ℕ → ℂ) (d m a w : ℕ) :
    fullC r g d m a w = (↑(env b d m w):ℂ)*fullC r (scaledGroup b g) d m a w := by
  induction d generalizing m a w with
  | zero => simp [fullC,env]
  | succ d ih =>
    rw [fullC, fullC, env, Complex.ofReal_mul, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [ih, cw_scale r b hb g m j w]
    ring

theorem cut_scale (r : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (hb : ∀ m w, 0 < b m w)
    (g : ℕ → ℕ → ℕ → ℂ) (d m a w : ℕ) :
    cutC r g d m a w = (↑(env b d m w):ℂ)*cutC r (scaledGroup b g) d m a w := by
  induction d generalizing m a w with
  | zero => simp [cutC,env]
  | succ d ih =>
    rw [cutC, cutC, env, Complex.ofReal_mul, mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : m-j ≤ 64
    · simp only [h, ↓reduceIte]
      rw [ih, cw_scale r b hb g m j w]
      ring
    · simp [h]

/-- The discarded probability and the normalization error are multiplied
by the SAME deterministic envelope over the reference capacities. -/
theorem envelope_error (r : ℕ → ℝ) (hr : ∀ w, 0 < r w) (cap : ℕ)
    (hR : ∀ n v : ℕ, n*v ≤ cap → 64 < n → r v ≤ 3/5)
    (b : ℕ → ℕ → ℝ) (hb : ∀ m w, 0 < b m w)
    (g : ℕ → ℕ → ℕ → ℂ) (hg : ∀ m j w, ‖g m j w‖ ≤ b m w)
    (d m a w : ℕ) (ha : a ≤ m) (hstart : m-a ≤ 32)
    (hc : m*w ≤ cap) (hd : d ≤ 10) :
    ‖fullC r g d m a w/(↑(mass r d m a w):ℂ) -
      cutC r g d m a w/(↑(cutMass r d m a w):ℂ)‖ ≤
      env b d m w/500000 := by
  have hscaled : ∀ m j w, ‖scaledGroup b g m j w‖ ≤ 1 := by
    intro m j w
    rw [scaledGroup,norm_div,Complex.norm_of_nonneg (hb m w).le]
    exact (div_le_one (hb m w)).mpr (hg m j w)
  have h := normalized_cut_error r hr cap hR (scaledGroup b g) hscaled
    d m a w ha hstart hc hd
  have he := env_pos b hb d m w
  rw [full_scale r b hb g d m a w,cut_scale r b hb g d m a w]
  have hh : ((↑(env b d m w):ℂ)*fullC r (scaledGroup b g) d m a w)/(↑(mass r d m a w):ℂ) -
      ((↑(env b d m w):ℂ)*cutC r (scaledGroup b g) d m a w)/(↑(cutMass r d m a w):ℂ) =
      (↑(env b d m w):ℂ)*(fullC r (scaledGroup b g) d m a w/(↑(mass r d m a w):ℂ) -
      cutC r (scaledGroup b g) d m a w/(↑(cutMass r d m a w):ℂ)) := by ring
  rw [hh,norm_mul,Complex.norm_of_nonneg he.le]
  calc
    _ ≤ env b d m w*(1/500000) := mul_le_mul_of_nonneg_left h he.le
    _ = _ := by ring

def unitNorm (t : ℂ) (z : ℝ) (w : ℕ) : ℝ :=
  ‖(1+t^w)/(1+(z:ℂ)^w)‖

theorem unitNorm_le (t : ℂ) (z : ℝ) (ht : ‖t‖ = z) (w : ℕ) :
    unitNorm t z w ≤ 1 := by
  have hz : 0 ≤ z := ht ▸ norm_nonneg t
  have hcast : (1+(z:ℂ)^w) = (↑(1+z^w):ℂ) := by push_cast; rfl
  rw [unitNorm,norm_div,hcast,Complex.norm_of_nonneg (show 0 ≤ 1+z^w by positivity)]
  exact (div_le_one (show 0 < 1+z^w by positivity)).mpr (factor_bound t z ht w)

theorem unitNorm_pos (t : ℂ) (z : ℝ) (hz : 0 ≤ z) (ht : ‖t‖ < 1) (w : ℕ) :
    0 < unitNorm t z w := by
  have hn : (1+(z:ℂ)^w) ≠ 0 := by
    exact_mod_cast (show (1+z^w:ℝ) ≠ 0 by positivity)
  have ht' : 1+t^w ≠ 0 := by
    cases w with
    | zero => norm_num
    | succ w =>
      intro he
      have he' : t^(w+1) = -(1:ℂ) := by linear_combination he
      have hn' : ‖t^(w+1)‖ = 1 := by rw [he']; simp
      have hp : ‖t‖^w ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg t) ht.le w
      have hl : ‖t^(w+1)‖ < 1 := by
        rw [norm_pow,pow_succ]
        calc
          _ ≤ 1*‖t‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg t)
          _ < _ := by simpa only [one_mul] using ht
      exact (ne_of_lt hl) hn'
  exact norm_pos_iff.mpr (div_ne_zero ht' hn)

def groupMax (t : ℂ) (z : ℝ) (w : ℕ) : ℝ :=
  max (unitNorm t z w ^ 2) (unitNorm t z (2*w))

def layerEnv (t : ℂ) (z : ℝ) (m w : ℕ) : ℝ :=
  groupMax t z w ^ m

theorem layerEnv_pos (t : ℂ) (z : ℝ) (hz : 0 ≤ z) (ht : ‖t‖ < 1) (m w : ℕ) :
    0 < layerEnv t z m w := by
  unfold layerEnv groupMax
  exact pow_pos ((pow_pos (unitNorm_pos t z hz ht w) 2).trans_le (le_max_left _ _)) m

theorem literal_group_env (t : ℂ) (z : ℝ) (ht : ‖t‖ = z) (m j w : ℕ) :
    ‖group t z m j w‖ ≤ layerEnv t z m w := by
  let U := unitNorm t z w
  let V := unitNorm t z (2*w)
  let A := groupMax t z w
  have hU : 0 ≤ U := norm_nonneg _
  have hV : 0 ≤ V := norm_nonneg _
  have hUa : U^2 ≤ A := le_max_left _ _
  have hVa : V ≤ A := le_max_right _ _
  have hA0 : 0 ≤ A := (sq_nonneg U).trans hUa
  have hA1 : A ≤ 1 := by
    unfold A groupMax
    exact max_le (by simpa only [one_pow] using
      pow_le_pow_left₀ hU (unitNorm_le t z ht w) 2) (unitNorm_le t z ht (2*w))
  rw [group,norm_mul,norm_pow,norm_pow,pow_mul _ 2 j]
  change (U^2)^j*V^(m-j) ≤ A^m
  calc
    _ ≤ A^j*A^(m-j) := mul_le_mul
      (pow_le_pow_left₀ (sq_nonneg U) hUa j)
      (pow_le_pow_left₀ hV hVa (m-j)) (pow_nonneg hV _) (pow_nonneg hA0 _)
    _ = A^(j+(m-j)) := (pow_add _ _ _).symm
    _ ≤ A^m := by
      by_cases hj : j ≤ m
      · rw [show j+(m-j)=m by omega]
      · rw [show j+(m-j)=m+(j-m) by omega,pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hA0 _)
          (by simpa only [one_pow] using pow_le_pow_left₀ hA0 hA1 (j-m))

/-- Actual source suffix, with the full coarse-envelope error multiplier.
The strict tilt only serves to make each group envelope positive. -/
theorem literal_suffix_envelope (lam : ℝ) (hlam : 0 < lam) (t : ℂ)
    (ht : ‖t‖ = Real.exp (-lam)) (d m a w : ℕ)
    (ha : a ≤ m) (hstart : m-a ≤ 32) (hd : d ≤ 10)
    (hN : (m:ℝ)*(w:ℝ)*lam ≤ 48) :
    let z := Real.exp (-lam)
    ‖evalC t (paths d m a w)/(↑(evalR z (paths d m a w)):ℂ) -
      cutC (tiltRatio z) (group t z) d m a w/
        (↑(cutMass (tiltRatio z) d m a w):ℂ)‖ ≤
      env (layerEnv t z) d m w/500000 := by
  dsimp only
  let z := Real.exp (-lam)
  have hz : 0 ≤ z := (Real.exp_pos _).le
  have ht' : ‖t‖ < 1 := by
    rw [ht, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hr : ∀ v, 0 < tiltRatio z v := by intro v; unfold tiltRatio; positivity
  have hcap : ((m*w:ℕ):ℝ)*lam ≤ 48 := by simpa only [Nat.cast_mul] using hN
  rw [literal_normalized t z hz d m a w ha]
  exact envelope_error (tiltRatio z) hr (m*w)
    (literal_ratio_budget lam hlam.le (m*w) hcap) (layerEnv t z)
    (layerEnv_pos t z hz ht') (group t z) (literal_group_env t z ht)
    d m a w ha hstart le_rfl hd

/-- At the actual coarse cutoff M≤384, nine levels already reach the
empty suffix. The polynomial in this statement is the protected prefix. -/
theorem prefix_suffix_envelope (lam : ℝ) (hlam : 0 < lam) (t : ℂ)
    (ht : ‖t‖ = Real.exp (-lam)) (m a w : ℕ) (hm : m ≤ 384)
    (ha : a ≤ m) (hstart : m-a ≤ 32)
    (hN : (m:ℝ)*(w:ℝ)*lam ≤ 48) :
    let z := Real.exp (-lam)
    let P := (prefixNumerator m a).comp (X^w)
    ‖evalC t P/(↑(evalR z P):ℂ) -
      cutC (tiltRatio z) (group t z) 9 m a w/
        (↑(cutMass (tiltRatio z) 9 m a w):ℂ)‖ ≤
      env (layerEnv t z) 9 m w/500000 := by
  dsimp only
  rw [← paths_eq_prefix 9 m a w (by omega) ha]
  exact literal_suffix_envelope lam hlam t ht 9 m a w ha hstart (by decide) hN

end

#print axioms envelope_error
#print axioms literal_suffix_envelope
#print axioms prefix_suffix_envelope

end Swarm.BBFM7.CoarseSuffixEnvelope
