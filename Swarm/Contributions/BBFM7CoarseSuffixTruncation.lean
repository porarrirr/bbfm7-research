import Swarm.Contributions.BBFM7SourceFourierTail
import Mathlib.Tactic

/-! Exact conditional suffix truncation for the small-effective-count
certificate of #160. The cutoff is imposed on the literal lag m-j,
not on a collection of independent geometric variables. -/

open Finset Polynomial
open Swarm.BBFM7.LiteralDyadicPaths
open Swarm.BBFM7.SourceFourierTail

namespace Swarm.BBFM7.CoarseSuffixTruncation

noncomputable section

def eps : ℝ := (3/5)^32

theorem eps_nonneg : 0 ≤ eps := by norm_num [eps]

theorem eps_ten : 10*eps < (1:ℝ)/1000000 := by norm_num [eps]

theorem mass_step (r : ℕ → ℝ) (d m a w : ℕ) :
    mass r (d+1) m a w =
      ∑ j ∈ range (a+1), r w^(m-j)*mass r d (m/2) (j/2) (2*w) := by
  simp only [mass, layerMass, Nat.sub_zero, Nat.zero_add]

def cutMass (r : ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _ => 1
  | d+1, m, a, w =>
    ∑ j ∈ range (a+1), if m-j ≤ 64 then
      r w^(m-j)*cutMass r d (m/2) (j/2) (2*w) else 0

theorem mass_pos (r : ℕ → ℝ) (hr : ∀ w, 0 < r w)
    (d m a w : ℕ) : 0 < mass r d m a w := by
  induction d generalizing m a w with
  | zero => simp [mass]
  | succ d ih =>
    rw [mass_step]
    let f : ℕ → ℝ := fun j => r w^(m-j)*mass r d (m/2) (j/2) (2*w)
    have hf : 0 < f 0 := mul_pos (pow_pos (hr w) _) (ih _ _ _)
    have hle : f 0 ≤ ∑ j ∈ range (a+1), f j :=
      Finset.single_le_sum
        (fun j _ => mul_nonneg (pow_nonneg (hr w).le _)
          (mass_nonneg r (fun v => (hr v).le) d (m/2) (j/2) (2*w)))
        (mem_range.mpr (by omega))
    exact hf.trans_le hle

theorem cut_le (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (d m a w : ℕ) : cutMass r d m a w ≤ mass r d m a w := by
  induction d generalizing m a w with
  | zero => simp [cutMass, mass]
  | succ d ih =>
    rw [cutMass, mass_step]
    apply sum_le_sum
    intro j _
    by_cases h : m-j ≤ 64
    · simp only [h, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (ih _ _ _) (pow_nonneg (hr w) _)
    · simp only [h, ↓reduceIte]
      exact mul_nonneg (pow_nonneg (hr w) _)
        (mass_nonneg r hr d (m/2) (j/2) (2*w))

def localBad (r : ℕ → ℝ) (d m a w : ℕ) : ℝ :=
  ∑ j ∈ range (a+1), if m-j ≤ 64 then 0 else
    r w^(m-j)*mass r d (m/2) (j/2) (2*w)

/-- Conditional mass of the first violation: a retained predecessor with
lag at most 64 gives minimum current lag at most 32. A violating
current lag therefore requires excess at least 32. -/
theorem local_bad_le (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (d m a w : ℕ) (ha : a ≤ m) (hstart : m-a ≤ 32)
    (hsmall : 64 < m → r w ≤ 3/5) :
    localBad r d m a w ≤ eps*mass r (d+1) m a w := by
  by_cases hm : 64 < m
  · have ha32 : 32 ≤ a := by omega
    have hs : range (a-32+1) ⊆ range (a+1) := range_mono (by omega)
    let f : ℕ → ℝ := fun j => if m-j ≤ 64 then 0 else
      r w^(m-j)*mass r d (m/2) (j/2) (2*w)
    have he : (∑ j ∈ range (a-32+1), f j) = localBad r d m a w := by
      unfold localBad
      change (∑ j ∈ range (a-32+1), f j) = ∑ j ∈ range (a+1), f j
      apply Finset.sum_subset hs
      intro j hj hnot
      have hj' := mem_range.mp hj
      have hn : ¬ j < a-32+1 := fun h => hnot (mem_range.mpr h)
      have hm64 : m - j ≤ 64 := by omega
      simp only [f, hm64, ↓reduceIte]
    have ht := conditional_lag_tail r hr d m 0 a 32 w ha (by omega) ha32
    have ht' : (∑ j ∈ range (a-32+1),
        r w^(m-j)*mass r d (m/2) (j/2) (2*w)) ≤
        r w^32*mass r (d+1) m a w := by
      simpa only [mass, layerMass, Nat.sub_zero, Nat.zero_add] using ht
    calc
      _ = ∑ j ∈ range (a-32+1), f j := he.symm
      _ ≤ ∑ j ∈ range (a-32+1),
          r w^(m-j)*mass r d (m/2) (j/2) (2*w) := by
        apply sum_le_sum
        intro j _
        by_cases h : m-j ≤ 64
        · simp only [f, h, ↓reduceIte]
          exact mul_nonneg (pow_nonneg (hr w) _)
            (mass_nonneg r hr d (m/2) (j/2) (2*w))
        · simp only [f, h, ↓reduceIte, le_rfl]
      _ ≤ r w^32*mass r (d+1) m a w := ht'
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hr w) (hsmall hm) 32) (mass_nonneg r hr (d+1) m a w)
  · have he : localBad r d m a w = 0 := by
      unfold localBad
      apply sum_eq_zero
      intro j _
      simp [show m-j ≤ 64 by omega]
    rw [he]
    exact mul_nonneg eps_nonneg (mass_nonneg r hr (d+1) m a w)

/-- A fixed capacity bound is preserved by the literal halving/doubling
transition. The ratio condition is needed only when a violation is
possible, not at coarse levels of small capacity. -/
theorem cut_loss (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w) (cap : ℕ)
    (hR : ∀ n v : ℕ, n*v ≤ cap → 64 < n → r v ≤ 3/5)
    (d m a w : ℕ) (ha : a ≤ m) (hstart : m-a ≤ 32)
    (hc : m*w ≤ cap) :
    mass r d m a w-cutMass r d m a w ≤ (d:ℝ)*eps*mass r d m a w := by
  induction d generalizing m a w with
  | zero => simp [mass, cutMass]
  | succ d ih =>
    have hc' : (m/2)*(2*w) ≤ cap := by
      calc
        _ = (m/2*2)*w := by ring
        _ ≤ m*w := Nat.mul_le_mul_right w (by omega)
        _ ≤ cap := hc
    have hb := local_bad_le r hr d m a w ha hstart (hR m w hc)
    calc
      _ = ∑ j ∈ range (a+1),
          (r w^(m-j)*mass r d (m/2) (j/2) (2*w) -
            (if m-j ≤ 64 then r w^(m-j)*cutMass r d (m/2) (j/2) (2*w) else 0)) := by
        rw [mass_step, cutMass, sum_sub_distrib]
      _ ≤ ∑ j ∈ range (a+1),
          ((if m-j ≤ 64 then 0 else r w^(m-j)*mass r d (m/2) (j/2) (2*w)) +
            ((d:ℝ)*eps)*(r w^(m-j)*mass r d (m/2) (j/2) (2*w))) := by
        apply sum_le_sum
        intro j hj
        have hj' : j ≤ a := by have := mem_range.mp hj; omega
        by_cases h : m-j ≤ 64
        · simp only [h, ↓reduceIte, zero_add]; rw [← mul_sub]
          have he := ih (m/2) (j/2) (2*w) (by omega) (by omega) hc'
          have hp := mul_le_mul_of_nonneg_left he (pow_nonneg (hr w) (m-j))
          calc
            _ ≤ r w^(m-j)*(((d:ℝ)*eps)*mass r d (m/2) (j/2) (2*w)) := hp
            _ = _ := by ring
        · simp only [h, ↓reduceIte, sub_zero]
          have hn : 0 ≤ ((d:ℝ)*eps)*(r w^(m-j)*mass r d (m/2) (j/2) (2*w)) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg d) eps_nonneg)
              (mul_nonneg (pow_nonneg (hr w) _) (mass_nonneg r hr d _ _ _))
          linarith only [hn]
      _ = localBad r d m a w+((d:ℝ)*eps)*mass r (d+1) m a w := by
        unfold localBad
        rw [sum_add_distrib, ← mul_sum, ← mass_step]
      _ ≤ eps*mass r (d+1) m a w+((d:ℝ)*eps)*mass r (d+1) m a w :=
        add_le_add hb le_rfl
      _ = _ := by push_cast; ring

/-- A generic normalized complex group, with the original real path
weights and a fixed (frequency-independent) selection of paths. -/
def cw (r : ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℂ) (m j w : ℕ) : ℂ :=
  (↑(r w^(m-j)) : ℂ)*g m j w

def fullC (r : ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℂ) : ℕ → ℕ → ℕ → ℕ → ℂ
  | 0, _, _, _ => 1
  | d+1, m, a, w =>
    ∑ j ∈ range (a+1), cw r g m j w*fullC r g d (m/2) (j/2) (2*w)

def cutC (r : ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℂ) : ℕ → ℕ → ℕ → ℕ → ℂ
  | 0, _, _, _ => 1
  | d+1, m, a, w =>
    ∑ j ∈ range (a+1), if m-j ≤ 64 then
      cw r g m j w*cutC r g d (m/2) (j/2) (2*w) else 0

lemma cw_norm (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (g : ℕ → ℕ → ℕ → ℂ) (hg : ∀ m j w, ‖g m j w‖ ≤ 1) (m j w : ℕ) :
    ‖cw r g m j w‖ ≤ r w^(m-j) := by
  rw [cw, norm_mul, Complex.norm_of_nonneg (pow_nonneg (hr w) _)]
  exact mul_le_of_le_one_right (pow_nonneg (hr w) _) (hg m j w)

theorem full_norm (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (g : ℕ → ℕ → ℕ → ℂ) (hg : ∀ m j w, ‖g m j w‖ ≤ 1) (d m a w : ℕ) :
    ‖fullC r g d m a w‖ ≤ mass r d m a w := by
  induction d generalizing m a w with
  | zero => simp [fullC, mass]
  | succ d ih =>
    rw [fullC, mass_step]
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro j _
    rw [norm_mul]
    exact mul_le_mul (cw_norm r hr g hg m j w) (ih _ _ _)
      (norm_nonneg _) (pow_nonneg (hr w) _)

theorem cut_norm (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (g : ℕ → ℕ → ℕ → ℂ) (hg : ∀ m j w, ‖g m j w‖ ≤ 1) (d m a w : ℕ) :
    ‖cutC r g d m a w‖ ≤ cutMass r d m a w := by
  induction d generalizing m a w with
  | zero => simp [cutC, cutMass]
  | succ d ih =>
    rw [cutC, cutMass]
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro j _
    by_cases h : m-j ≤ 64
    · simp only [h, ↓reduceIte]; rw [norm_mul]
      exact mul_le_mul (cw_norm r hr g hg m j w) (ih _ _ _)
        (norm_nonneg _) (pow_nonneg (hr w) _)
    · simp [h]

theorem diff_norm (r : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (g : ℕ → ℕ → ℕ → ℂ) (hg : ∀ m j w, ‖g m j w‖ ≤ 1) (d m a w : ℕ) :
    ‖fullC r g d m a w-cutC r g d m a w‖ ≤
      mass r d m a w-cutMass r d m a w := by
  induction d generalizing m a w with
  | zero => simp [fullC, cutC, mass, cutMass]
  | succ d ih =>
    rw [fullC, cutC, mass_step, cutMass, ← sum_sub_distrib, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro j _
    by_cases h : m-j ≤ 64
    · simp only [h, ↓reduceIte]; rw [← mul_sub, ← mul_sub, norm_mul]
      exact mul_le_mul (cw_norm r hr g hg m j w) (ih _ _ _)
        (norm_nonneg _) (pow_nonneg (hr w) _)
    · simp only [h, ↓reduceIte, sub_zero]; rw [norm_mul]
      exact mul_le_mul (cw_norm r hr g hg m j w) (full_norm r hr g hg d _ _ _)
        (norm_nonneg _) (pow_nonneg (hr w) _)

/-- Conditioning costs twice the discarded mass, including the changed
normalizer. The complex result holds uniformly in the group values. -/
theorem normalized_gap (C D : ℂ) (R S : ℝ) (hR : 0 < R) (hS : 0 < S)
    (hSR : S ≤ R) (hD : ‖D‖ ≤ S) (hgap : ‖C-D‖ ≤ R-S) :
    ‖C/(R:ℂ)-D/(S:ℂ)‖ ≤ 2*((R-S)/R) := by
  have hRc : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hSc : (S:ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hx : 0 ≤ (R-S)/R := div_nonneg (sub_nonneg.mpr hSR) hR.le
  have hD' : ‖D/(S:ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_of_nonneg hS.le]
    exact (div_le_one hS).mpr hD
  have he : C/(R:ℂ)-D/(S:ℂ) =
      (C-D)/(R:ℂ)-(D/(S:ℂ))*(↑((R-S)/R):ℂ) := by
    push_cast
    field_simp [hRc,hSc]
    ring
  rw [he]
  calc
    _ ≤ ‖(C-D)/(R:ℂ)‖+‖(D/(S:ℂ))*(↑((R-S)/R):ℂ)‖ := norm_sub_le _ _
    _ ≤ (R-S)/R+1*((R-S)/R) := by
      rw [norm_div, Complex.norm_of_nonneg hR.le, norm_mul, Complex.norm_of_nonneg hx]
      exact add_le_add (div_le_div_of_nonneg_right hgap hR.le)
        (mul_le_mul_of_nonneg_right hD' hx)
    _ = _ := by ring

theorem normalized_cut_error (r : ℕ → ℝ) (hr : ∀ w, 0 < r w) (cap : ℕ)
    (hR : ∀ n v : ℕ, n*v ≤ cap → 64 < n → r v ≤ 3/5)
    (g : ℕ → ℕ → ℕ → ℂ) (hg : ∀ m j w, ‖g m j w‖ ≤ 1)
    (d m a w : ℕ) (ha : a ≤ m) (hstart : m-a ≤ 32)
    (hc : m*w ≤ cap) (hd : d ≤ 10) :
    ‖fullC r g d m a w/(↑(mass r d m a w):ℂ) -
      cutC r g d m a w/(↑(cutMass r d m a w):ℂ)‖ ≤ (1:ℝ)/500000 := by
  have hr0 : ∀ v, 0 ≤ r v := fun v => (hr v).le
  have hfull := mass_pos r hr d m a w
  have hloss := cut_loss r hr0 cap hR d m a w ha hstart hc
  have hde : (d:ℝ)*eps ≤ 10*eps :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hd) eps_nonneg
  have hdelta : (d:ℝ)*eps < 1 := by linarith only [hde,eps_ten]
  have hcut : 0 < cutMass r d m a w := by
    have hp := mul_pos (sub_pos.mpr hdelta) hfull
    nlinarith only [hp,hloss]
  have hnorm := normalized_gap (fullC r g d m a w) (cutC r g d m a w)
    (mass r d m a w) (cutMass r d m a w) hfull hcut (cut_le r hr0 d m a w)
    (cut_norm r hr0 g hg d m a w) (diff_norm r hr0 g hg d m a w)
  have hdiv := (div_le_iff₀ hfull).mpr hloss
  exact hnorm.trans (by linarith only [hdiv,hde,eps_ten])

/-- The real tilt ratio bound is derived from the actual exponential
parameter, including at levels of arbitrarily small tilt. -/
theorem ratio_small (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 3/4) :
    (1+Real.exp (-t)^2)/(1+Real.exp (-t))^2 ≤ (3:ℝ)/5 := by
  have hz : (25:ℝ)/64 ≤ Real.exp (-t) := by
    have hh : (5:ℝ)/8 ≤ (-t/2)+1 := by linarith
    have he : (5:ℝ)/8 ≤ Real.exp (-t/2) :=
      hh.trans (Real.add_one_le_exp (-t/2))
    have hs := pow_le_pow_left₀ (show 0 ≤ (5:ℝ)/8 by norm_num) he 2
    rw [pow_two (Real.exp (-t/2)), ← Real.exp_add,
      show -t/2+-t/2 = -t by ring] at hs
    norm_num at hs
    exact hs
  have hz1 : Real.exp (-t) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpos : 0 < (1+Real.exp (-t))^2 := by positivity
  apply (div_le_iff₀ hpos).mpr
  nlinarith only [hz,hz1,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hz1)]

theorem literal_ratio_budget (lam : ℝ) (hlam : 0 ≤ lam) (cap : ℕ)
    (hcap : (cap:ℝ)*lam ≤ 48) (n v : ℕ) (hnv : n*v ≤ cap) (hn : 64 < n) :
    tiltRatio (Real.exp (-lam)) v ≤ 3/5 := by
  have hnr : (65:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 65 ≤ n by omega)
  have hnr' : (n:ℝ)*(v:ℝ) ≤ (cap:ℝ) := by exact_mod_cast hnv
  have h1 := mul_le_mul_of_nonneg_right hnr' hlam
  have h2 := mul_le_mul_of_nonneg_right hnr (mul_nonneg hlam (Nat.cast_nonneg v))
  have ht : lam*(v:ℝ) ≤ 3/4 := by nlinarith only [h1,h2,hcap]
  have he : (Real.exp (-lam))^v = Real.exp (-(lam*(v:ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  unfold tiltRatio
  rw [show 2*v = v*2 by omega, pow_mul, he]
  exact ratio_small _ (mul_nonneg hlam (Nat.cast_nonneg v)) ht

/-- The actual normalized Bernoulli groups, before reference centering.
The centered G1/G2 of #160 are these groups times the same reference
phase at a level; the truncation estimate also applies to those unit
rotations. -/
def group (t : ℂ) (z : ℝ) (m j w : ℕ) : ℂ :=
  ((1+t^w)/(1+(z:ℂ)^w))^(2*j) *
    ((1+t^(2*w))/(1+(z:ℂ)^(2*w)))^(m-j)

lemma group_norm (t : ℂ) (z : ℝ) (ht : ‖t‖ = z) (m j w : ℕ) :
    ‖group t z m j w‖ ≤ 1 := by
  have hz : 0 ≤ z := ht ▸ norm_nonneg t
  have hf (v : ℕ) : ‖(1+t^v)/(1+(z:ℂ)^v)‖ ≤ 1 := by
    have he : (1+(z:ℂ)^v) = (↑(1+z^v):ℂ) := by push_cast; rfl
    rw [norm_div, he, Complex.norm_of_nonneg (show 0 ≤ 1+z^v by positivity)]
    exact (div_le_one (show 0 < 1+z^v by positivity)).mpr (factor_bound t z ht v)
  rw [group, norm_mul, norm_pow, norm_pow]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hf w) (2*j)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hf (2*w)) (m-j)
  simp only [one_pow] at h1 h2
  calc
    _ ≤ 1*‖(1+t^(2*w))/(1+(z:ℂ)^(2*w))‖^(m-j) :=
      mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg _) _)
    _ ≤ 1 := by simpa only [one_mul] using h2

lemma literal_local (t : ℂ) (z : ℝ) (hz : 0 ≤ z) (m j w : ℕ) (hj : j ≤ m) :
    (↑((1+z^w)^(2*m)):ℂ)*cw (tiltRatio z) (group t z) m j w =
      (1+t^w)^(2*j)*(1+t^(2*w))^(m-j) := by
  simp only [cw, group, tiltRatio, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_one]
  let A : ℂ := 1+(z:ℂ)^w
  let B : ℂ := 1+(z:ℂ)^(2*w)
  let U : ℂ := 1+t^w
  let V : ℂ := 1+t^(2*w)
  have hA : A ≠ 0 := by
    dsimp [A]
    exact_mod_cast (show (1+z^w:ℝ) ≠ 0 by positivity)
  have hB : B ≠ 0 := by
    dsimp [B]
    exact_mod_cast (show (1+z^(2*w):ℝ) ≠ 0 by positivity)
  change A^(2*m)*((B/A^2)^(m-j)*((U/A)^(2*j)*(V/B)^(m-j))) =
    U^(2*j)*V^(m-j)
  have hu : A*(U/A) = U := by rw [mul_comm, div_mul_cancel₀ _ hA]
  have hb : A^2*(B/A^2) = B := by rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hA)]
  have hv : B*(V/B) = V := by rw [mul_comm, div_mul_cancel₀ _ hB]
  calc
    _ = (A*(U/A))^(2*j)*((A^2*(B/A^2))*(V/B))^(m-j) := by
      rw [show 2*m=2*j+2*(m-j) by omega, pow_add, pow_mul A 2 (m-j)]
      simp only [mul_pow]
      ring
    _ = _ := by rw [hu,hb,hv]

private lemma evalC_X_here (t : ℂ) : evalC t X = t :=
  Polynomial.eval₂_X _ _

theorem literal_full (t : ℂ) (z : ℝ) (hz : 0 ≤ z) (d m a w : ℕ) (ha : a ≤ m) :
    (↑(baseMass z d m w):ℂ)*fullC (tiltRatio z) (group t z) d m a w =
      evalC t (paths d m a w) := by
  induction d generalizing m a w with
  | zero => simp [baseMass, fullC, paths]
  | succ d ih =>
    simp only [baseMass, fullC, paths, map_sum, map_mul, map_pow, map_add,
      map_one, evalC_X_here, Complex.ofReal_mul, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m := by have := mem_range.mp hj; omega
    rw [← ih (m/2) (j/2) (2*w) (by omega), ← literal_local t z hz m j w hjm]
    ring

lemma base_pos (z : ℝ) (hz : 0 ≤ z) (d m w : ℕ) : 0 < baseMass z d m w := by
  induction d generalizing m w with
  | zero => simp [baseMass]
  | succ d ih =>
    rw [baseMass]
    exact mul_pos (by positivity) (ih _ _)

/-- Exact connection to the protected literal polynomial path expansion,
not a surrogate normalized characteristic function. -/
theorem literal_normalized (t : ℂ) (z : ℝ) (hz : 0 ≤ z) (d m a w : ℕ) (ha : a ≤ m) :
    evalC t (paths d m a w)/(↑(evalR z (paths d m a w)):ℂ) =
      fullC (tiltRatio z) (group t z) d m a w/(↑(mass (tiltRatio z) d m a w):ℂ) := by
  have hB : (↑(baseMass z d m w):ℂ) ≠ 0 := by
    exact_mod_cast (base_pos z hz d m w).ne'
  rw [← literal_full t z hz d m a w ha, eval_paths z hz d m a w ha, Complex.ofReal_mul]
  exact mul_div_mul_left _ _ hB

theorem literal_conditional_suffix_error (lam : ℝ) (hlam : 0 ≤ lam) (t : ℂ)
    (ht : ‖t‖ = Real.exp (-lam)) (d m a w : ℕ)
    (ha : a ≤ m) (hstart : m-a ≤ 32) (hd : d ≤ 10)
    (hN : (m:ℝ)*(w:ℝ)*lam ≤ 48) :
    let z := Real.exp (-lam)
    ‖evalC t (paths d m a w)/(↑(evalR z (paths d m a w)):ℂ) -
      cutC (tiltRatio z) (group t z) d m a w/
        (↑(cutMass (tiltRatio z) d m a w):ℂ)‖ ≤ (1:ℝ)/500000 := by
  dsimp only
  let z := Real.exp (-lam)
  have hz : 0 ≤ z := (Real.exp_pos _).le
  have hr : ∀ v, 0 < tiltRatio z v := by intro v; unfold tiltRatio; positivity
  have hcap : ((m*w:ℕ):ℝ)*lam ≤ 48 := by simpa only [Nat.cast_mul] using hN
  rw [literal_normalized t z hz d m a w ha]
  exact normalized_cut_error (tiltRatio z) hr (m*w)
    (literal_ratio_budget lam hlam (m*w) hcap) (group t z)
    (group_norm t z ht) d m a w ha hstart le_rfl hd

end

#print axioms cut_loss
#print axioms normalized_cut_error
#print axioms literal_ratio_budget
#print axioms literal_conditional_suffix_error

end Swarm.BBFM7.CoarseSuffixTruncation
