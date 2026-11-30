import Swarm.Contributions.BBFM7PositiveCore
import BBFM.Binary.LogConcavity.PowerConcavityPolynomial

open Polynomial BinaryResearch BinaryShape BinaryPowerClosure

namespace Swarm.BBFM7.PositiveCore

/-- Uniform relative Turan margin. The factor M is allowed to grow with
the degree; the sparse error will be absorbed by the partition count. -/
def Margin (M : ℤ) (f : ℤ → ℤ) : Prop :=
  ∀ z, f z ^ 2 ≤ M * (f z ^ 2 - f (z - 1) * f (z + 1))

lemma margin_lc {M : ℤ} {f : ℤ → ℤ} (hM : 1 ≤ M) (h : Margin M f)
    (z : ℤ) : f (z - 1) * f (z + 1) ≤ f z ^ 2 := by
  by_contra! hc
  have hp := mul_neg_of_pos_of_neg (show 0 < M by omega)
    (show f z ^ 2 - f (z - 1) * f (z + 1) < 0 by omega)
  exact (not_lt_of_ge ((sq_nonneg (f z)).trans (h z))) hp

lemma cross_four {a b c d : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : a * c ≤ b ^ 2) (h2 : b * d ≤ c ^ 2)
    (hpos : 0 < a → 0 < d → 0 < b ∧ 0 < c) : a * d ≤ b * c := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul]
    exact mul_nonneg hb hc
  by_cases hd0 : d = 0
  · rw [hd0, mul_zero]
    exact mul_nonneg hb hc
  obtain ⟨hb', hc'⟩ := hpos (by omega) (by omega)
  have hbc := mul_pos hb' hc'
  have hp := mul_le_mul h1 h2 (mul_nonneg hb hd) (sq_nonneg b)
  have he : (a * d) * (b * c) ≤ (b * c) * (b * c) := by
    nlinarith only [hp]
  by_contra! h
  exact (not_lt_of_ge he) (mul_lt_mul_of_pos_right h hbc)

/-- Relative margins survive ordinary Bernoulli convolution, with a factor
of at most two, including the ends of the positive support. -/
theorem margin_bernoulli {M lo hi : ℤ} {f : ℤ → ℤ}
    (hM : 1 ≤ M) (hs : IntervalPositive f lo hi) (h : Margin M f) :
    Margin (2 * M) (bernoulli f) := by
  intro z
  let a := f (z - 1 - 1)
  let b := f (z - 1)
  let c := f z
  let d := f (z + 1)
  have he : z - 1 + 1 = z := by omega
  have h1 := h (z - 1)
  rw [he] at h1
  change b ^ 2 ≤ M * (b ^ 2 - a * c) at h1
  have h2 := h z
  change c ^ 2 ≤ M * (c ^ 2 - b * d) at h2
  have hL := margin_lc hM h (z - 1)
  rw [he] at hL
  change a * c ≤ b ^ 2 at hL
  have hR : b * d ≤ c ^ 2 := margin_lc hM h z
  have hcross : a * d ≤ b * c := by
    apply cross_four (hs.2.1 _) (hs.2.1 _) (hs.2.1 _) (hs.2.1 _) hL hR
    intro ha hd
    have ha' := (hs.2.2 (z - 1 - 1)).mp ha
    have hd' := (hs.2.2 (z + 1)).mp hd
    exact ⟨(hs.2.2 (z - 1)).mpr (by omega), (hs.2.2 z).mpr (by omega)⟩
  have hnon := mul_nonneg (show 0 ≤ M by omega)
    (show 0 ≤ b * c - a * d by omega)
  simp only [bernoulli, show z + 1 - 1 = z by omega]
  change (b + c) ^ 2 ≤ 2 * M * ((b + c) ^ 2 - (a + b) * (c + d))
  nlinarith only [h1, h2, hnon, sq_nonneg (b - c)]

theorem margin_binomial_two (P : ℤ[X]) (lo hi M : ℤ)
    (hM : 1 ≤ M) (hs : IntervalPositive (intCoeff P) lo hi)
    (h : Margin M (intCoeff P)) :
    Margin (4 * M) (intCoeff ((1 + X) ^ 2 * P)) := by
  have hf : intCoeff ((1 + X) * P) = bernoulli (intCoeff P) :=
    funext (intCoeff_bernoulli P)
  have hfirst : Margin (2 * M) (intCoeff ((1 + X) * P)) := by
    rw [hf]
    exact margin_bernoulli hM hs h
  have hsecond := margin_bernoulli (show 1 ≤ 2 * M by omega)
    (bernoulli_polynomial_interval P lo hi hs) hfirst
  rw [← show intCoeff ((1 + X) * ((1 + X) * P)) =
    bernoulli (intCoeff ((1 + X) * P)) from funext (intCoeff_bernoulli _)] at hsecond
  simpa only [show 2 * (2 * M) = 4 * M by ring, pow_two, mul_assoc] using hsecond

/-- A pointwise relative perturbation bound suffices. No concavity or
unimodality is assumed for the added error. -/
theorem absorb_sparse_error (B M l f r u v w : ℤ)
    (hM : 1 ≤ M) (hB : 2 * M ≤ B)
    (hl : 0 ≤ l) (hf : 0 ≤ f) (hr : 0 ≤ r)
    (_hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hleft : B * u ≤ l + u) (hright : B * w ≤ r + w)
    (hcurv : f ^ 2 ≤ M * (f ^ 2 - l * r)) :
    (l + u) * (r + w) ≤ (f + v) ^ 2 := by
  have hB' : 0 ≤ B - 1 := by omega
  have hL : (B - 1) * (l + u) ≤ B * l := by nlinarith only [hleft]
  have hR : (B - 1) * (r + w) ≤ B * r := by nlinarith only [hright]
  have hprod := mul_le_mul hL hR (mul_nonneg hB' (add_nonneg hr hw))
    (mul_nonneg (show 0 ≤ B by omega) hl)
  have hscaled := mul_le_mul_of_nonneg_left hprod (show 0 ≤ M by omega)
  have hbudget : M * (l * r) ≤ (M - 1) * f ^ 2 := by
    nlinarith only [hcurv]
  have hbudget' := mul_le_mul_of_nonneg_left hbudget (sq_nonneg B)
  have hfactor : (M - 1) * B ^ 2 ≤ M * (B - 1) ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ B by omega) (show 0 ≤ B - 2 * M by omega), hM]
  have hfactor' := mul_le_mul_of_nonneg_right hfactor (sq_nonneg f)
  have hmid : f ^ 2 ≤ (f + v) ^ 2 := by
    nlinarith only [mul_nonneg hf hv, sq_nonneg v]
  have hmid' := mul_le_mul_of_nonneg_left hmid
    (mul_nonneg (show 0 ≤ M by omega) (sq_nonneg (B - 1)))
  have hfinal : (M * (B - 1) ^ 2) * ((l + u) * (r + w)) ≤
      (M * (B - 1) ^ 2) * (f + v) ^ 2 := by
    nlinarith only [hscaled, hbudget', hfactor', hmid']
  have hpositive : 0 < M * (B - 1) ^ 2 :=
    mul_pos (by omega) (pow_pos (by omega) _)
  by_contra! hbad
  exact (not_lt_of_ge hfinal) (mul_lt_mul_of_pos_left hbad hpositive)

lemma double_coeff (P : ℤ[X]) (z : ℤ) :
    intCoeff ((1 + X) ^ 2 * P) z =
      intCoeff P z + 2 * intCoeff P (z - 1) + intCoeff P (z - 2) := by
  rw [show (1 + X : ℤ[X]) ^ 2 * P = (1 + X) * ((1 + X) * P) by ring]
  simp only [intCoeff_one_add_X_mul, show z - 1 - 1 = z - 2 by ring]
  ring

/-- The positive double quotient has contiguous positive support. The
last source block fills the support, while the exact identity bounds it. -/
theorem core_interval (m : ℕ) (hm : 2 ≤ m) :
    IntervalPositive (intCoeff (core m)) 0 (2 * (center (2 * m) : ℤ) - 2) := by
  have hc := center_double m
  let D := 2 * center (2 * m) - 2
  have hd : (D : ℤ) = 2 * (center (2 * m) : ℤ) - 2 := by dsimp [D]; omega
  have hpos : ∀ k : ℕ, k ≤ D → 0 < (core m).coeff k := by
    intro k hk
    let G : ℤ[X] := (1 + X) ^ (2 * m - 2) * (numB m).comp (X ^ 2)
    have hGshape : HasShape G D := by
      have hs := binomial_comp_square_shape (numB m) (2 * center m) (2 * m - 2)
        (by omega) (numB_shape m hm)
      have he : 2 * (2 * center m) + (2 * m - 2) = D := by dsimp [D]; omega
      rw [he] at hs
      exact hs
    have hG0 : 0 < G.coeff 0 := by
      dsimp [G]
      rw [mul_coeff_zero, coeff_one_add_X_pow, comp_square_coeff]
      simp [numB_coeff_zero, b_pos]
    have hGp := shape_coeff_pos G D hGshape hG0 k hk
    have hm' : m - 1 + 1 = m := by omega
    have he : core m = jump (m - 1) * core (m - 1) + G := by
      conv_lhs => rw [← hm', core]
      rw [hm', show 2 * (m - 1) = 2 * m - 2 by omega]
    rw [he, coeff_add]
    exact add_pos_of_nonneg_of_pos
      (coeff_mul_nonneg _ _ (fun i => (jump_coeff_bounded (m - 1) i).1)
        (core_nn (m - 1)) k) hGp
  have hzero : ∀ k : ℕ, D < k → (core m).coeff k = 0 := by
    intro k hk
    have hn := (numB_shape (2 * m) (by omega)).support (k + 2) (by dsimp [D] at hk; omega)
    rw [core_identity, coeff_add] at hn
    have he := double_coeff (core m) ((k : ℤ) + 2)
    have hidx : (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) := by omega
    rw [show (k : ℤ) + 2 - 1 = ((k + 1 : ℕ) : ℤ) by omega,
      show (k : ℤ) + 2 - 2 = (k : ℤ) by omega, hidx,
      intCoeff_nat, intCoeff_nat, intCoeff_nat, intCoeff_nat] at he
    rw [he] at hn
    linarith only [hn, zeroBlock_nn (2 * m) (k + 2), core_nn m (k + 2),
      core_nn m (k + 1), core_nn m k]
  rw [← hd]
  refine ⟨by omega, intCoeff_nonneg _ (core_nn m), ?_⟩
  intro z
  by_cases hz : 0 ≤ z
  · have he : ((z.toNat : ℕ) : ℤ) = z := by omega
    rw [← he, intCoeff_nat]
    constructor
    · intro hp
      refine ⟨by omega, ?_⟩
      by_contra! h
      have h0 := hzero z.toNat (by omega)
      omega
    · intro h
      exact hpos _ (by omega)
  · simp only [intCoeff, ite_eq_right hz]
    omega

/-- Reduction to a relative margin on the positive core. Neither signed
center correction nor reverse smoothing is needed in the implication. -/
theorem source_lc_of_core_margin (m : ℕ) (hm : 2 ≤ m) (M : ℤ)
    (hM : 1 ≤ M) (hb : 8 * M ≤ b (2 * m))
    (h : Margin M (intCoeff (core m))) :
    CoeffLogConcave (numB (2 * m)) := by
  let F : ℤ[X] := (1 + X) ^ 2 * core m
  have hF : NN F := coeff_mul_nonneg _ _ (nn_bin _) (core_nn m)
  have hmargin : Margin (4 * M) (intCoeff F) :=
    margin_binomial_two (core m) _ _ M hM (core_interval m hm) h
  intro k hk
  have hleft := count_dominates_zeroBlock (2 * m) (k - 1)
  have hright := count_dominates_zeroBlock (2 * m) (k + 1)
  rw [core_identity, coeff_add] at hleft hright
  have hc := hmargin (k : ℤ)
  rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
    show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega,
    intCoeff_nat, intCoeff_nat, intCoeff_nat] at hc
  have hres := absorb_sparse_error (b (2 * m)) (4 * M)
    (F.coeff (k - 1)) (F.coeff k) (F.coeff (k + 1))
    ((zeroBlock (2 * m)).coeff (k - 1)) ((zeroBlock (2 * m)).coeff k)
    ((zeroBlock (2 * m)).coeff (k + 1))
    (by omega) (by omega) (hF _) (hF _) (hF _)
    (zeroBlock_nn _ _) (zeroBlock_nn _ _) (zeroBlock_nn _ _)
    (by simpa only [add_comm] using hleft)
    (by simpa only [add_comm] using hright) hc
  rw [core_identity, coeff_add, coeff_add, coeff_add]
  simpa only [add_comm] using hres

end Swarm.BBFM7.PositiveCore
