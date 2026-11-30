import BBFM.Binary.Results
import BBFM.Binary.GeometricLC
import BBFM.Binary.GeometricShape
import BBFM.Binary.PowerConcavity
import Swarm.Contributions.BBFM7Reduction

open Polynomial BinaryShape BinaryResearch

namespace Swarm.BBFM7.OneSidedRatio

/-!
A one-sided recurrence criterion. The right coefficient of the geometric
summand can be eliminated entirely using its existing LC hypothesis.
Unlike a mixed-PC criterion, the total cap spends the smoothing self-defect
as well, and does not require a separate smoothing LC theorem.
-/

/-- A sufficient mixed-LC criterion using only five of the six coefficients. -/
def CrossCap (a b d e f : ℤ) : Prop :=
  a ^ 2 * f + d * b ^ 2 ≤ 2 * a * b * e

/-- The sharper full-sum cap obtained by saturating c = b²/a. -/
def TotalCap (a b d e f : ℤ) : Prop :=
  (a + d) * (b ^ 2 + a * f) ≤ a * (b + e) ^ 2

theorem total_defect_identity (a b c d e f : ℤ) :
    a * ((b + e)^2 - (a + d)*(c + f)) =
      (a + d)*(b^2 - a*c) +
        (a*(b + e)^2 - (a + d)*(b^2 + a*f)) := by
  ring

theorem square_cross_identity (a b d e f : ℤ) :
    b^2*(e^2-d*f) - (a*f-b*e)^2 =
      f*(2*a*b*e-a^2*f-d*b^2) := by
  ring

/-- Exact square-discrepancy form; the geometric right coefficient is absent. -/
theorem crossCap_iff_square (a b d e f : ℤ) (hf : 0 < f) :
    CrossCap a b d e f ↔ (a*f-b*e)^2 ≤ b^2*(e^2-d*f) := by
  unfold CrossCap
  constructor
  · intro h
    have ht := mul_nonneg hf.le (show 0 ≤ 2*a*b*e-a^2*f-d*b^2 by linarith)
    rw [← square_cross_identity] at ht
    exact sub_nonneg.mp ht
  · intro h
    have ht : 0 ≤ f*(2*a*b*e-a^2*f-d*b^2) := by
      rw [← square_cross_identity]
      exact sub_nonneg.mpr h
    have hh := nonneg_of_mul_nonneg_right ht hf
    linarith

theorem cross_of_crossCap (a b c d e f : ℤ)
    (ha : 0 < a) (hd : 0 ≤ d) (hA : a*c ≤ b^2)
    (hcap : CrossCap a b d e f) :
    a*f + d*c ≤ 2*b*e := by
  unfold CrossCap at hcap
  have hi : a*(2*b*e-a*f-d*c) =
      (2*a*b*e-a^2*f-d*b^2) + d*(b^2-a*c) := by ring
  have hh : 0 ≤ a*(2*b*e-a*f-d*c) := by
    rw [hi]
    exact add_nonneg (by linarith) (mul_nonneg hd (sub_nonneg.mpr hA))
  have ht := nonneg_of_mul_nonneg_right hh ha
  linarith

/-- The total cap is weaker than requiring both CrossCap and smoothing LC. -/
theorem totalCap_of_crossCap (a b d e f : ℤ)
    (ha : 0 ≤ a) (hB : d*f ≤ e^2) (hcap : CrossCap a b d e f) :
    TotalCap a b d e f := by
  unfold CrossCap at hcap
  unfold TotalCap
  nlinarith only [hcap, mul_nonneg ha (sub_nonneg.mpr hB)]

/-- No independent log-concavity premise on the second summand is needed. -/
theorem lc_add_of_totalCap (a b c d e f : ℤ)
    (ha : 0 < a) (hd : 0 ≤ d) (hA : a*c ≤ b^2)
    (hcap : TotalCap a b d e f) :
    (a+d)*(c+f) ≤ (b+e)^2 := by
  unfold TotalCap at hcap
  have hh : 0 ≤ a*((b+e)^2-(a+d)*(c+f)) := by
    rw [total_defect_identity]
    exact add_nonneg (mul_nonneg (add_nonneg ha.le hd) (sub_nonneg.mpr hA))
      (sub_nonneg.mpr hcap)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh ha)

/-- For quantitative curvature, the same elimination uses the exact
fractional-linear right cap, at any chosen input parameter q. -/
def pcDen (q a b : ℤ) : ℤ := b+(q-1)*a
def pcTop (q a b : ℤ) : ℤ := b*((q+1)*b-a)

def PCTotalCap (p q a b d e f : ℤ) : Prop :=
  (pcDen q a b)*(pcTop p (a+d) (b+e)-pcDen p (a+d) (b+e)*f) ≥
    pcDen p (a+d) (b+e)*pcTop q a b

theorem pc_add_of_totalCap (p q a b c d e f : ℤ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 < b)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hA : PowerConcaveAt q a b c)
    (hcap : PCTotalCap p q a b d e f) :
    PowerConcaveAt p (a+d) (b+e) (c+f) := by
  have hL : 0 < pcDen q a b := by
    unfold pcDen
    exact add_pos_of_pos_of_nonneg hb (mul_nonneg (by omega) ha)
  have hT : 0 ≤ pcDen p (a+d) (b+e) := by
    unfold pcDen
    exact add_nonneg (add_nonneg hb.le he)
      (mul_nonneg (by omega) (add_nonneg ha hd))
  have hA' : c*pcDen q a b ≤ pcTop q a b := by
    simpa only [pcDen, pcTop] using (powerConcaveAt_iff q a b c).mp hA
  have h1 := mul_le_mul_of_nonneg_left hA' hT
  unfold PCTotalCap at hcap
  have hh : 0 ≤ pcDen q a b *
      (pcTop p (a+d) (b+e)-(c+f)*pcDen p (a+d) (b+e)) := by
    nlinarith only [h1, hcap]
  have hz := nonneg_of_mul_nonneg_right hh hL
  apply (powerConcaveAt_iff p (a+d) (b+e) (c+f)).mpr
  simpa only [pcTop, pcDen] using sub_nonneg.mp hz

/-- The scalar interval proof pays the mixed term at the first coefficient
without needing any curvature estimate on the geometric right coefficient. -/
theorem edge_crossCap (m a b d e f : ℤ) (hm : 2 ≤ m)
    (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hlo : m*a ≤ b) (hhi : b ≤ 2*m*a)
    (he : e = (2*m+2)*d) (hf : f ≤ 2*(m+1)^2*d) :
    CrossCap a b d e f := by
  have h2 : 0 ≤ (3*m+4)*a-b := by
    nlinarith only [hhi, mul_nonneg (show 0 ≤ m+4 by omega) ha]
  have hprod := mul_nonneg (sub_nonneg.mpr hlo) h2
  have hgap : 0 ≤ m^2-2 := by
    nlinarith only [mul_nonneg (show 0 ≤ m-2 by omega) (show 0 ≤ m+2 by omega)]
  have hmain : b^2+2*(m+1)^2*a^2 ≤ 2*(2*m+2)*a*b := by
    nlinarith only [hprod, mul_nonneg hgap (sq_nonneg a)]
  have hscale := mul_le_mul_of_nonneg_left hmain hd
  have hscaleF := mul_le_mul_of_nonneg_left hf (sq_nonneg a)
  unfold CrossCap
  rw [he]
  nlinarith only [hscale, hscaleF]

lemma first_ratio_lower (m : ℕ) :
    (m : ℤ)*(numB (2*m)).coeff 0 ≤ (numB (2*m)).coeff 1 := by
  rw [numB_coeff_zero, b_even_sum, coeff_one_moment]
  have h := BinaryMoments.mean_ge_half m (fun j => (BinaryResearch.b j : ℝ))
    (by
      intro i j hij
      dsimp
      exact_mod_cast b_mono hij)
  dsimp [BinaryMoments.mass, BinaryMoments.moment₁] at h
  exact_mod_cast h

/-- Unconditional actual source CrossCap at k=1 for m>=2. -/
theorem source_crossCap_edge (m : ℕ) (hm : 2 ≤ m) :
    let A := jump m * numB (2*m)
    let B := (1+X)^(2*m+2)*(numB (m+1)).comp (X^2)
    CrossCap (A.coeff 0) (A.coeff 1) (B.coeff 0) (B.coeff 1) (B.coeff 2) := by
  let A := jump m * numB (2*m)
  let B := (1+X)^(2*m+2)*(numB (m+1)).comp (X^2)
  change CrossCap (A.coeff 0) (A.coeff 1) (B.coeff 0) (B.coeff 1) (B.coeff 2)
  have hA0 : A.coeff 0 = (numB (2*m)).coeff 0 := by
    simp only [A, mul_coeff_zero, jump_coeff_zero, one_mul]
  have hA1 : A.coeff 1 = (numB (2*m)).coeff 1 := by
    simp [A, mul_coeff_one, jump_coeff_zero, jump_coeff_one]
  have hB0 : B.coeff 0 = BinaryResearch.b (m+1) := by
    norm_num [B, coeff_mul, coeff_one_add_X_pow,
      comp_square_coeff, numB_coeff_zero]
  have hB1 : B.coeff 1 = (2*(m:ℤ)+2)*BinaryResearch.b (m+1) := by
    dsimp [B]
    rw [coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
        ((1+X)^(2*m+2)).coeff i * ((numB (m+1)).comp (X^2)).coeff j]
    norm_num [Finset.sum_range_succ, coeff_one_add_X_pow, comp_square_coeff, numB_coeff_zero]
  have hB2 : B.coeff 2 =
      ((2*m+2).choose 2 : ℤ)*BinaryResearch.b (m+1)+(numB (m+1)).coeff 1 := by
    dsimp [B]
    rw [coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j =>
        ((1+X)^(2*m+2)).coeff i * ((numB (m+1)).comp (X^2)).coeff j]
    norm_num [Finset.sum_range_succ, coeff_one_add_X_pow, comp_square_coeff, numB_coeff_zero]; ring
  have hchoose : ((2*m+2).choose 2 : ℤ) = (m+1:ℤ)*(2*m+1) := by
    have hh : (2*m+2).choose 2 = (m+1)*(2*m+1) := by
      rw [Nat.choose_two_right, show 2*m+2-1=2*m+1 by omega]
      rw [show (2*m+2)*(2*m+1)=2*((m+1)*(2*m+1)) by ring]
      omega
    exact_mod_cast hh
  apply edge_crossCap (m:ℤ) _ _ _ _ _ (by omega)
  · rw [hA0]
    exact numB_nonneg _ _
  · rw [hB0]
    exact b_nonneg _
  · rw [hA0,hA1]
    exact first_ratio_lower m
  · rw [hA0,hA1]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using numB_first_ratio_bound (2*m)
  · rw [hB0]
    exact hB1
  · rw [hB2,hchoose,hB0]
    have hb := numB_first_ratio_bound (m+1)
    rw [numB_coeff_zero] at hb
    push_cast at hb
    nlinarith only [hb]

/-- The remaining source-specific inequality has only five coefficients.
The known first edge is excluded. -/
def SourceTotalCap (m : ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ center (2*m+2) →
    let A := jump m * numB (2*m)
    let B := (1+X)^(2*m+2)*(numB (m+1)).comp (X^2)
    TotalCap (A.coeff (k-1)) (A.coeff k) (B.coeff (k-1))
      (B.coeff k) (B.coeff (k+1))

/-- The separate smoothing LC and ordinary mixed-LC hypotheses can both
be replaced by SourceTotalCap. Geometric LC is supplied by residual LC. -/
theorem source_lc_of_totalCap (m : ℕ) (hm : 49 ≤ m)
    (hR : CoeffLogConcave (residual (2*m)))
    (hcap : SourceTotalCap m) :
    CoeffLogConcave (numB (2*m+2)) := by
  have hshape := numB_shape (2*m+2) (by omega)
  apply logconcave_of_symmetric_lower _ (center (2*m+2)) hshape.support hshape.symm
  intro k hk hkc
  by_cases h1 : k = 1
  · subst k
    simpa using numB_first_edge (2*m+2)
  let A := jump m * numB (2*m)
  let B := (1+X)^(2*m+2)*(numB (m+1)).comp (X^2)
  have hsh := source_recurrence_summands_shape m hm
  have hAzero : 0 < A.coeff 0 := by
    rw [show A.coeff 0 = (numB (2*m)).coeff 0 by
      simp only [A, mul_coeff_zero, jump_coeff_zero, one_mul]]
    exact numB_coeff_pos _ (by omega) 0 (by omega)
  have ha : 0 < A.coeff (k-1) :=
    BinaryLC.shape_positive A _ hsh.1 hAzero _ (by omega)
  have hd : 0 ≤ B.coeff (k-1) := hsh.2.nonneg _
  have hAlc : A.coeff (k-1)*A.coeff (k+1) ≤ A.coeff k^2 :=
    geometric_source_logconcave m hm hR k hk
  have h := lc_add_of_totalCap _ _ _ _ _ _ ha hd hAlc (hcap k (by omega) hkc)
  rw [numB_even_recurrence m]
  simp only [coeff_add]
  exact h

/-- Conditional endpoint only: the finite bases, all residual LC and the
five-coefficient source cap remain explicit independent premises. -/
theorem conjecture_of_residual_and_totalCap
    (hsmall : ∀ m : ℕ, 3 ≤ m → m ≤ 49 → CoeffLogConcave (numB (2*m)))
    (hR : ∀ m : ℕ, 49 ≤ m → CoeffLogConcave (residual (2*m)))
    (hcap : ∀ m : ℕ, 49 ≤ m → SourceTotalCap m) :
    BBFM.RevisedConjecture7 := by
  apply Swarm.BBFM7.evenParametersSuffice
  intro m hm
  by_cases hs : m ≤ 49
  · exact hsmall m hm hs
  · have ht : 49 ≤ m-1 := by omega
    have h := source_lc_of_totalCap (m-1) ht (hR _ ht) (hcap _ ht)
    rw [show 2*(m-1)+2 = 2*m by omega] at h
    exact h

end Swarm.BBFM7.OneSidedRatio
