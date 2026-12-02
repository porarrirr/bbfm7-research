import Swarm.Contributions.BBFM7FoldedComparison
import Mathlib.Tactic

/-! Scalar power-concavity comparison at a matched (or approximated)
adjacent ratio. The argument uses an explicit error bound, not a
formal limit of the output coefficient sequences. -/

namespace BBFM7.FoldedComparison

open BinaryRealSign

def pcExpr (p a b c : ℝ) : ℝ :=
  (p + 1) * b^2 - b * (a + c) - (p - 1) * a * c

noncomputable def ratioBound (p r : ℝ) : ℝ := ((p + 1) * r - 1) / (r + p - 1)

theorem pc_iff_ratio (p a b c : ℝ) (hp : 1 ≤ p)
    (ha : 0 < a) (hb : 0 < b) :
    0 ≤ pcExpr p a b c ↔ c / b ≤ ratioBound p (b / a) := by
  have hd : 0 < b + (p - 1) * a := by
    have : 0 ≤ (p - 1) * a := mul_nonneg (sub_nonneg.mpr hp) ha.le
    linarith
  have hr : 0 < b / a + p - 1 := by
    have := div_pos hb ha
    linarith
  have he : ratioBound p (b / a) =
      ((p + 1) * b - a) / (b + (p - 1) * a) := by
    unfold ratioBound
    field_simp [ne_of_gt ha, ne_of_gt hd, ne_of_gt hr]
    ring
  rw [he, div_le_div_iff₀ hb hd]
  unfold pcExpr
  constructor <;> intro h <;> linarith only [h]

theorem ratio_difference_identity (p r s : ℝ) (hp : 1 ≤ p)
    (hr : 0 < r) (hs : 0 < s) :
    (ratioBound p s - ratioBound p r) * (s + p - 1) * (r + p - 1) =
      p^2 * (s - r) := by
  have h1 : s + p - 1 ≠ 0 := by linarith
  have h2 : r + p - 1 ≠ 0 := by linarith
  unfold ratioBound
  field_simp [h1,h2]
  ring

/-- A quantitative form of continuity and monotonicity of the extremal
ratio recurrence on the positive domain. -/
theorem ratio_difference_bound (p r s : ℝ) (hp : 1 ≤ p)
    (hr : 0 < r) (hrs : r ≤ s) :
    (ratioBound p s - ratioBound p r) * r^2 ≤ p^2 * (s - r) := by
  have hs : 0 < s := hr.trans_le hrs
  have h1 : 0 < s + p - 1 := by linarith
  have h2 : 0 < r + p - 1 := by linarith
  have hD := mul_pos h1 h2
  have hid := ratio_difference_identity p r s hp hr hs
  have hne : 0 ≤ ratioBound p s - ratioBound p r := by
    have hnon : 0 ≤ p^2 * (s - r) := mul_nonneg (sq_nonneg p) (sub_nonneg.mpr hrs)
    by_contra! hlt
    have hneg := mul_neg_of_neg_of_pos hlt hD
    have he : (ratioBound p s - ratioBound p r) * ((s + p - 1) * (r + p - 1)) =
        p^2 * (s - r) := by
      rw [← mul_assoc, hid]
    rw [he] at hneg
    linarith only [hneg, hnon]
  have hprod : r^2 ≤ (s + p - 1) * (r + p - 1) := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) hr.le h1.le
  calc
    _ ≤ (ratioBound p s - ratioBound p r) * ((s + p - 1) * (r + p - 1)) :=
      mul_le_mul_of_nonneg_left hprod hne
    _ = _ := by rw [← mul_assoc, hid]

/-- If arbitrarily close larger adjacent reference ratios are available,
then scalar comparison intervals and PC of the reference sequences force
PC of the target. This handles equality plateaus without assuming that
weak ratio descent forces a strict sign change. -/
theorem pc_of_nearby_references (p : ℝ) (F : ℤ → ℝ) (k : ℤ)
    (hp : 1 ≤ p) (hFa : 0 < F (k - 1)) (hFb : 0 < F k)
    (hprofiles : ∀ ε : ℝ, 0 < ε → ∃ G : ℤ → ℝ,
      0 < G (k - 1) ∧ 0 < G k ∧ 0 < G (k + 1) ∧
      0 ≤ pcExpr p (G (k - 1)) (G k) (G (k + 1)) ∧
      F k / F (k - 1) < G k / G (k - 1) ∧
      G k / G (k - 1) < F k / F (k - 1) + ε ∧
      (∀ a : ℝ, PositiveInterval (fun i => F i - a * G i))) :
    0 ≤ pcExpr p (F (k - 1)) (F k) (F (k + 1)) := by
  rw [pc_iff_ratio p _ _ _ hp hFa hFb]
  by_contra! hbad
  let r := F k / F (k - 1)
  let δ := F (k + 1) / F k - ratioBound p r
  have hr : 0 < r := div_pos hFb hFa
  have hδ : 0 < δ := sub_pos.mpr hbad
  have hp0 : 0 < p := by linarith
  let ε := δ * r^2 / (2 * p^2)
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  obtain ⟨G,hGa,hGb,hGc,hGpc,hlo,hhi,hinterval⟩ := hprofiles ε hε
  let s := G k / G (k - 1)
  have hrs : r < s := hlo
  have hsr : s - r < ε := by
    change s < r + ε at hhi
    linarith only [hhi]
  have hdrop : F k * G (k - 1) < F (k - 1) * G k := by
    have he := (div_lt_div_iff₀ hFa hGa).1 hlo
    simpa only [mul_comm] using he
  have hnext := ratio_drop_of_intervals F G k hGa hGb hGc hinterval hdrop
  have hnext' : F (k + 1) * G k ≤ G (k + 1) * F k := by
    rw [mul_comm (G (k + 1)) (F k)]
    exact hnext
  have hratio : F (k + 1) / F k ≤ G (k + 1) / G k :=
    (div_le_div_iff₀ hFb hGb).2 hnext'
  have hG := (pc_iff_ratio p _ _ _ hp hGa hGb).1 hGpc
  have hbound : F (k + 1) / F k ≤ ratioBound p s := hratio.trans hG
  have hδbound : δ ≤ ratioBound p s - ratioBound p r := by
    dsimp [δ]
    linarith only [hbound]
  have hprod := mul_le_mul_of_nonneg_right hδbound (sq_nonneg r)
  have hdiff := ratio_difference_bound p r s hp hr hrs.le
  have hupper := mul_lt_mul_of_pos_left hsr (sq_pos_of_pos hp0)
  have he : p^2 * ε = δ * r^2 / 2 := by
    dsimp [ε]
    field_simp [ne_of_gt hp0]
  rw [he] at hupper
  have hpositive : 0 < δ * r^2 := mul_pos hδ (sq_pos_of_pos hr)
  linarith only [hprod,hdiff,hupper,hpositive]

end BBFM7.FoldedComparison
