import BBFM.Binary.Results
import BBFM.Binary.RefinementSmoothing
import BBFM.Binary.GeometricLC
import BBFM.Binary.LogConcavity.PowerConcavityReflection

open Polynomial BinaryShape BinaryResearch

namespace Swarm.BBFM7.CrossBudget

def den (p a b : ℤ) : ℤ := b+(p-1)*a
def top (p a b : ℤ) : ℤ := b*((p+1)*b-a)
def defect (p a b c : ℤ) : ℤ := top p a b-c*den p a b

lemma pc_iff (p a b c : ℤ) :
    PowerConcaveAt p a b c ↔ c*den p a b ≤ top p a b :=
  powerConcaveAt_iff p a b c

lemma den_pos (p a b : ℤ) (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) :
    0 < den p a b :=
  add_pos_of_pos_of_nonneg hb (mul_nonneg (by omega) ha)

/-- Exact parameter slack, with no estimate on the right coefficient. -/
theorem parameter_slack_identity (p q a b c : ℤ) :
    defect p a b c * den q a b =
      defect q a b c * den p a b + (p-q)*b*(b-a)^2 := by
  unfold defect den top
  ring

/-- The full sum, rather than just its bilinear mixed term, has this budget. -/
theorem sum_defect_identity (p a b c A B C : ℤ) :
    defect p (a+A) (b+B) (c+C) * den p a b * den p A B =
      (den p a b+den p A B) *
        (defect p a b c*den p A B+defect p A B C*den p a b) -
      p^2*(p-1)*(a*B-A*b)^2 := by
  unfold defect den top
  ring

/-- Sharp sufficient budget using only the two left coefficient pairs and
    separate power bounds. In particular the target parameter can be larger
    than either input parameter. -/
def LeftBudget (p q r a b A B : ℤ) : Prop :=
  den p (a+A) (b+B) *
      (top q a b * den r A B + top r A B * den q a b) ≤
    top p (a+A) (b+B) * den q a b * den r A B

theorem pc_add_of_leftBudget (p q r a b c A B C : ℤ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (ha : 0 ≤ a) (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 < B)
    (hf : PowerConcaveAt q a b c) (hg : PowerConcaveAt r A B C)
    (hbudget : LeftBudget p q r a b A B) :
    PowerConcaveAt p (a+A) (b+B) (c+C) := by
  have hdq := den_pos q a b hq ha hb
  have hdr := den_pos r A B hr hA hB
  have hdp := den_pos p (a+A) (b+B) hp (add_nonneg ha hA) (add_pos hb hB)
  have hf' := (pc_iff q a b c).mp hf
  have hg' := (pc_iff r A B C).mp hg
  have hs : (c+C)*den q a b*den r A B ≤
      top q a b*den r A B+top r A B*den q a b := by
    calc
      _ = (c*den q a b)*den r A B+(C*den r A B)*den q a b := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hf' hdr.le)
        (mul_le_mul_of_nonneg_right hg' hdq.le)
  have hh : ((c+C)*den p (a+A) (b+B))*den q a b*den r A B ≤
      top p (a+A) (b+B)*den q a b*den r A B := by
    calc
      _ = den p (a+A) (b+B)*((c+C)*den q a b*den r A B) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hs hdp.le).trans hbudget
  exact (pc_iff p (a+A) (b+B) (c+C)).mpr
    ((mul_le_mul_iff_right₀ hdq).mp ((mul_le_mul_iff_right₀ hdr).mp hh))

/-- In an ordinarily concave region one may use parameter one. -/
def localParam (q a b c : ℤ) : ℤ := if a+c ≤ 2*b then 1 else q

lemma localParam_ge_one (q a b c : ℤ) (hq : 1 ≤ q) :
    1 ≤ localParam q a b c := by
  unfold localParam
  split_ifs <;> omega

lemma pc_localParam (q a b c : ℤ) (hb : 0 ≤ b)
    (h : PowerConcaveAt q a b c) :
    PowerConcaveAt (localParam q a b c) a b c := by
  unfold localParam
  split_ifs with hc
  · have hpos := mul_nonneg hb (show 0 ≤ 2*b-a-c by omega)
    unfold PowerConcaveAt
    nlinarith only [hpos]
  · exact h

theorem pc_add_of_adaptiveBudget (p q r a b c A B C : ℤ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (ha : 0 ≤ a) (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 < B)
    (hf : PowerConcaveAt q a b c) (hg : PowerConcaveAt r A B C)
    (hbudget : LeftBudget p (localParam q a b c) (localParam r A B C) a b A B) :
    PowerConcaveAt p (a+A) (b+B) (c+C) :=
  pc_add_of_leftBudget p _ _ a b c A B C hp
    (localParam_ge_one q a b c hq) (localParam_ge_one r A B C hr)
    ha hb hA hB (pc_localParam q a b c hb.le hf)
    (pc_localParam r A B C hB.le hg) hbudget

noncomputable def geom (m : ℕ) : ℤ[X] :=
  jump m * residual (2*m) + signedCorrection m

lemma residual_split (m : ℕ) :
    residual (2*m+2) = geom m + smoothing (m+1) := by
  rw [residual_recurrence, geom, smoothing, signedCorrection,
    show 2*(m+1)-1=2*m+1 by omega]
  ring

/-- The left boundary of the true geometric residual has two full units of
    ratio slack relative to the smoothing factor. -/
theorem geometric_edge_ratio (m : ℕ) (hm : 49 ≤ m) :
    (geom m).coeff 0 = b (2*m) ∧
    (geom m).coeff 1 ≤ (2*(m : ℤ)-1)*b (2*m) := by
  have hc := center_window (2*m) (by omega)
  have h0 := residual_coeff_zero (2*m) (by omega)
  have h1 := numB_coeff_off_center (2*m) 1 (by omega)
  have hr := intCoeff_one_add_X_mul (residual (2*m)) (1 : ℤ)
  norm_num [intCoeff, h0] at hr
  rw [← h1] at hr
  have hb := numB_first_ratio_bound (2*m)
  push_cast at hb
  constructor
  · rw [geom, coeff_add, signedCorrection_coeff_low m 0 (by omega), add_zero]
    norm_num [coeff_mul, jump_coeff_zero, h0]
  · rw [geom, coeff_add, signedCorrection_coeff_low m 1 (by omega), add_zero]
    norm_num [coeff_mul, Nat.antidiagonal_succ, jump_coeff_zero, jump_coeff_one]
    linarith only [hb,hr]

lemma smoothing_edge (m : ℕ) :
    (smoothing (m+1)).coeff 0 = b (m+1) ∧
    (smoothing (m+1)).coeff 1 = (2*(m : ℤ)+1)*b (m+1) := by
  constructor
  · norm_num [smoothing, coeff_mul, coeff_one_add_X_pow, comp_square_coeff,
      numB_coeff_zero]
  · rw [smoothing, show 2*(m+1)-1=2*m+1 by omega]
    norm_num [coeff_mul, Nat.antidiagonal_succ, coeff_one_add_X_pow,
      comp_square_coeff, numB_coeff_zero]
    push_cast
    ring

/-- Strict mixed margin at the zero-extended left boundary, for the exact
    residual summands; no quantitative induction hypothesis is used. -/
theorem mixed_boundary_margin (m : ℕ) (hm : 49 ≤ m) :
    2*b (2*m)*b (m+1) ≤
      2*(2*(m : ℤ)+1)*(geom m).coeff 0*(smoothing (m+1)).coeff 0 -
      (geom m).coeff 0*(smoothing (m+1)).coeff 1 -
      (geom m).coeff 1*(smoothing (m+1)).coeff 0 := by
  obtain ⟨h0,h1⟩ := geometric_edge_ratio m hm
  obtain ⟨g0,g1⟩ := smoothing_edge m
  rw [h0,g0,g1]
  have h := mul_le_mul_of_nonneg_right h1 (b_nonneg (m+1))
  nlinarith only [h]

/-- The exact residual plus the adaptive budget replaces the stronger
    requirement that its mixed term itself be nonnegative. -/
theorem residual_pc_of_budget (m : ℕ) (hm : 49 ≤ m) (p q r : ℤ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hF : PowerConcave q (geom m)) (hG : PowerConcave r (smoothing (m+1)))
    (hbudget : ∀ k : ℕ, 2*k ≤ 2*center (2*m+2)-1 →
      let a := intCoeff (geom m) ((k : ℤ)-1)
      let b := intCoeff (geom m) k
      let c := intCoeff (geom m) ((k : ℤ)+1)
      let A := intCoeff (smoothing (m+1)) ((k : ℤ)-1)
      let B := intCoeff (smoothing (m+1)) k
      let C := intCoeff (smoothing (m+1)) ((k : ℤ)+1)
      0 ≤ a ∧ 0 < b ∧ 0 ≤ A ∧ 0 < B ∧
        LeftBudget p (localParam q a b c) (localParam r A B C) a b A B) :
    PowerConcave p (residual (2*m+2)) := by
  have hs := (strong_even (m+1) (by omega)).residualShape
  rw [show 2*(m+1)=2*m+2 by omega] at hs
  apply powerConcave_of_lower_half p _ _ hs
  intro k hk
  obtain ⟨ha,hb,hA,hB,hbud⟩ := hbudget k hk
  rw [residual_split, intCoeff_add, intCoeff_add, intCoeff_add]
  exact pc_add_of_adaptiveBudget p q r _ _ _ _ _ _ hp hq hr ha hb hA hB
    (hF k) (hG k) hbud

/-- A parameter twice the source index still fits the half-index refinement:
    the smoothing summand keeps the much sharper parameter 2m. -/
theorem smoothing_pc_loose (m : ℕ) (hm : 49 ≤ m)
    (h : PowerConcave (2*(m : ℤ)) (numB (m+1))) :
    PowerConcave (2*(m : ℤ)) (smoothing (m+1)) := by
  have hc := center_window (m+1) (by omega)
  have hcast : ((2*m : ℕ) : ℤ)=2*(m : ℤ) := by push_cast; ring
  have hs := extended_refinement_powerConcave (numB (m+1)) (2*center (m+1))
    (2*m) (2*m+1) (by omega) (by omega) (by omega)
    (numB_shape (m+1) (by omega)) (numB_coeff_pos (m+1) (by omega) 0 (by omega))
    (by rw [hcast]; exact h)
  rw [show ((2*m+1 : ℕ) : ℤ)-1=2*(m : ℤ) by omega] at hs
  simpa only [smoothing, show 2*(m+1)-1=2*m+1 by omega] using hs

end Swarm.BBFM7.CrossBudget
