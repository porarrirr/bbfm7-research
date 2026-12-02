import Swarm.Contributions.BBFM7ClippedNormMax
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum

/-! The actual five-stride count-envelope input of ExactPolarReplay.
Only the rational data needed for the count envelope are reproduced, so
this file can be checked independently of the not-yet-verified polar modules. -/

namespace Swarm.BBFM7.ClippedPolarCount

open ClippedNormMax

def grid : ℕ := 10^16
def down (x : ℚ) : ℚ := ((⌊x * (grid : ℚ)⌋ : ℤ) : ℚ) / (grid : ℚ)
def up (x : ℚ) : ℚ := -down (-x)
def sl (x : ℚ) : ℚ :=
  (Nat.sqrt ((x.num.toNat * grid * grid) / x.den) : ℚ) / grid
def su (x : ℚ) : ℚ := sl x + 1 / (grid : ℚ)
def pad : ℚ := 1 / 10^12
def cutoff : ℚ := 1/4

theorem le_up (x : ℚ) : x ≤ up x := by
  have hg : (0 : ℚ) < grid := by norm_num [grid]
  have hf := Int.floor_le ((-x) * (grid : ℚ))
  have hd : down (-x) ≤ -x := by
    unfold down
    exact (div_le_iff₀ hg).mpr hf
  unfold up
  linarith only [hd]

/-- Both directed square-root bounds follow from the exact natural square-root
and Euclidean division inequalities, not an approximation of a real sqrt. -/
theorem sqrt_bounds (x : ℚ) (hx : 0 ≤ x) :
    (sl x : ℝ) ≤ Real.sqrt (x : ℝ) ∧ Real.sqrt (x : ℝ) ≤ (su x : ℝ) := by
  let A : ℕ := x.num.toNat * grid * grid
  let B : ℕ := x.den
  let q : ℕ := A / B
  let s : ℕ := Nat.sqrt q
  have hnum : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hB : 0 < B := by dsimp [B]; positivity
  have hlo : s^2 * B ≤ A :=
    (Nat.le_div_iff_mul_le hB).mp (Nat.sqrt_le' q)
  have hhi : A < (s + 1)^2 * B :=
    (Nat.div_lt_iff_lt_mul hB).mp (by
      simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' q)
  have hBR : 0 < (B : ℝ) := by exact_mod_cast hB
  have hg : 0 < (grid : ℝ) := by norm_num [grid]
  have hgs : 0 < (grid : ℝ)^2 := sq_pos_of_pos hg
  have hnat : (x.num.toNat : ℤ) = x.num := Int.toNat_of_nonneg hnum
  have hnatR : (x.num.toNat : ℝ) = (x.num : ℝ) := by exact_mod_cast hnat
  have hxR : (x : ℝ) = (x.num.toNat : ℝ) / (B : ℝ) := by
    rw [Rat.cast_def, hnatR]
  have hloR : (s : ℝ)^2 * (B : ℝ) ≤
      (x.num.toNat : ℝ) * (grid : ℝ) * (grid : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (x.num.toNat : ℝ) * (grid : ℝ) * (grid : ℝ) <
      ((s : ℝ) + 1)^2 * (B : ℝ) := by
    exact_mod_cast hhi
  have hl : (sl x : ℝ) = (s : ℝ) / (grid : ℝ) := by
    simp [sl, s, q, A, B]
  have hu : (su x : ℝ) = ((s : ℝ) + 1) / (grid : ℝ) := by
    rw [su, Rat.cast_add, hl]
    push_cast
    ring
  have hs0 : 0 ≤ (s : ℝ) / grid := by positivity
  have hs1 : 0 ≤ ((s : ℝ) + 1) / grid := by positivity
  have hx0 : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have hl2 : ((s : ℝ) / grid)^2 ≤ (x : ℝ) := by
    rw [hxR, div_pow]
    apply (div_le_div_iff₀ hgs hBR).mpr
    nlinarith only [hloR]
  have hu2 : (x : ℝ) ≤ (((s : ℝ) + 1) / grid)^2 := by
    rw [hxR, div_pow]
    apply (div_le_div_iff₀ hBR hgs).mpr
    nlinarith only [hhiR]
  rw [hl, hu]
  have hr0 : 0 ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
  constructor
  · by_contra! h
    have ha : 0 < (s : ℝ) / grid := lt_of_le_of_lt hr0 h
    have hprod := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg ha hr0)
    nlinarith only [Real.sq_sqrt hx0, hl2, hprod]
  · by_contra! h
    have hr : 0 < Real.sqrt (x : ℝ) := lt_of_le_of_lt hs1 h
    have hprod := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hr hs1)
    nlinarith only [Real.sq_sqrt hx0, hu2, hprod]

structure Term where
  a : ℚ
  b : ℚ
  c : ℚ
  cap : ℚ

def terms (l Z : ℚ) : List ℕ → ℚ → List Term
  | [], _ => []
  | w :: ws, prev =>
    let y := Z^w
    let x := Z^(w/2)
    let C := up ((1+y)*(71/100) + y/(2*(1+y)) +
      x*(1+x)/(2*(1+x*x))*prev)
    let rat := l^w*(1+l^w)/(1+l^(2*w))
    ⟨2*(1-rat), (w : ℚ)*C, Z^(w-1), C⟩ :: terms l Z ws C

def left (j : ℕ) : ℚ := j / 96
def right (j : ℕ) : ℚ := ((j+1 : ℕ) : ℚ) / 96
def base (j : ℕ) : ℚ := max 49 (2048 * left j)
def Croot (j : ℕ) : ℚ :=
  let pL := left j / (1 + left j)
  let S := up (2 / (2 - cutoff^2))
  su (1 + max 0 (4 / (2-cutoff^2) - 2) * (1-2*pL) * S)
def Cprev (j : ℕ) : ℚ :=
  let pU := right j / (1 + right j)
  su 2 / ((1-pU)*(2-cutoff^2))
def cellTerms (j : ℕ) : List Term :=
  terms (left j) (right j) [2,4,8,16,32] (Cprev j)
def D (j : ℕ) : ℚ :=
  up (su (normMax Term.a Term.b Term.c (Croot j) (base j) (cellTerms j)) + pad)

private theorem terms_pos (l Z : ℚ) (hZ : 0 < Z) (ws : List ℕ) (prev : ℚ) :
    ∀ t ∈ terms l Z ws prev, 0 < t.c := by
  induction ws generalizing prev with
  | nil => simp [terms]
  | cons w ws ih =>
    intro t ht
    rw [terms] at ht
    rcases List.mem_cons.mp ht with he | hm
    · rw [he]
      exact pow_pos hZ _
    · exact ih _ t hm

theorem base_pos (j : ℕ) : 0 < base j := by
  exact (show (0 : ℚ) < 49 by norm_num).trans_le (le_max_left _ _)

theorem cell_normMax_sound (j : ℕ) (N : ℝ) (hN : (base j : ℝ) ≤ N) :
    normReal Term.a Term.b Term.c (Croot j) (cellTerms j) N ≤
      (normMax Term.a Term.b Term.c (Croot j) (base j) (cellTerms j) : ℝ) := by
  apply normMax_sound _ _ _ _ _ _ _ (base_pos j) hN
  exact terms_pos _ _ (by unfold right; positivity) _ _

/-- The original D rounding controls the real count envelope on the entire
half-line. No numerical acceptance hypothesis or upper count cutoff is used. -/
theorem cell_D_sound (j : ℕ) (N : ℝ) (hN : (base j : ℝ) ≤ N) :
    Real.sqrt (normReal Term.a Term.b Term.c (Croot j) (cellTerms j) N) ≤
      (D j : ℝ) := by
  let M := normMax Term.a Term.b Term.c (Croot j) (base j) (cellTerms j)
  have hM : 0 ≤ M :=
    (div_nonneg (sq_nonneg _) (base_pos j).le :
      0 ≤ normSq Term.a Term.b Term.c (Croot j) (cellTerms j) (base j)).trans
        (normMax_base _ _ _ _ _ _)
  have hb : Real.sqrt (normReal Term.a Term.b Term.c (Croot j) (cellTerms j) N) ≤
      Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt (cell_normMax_sound j N hN)
  have hsu := (sqrt_bounds M hM).2
  have hpad : 0 ≤ pad := by norm_num [pad]
  have hD : su M ≤ D j :=
    (le_add_of_nonneg_right hpad).trans (le_up _)
  exact hb.trans (hsu.trans (by exact_mod_cast hD))

/-- The physical cell domain of the 32-cell large-tilt checker implies the
count threshold used by the finite evaluator. -/
theorem physical_cell_D_sound (j : ℕ) (m z : ℝ)
    (hm : 2048 ≤ m) (hz : 0 < z)
    (hl : (left j : ℝ) ≤ z) (hcount : 49 ≤ m*z) :
    Real.sqrt (normReal Term.a Term.b Term.c (Croot j) (cellTerms j) (m*z)) ≤
      (D j : ℝ) := by
  apply cell_D_sound
  have hleft : 0 ≤ (left j : ℝ) := by unfold left; positivity
  have hmul : 2048 * (left j : ℝ) ≤ m*z :=
    (mul_le_mul_of_nonneg_left hl (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hm hz.le)
  unfold base
  push_cast
  exact max_le hcount hmul

end Swarm.BBFM7.ClippedPolarCount
