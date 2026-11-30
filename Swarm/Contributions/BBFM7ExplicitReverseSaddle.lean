import BBFM.Binary.Results
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Elementary kernel candidates for the explicit noncentral saddle and
reverse-gap estimates. The path probability and Fourier arguments are
in the accompanying note and are not asserted as Lean theorems here.
-/

namespace Swarm.BBFM7.ExplicitReverseSaddle

def backDiff (f : ℤ → ℝ) (j : ℤ) : ℝ := f j - f (j - 1)

lemma diff_mul (f g : ℤ → ℝ) (j : ℤ) :
    backDiff (fun i => f i * g i) j =
      backDiff f j * g j + f (j - 1) * backDiff g j := by
  unfold backDiff
  ring

lemma diff2_mul (f g : ℤ → ℝ) (j : ℤ) :
    backDiff (backDiff (fun i => f i * g i)) j =
      backDiff (backDiff f) j * g j +
      2 * backDiff f (j - 1) * backDiff g j +
      f (j - 2) * backDiff (backDiff g) j := by
  simp only [backDiff, show j - 1 - 1 = j - 2 by ring]
  ring

/-- Simultaneous control of values and two backward differences.
The rate is additive under multiplication. -/
def Jet (A R : ℝ) (f : ℤ → ℝ) : Prop :=
  ∀ j, |f j| ≤ A ∧ |backDiff f j| ≤ A * R ∧
    |backDiff (backDiff f) j| ≤ A * R ^ 2

theorem jet_mul (A B R S : ℝ) (f g : ℤ → ℝ)
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (hR : 0 ≤ R) (_hS : 0 ≤ S)
    (hf : Jet A R f) (hg : Jet B S g) :
    Jet (A * B) (R + S) (fun j => f j * g j) := by
  intro j
  have hAR := mul_nonneg hA hR
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hf j).1 (hg j).1 (abs_nonneg _) hA
  · rw [diff_mul]
    calc
      _ ≤ |backDiff f j * g j| + |f (j - 1) * backDiff g j| :=
        abs_add_le _ _
      _ = |backDiff f j| * |g j| + |f (j - 1)| * |backDiff g j| := by
        simp only [abs_mul]
      _ ≤ (A * R) * B + A * (B * S) :=
        add_le_add
          (mul_le_mul (hf j).2.1 (hg j).1 (abs_nonneg _) hAR)
          (mul_le_mul (hf (j - 1)).1 (hg j).2.1 (abs_nonneg _) hA)
      _ = A * B * (R + S) := by ring
  · rw [diff2_mul]
    have hleft := mul_le_mul (hf j).2.2 (hg j).1 (abs_nonneg _)
      (mul_nonneg hA (sq_nonneg R))
    have hmid := mul_le_mul (hf (j - 1)).2.1 (hg j).2.1 (abs_nonneg _) hAR
    have hright := mul_le_mul (hf (j - 2)).1 (hg j).2.2 (abs_nonneg _) hA
    calc
      _ ≤ |backDiff (backDiff f) j * g j +
          2 * backDiff f (j - 1) * backDiff g j| +
          |f (j - 2) * backDiff (backDiff g) j| := abs_add_le _ _
      _ ≤ (|backDiff (backDiff f) j * g j| +
          |2 * backDiff f (j - 1) * backDiff g j|) +
          |f (j - 2) * backDiff (backDiff g) j| :=
        add_le_add_right (abs_add_le _ _) _
      _ = (|backDiff (backDiff f) j| * |g j| +
          2 * (|backDiff f (j - 1)| * |backDiff g j|)) +
          |f (j - 2)| * |backDiff (backDiff g) j| := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        ring
      _ ≤ ((A * R ^ 2) * B + 2 * ((A * R) * (B * S))) +
          A * (B * S ^ 2) :=
        add_le_add (add_le_add hleft (mul_le_mul_of_nonneg_left hmid (by norm_num)))
          hright
      _ = A * B * (R + S) ^ 2 := by ring

/-- A discrete second-difference margin at the saddle pays the actual
Turan determinant. This does not require small first differences. -/
theorem turan_of_saddle_sum (a b c V : ℝ)
    (hb : 0 < b) (hV : 10 ≤ V)
    (hlo : (9 / 10) * b ≤ V * (2 * b - a - c))
    (hhi : V * (2 * b - a - c) ≤ 2 * b) :
    (3 / 4) * b ^ 2 ≤ V * (b ^ 2 - a * c) := by
  let t := 2 * b - a - c
  change (9 / 10) * b ≤ V * t at hlo
  change V * t ≤ 2 * b at hhi
  have hVp : 0 < V := by linarith
  have ht : 0 ≤ t := by
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg hVp hn
    linarith
  have hv := mul_le_mul_of_nonneg_right hV ht
  have htb : t ≤ b / 5 := by linarith
  have hq := mul_le_mul_of_nonneg_right hhi ht
  have hq' := mul_le_mul_of_nonneg_left htb (show 0 ≤ 2 * b by linarith)
  have hlin := mul_le_mul_of_nonneg_right hlo hb.le
  have hs := mul_nonneg hVp.le (sq_nonneg (a - c))
  have he : 4 * V * (b ^ 2 - a * c) =
      4 * V * b * t - V * t ^ 2 + V * (a - c) ^ 2 := by
    dsimp [t]
    ring
  nlinarith only [hq, hq', hlin, hs, he]

#print axioms jet_mul
#print axioms turan_of_saddle_sum

end Swarm.BBFM7.ExplicitReverseSaddle
