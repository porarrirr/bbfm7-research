import BBFM.Binary.LogConcavity.RealSignInterval

/-!
# Reflected dyadic refinement: comparison on the positive half

Clipping at the moving reflection center commutes with every step of
the dyadic refinement.  In particular, comparison arguments on positive
halves do not need a signed global ratio order.
-/

namespace BBFM7.FoldedComparison

open BinaryRealSign

def cut (D : ℤ) (f : ℤ → ℝ) (i : ℤ) : ℝ :=
  if 2 * i < D then f i else 0

def Antisymmetric (D : ℤ) (g : ℤ → ℝ) : Prop :=
  ∀ i : ℤ, g (D - i) = -g i

def RatioOrder (f g : ℤ → ℝ) : Prop :=
  ∀ i j : ℤ, i ≤ j → f j * g i ≤ f i * g j

theorem cut_eq_of_le {D i : ℤ} {g : ℤ → ℝ}
    (h : Antisymmetric D g) (hi : 2 * i ≤ D) : cut D g i = g i := by
  by_cases hlt : 2 * i < D
  · exact if_pos hlt
  · have he : D - i = i := by omega
    have hz := h i
    rw [he] at hz
    have hzero : g i = 0 := by linarith
    simp [cut, hlt, hzero]

theorem cut_duplicate (D : ℤ) (g : ℤ → ℝ) (h : Antisymmetric D g) :
    cut (2 * D + 1) (duplicateSequence g) =
      cut (2 * D + 1) (duplicateSequence (cut D g)) := by
  funext i
  by_cases hi : 2 * i < 2 * D + 1
  · calc
      _ = duplicateSequence g i := if_pos hi
      _ = duplicateSequence (cut D g) i := by
        unfold duplicateSequence
        rw [cut_eq_of_le h (by omega : 2 * (i / 2) ≤ D)]
      _ = _ := (if_pos hi).symm
  · calc
      _ = 0 := if_neg hi
      _ = _ := (if_neg hi).symm

theorem cut_bernoulli (D : ℤ) (g : ℤ → ℝ) (h : Antisymmetric D g) :
    cut (D + 1) (bernoulliSequence g) =
      cut (D + 1) (bernoulliSequence (cut D g)) := by
  funext i
  by_cases hi : 2 * i < D + 1
  · calc
      _ = bernoulliSequence g i := if_pos hi
      _ = bernoulliSequence (cut D g) i := by
        unfold bernoulliSequence
        rw [cut_eq_of_le h (by omega : 2 * i ≤ D),
          cut_eq_of_le h (by omega : 2 * (i - 1) ≤ D)]
      _ = _ := (if_pos hi).symm
  · calc
      _ = 0 := if_neg hi
      _ = _ := (if_neg hi).symm

theorem antisymmetric_duplicate {D : ℤ} {g : ℤ → ℝ}
    (h : Antisymmetric D g) :
    Antisymmetric (2 * D + 1) (duplicateSequence g) := by
  intro i
  unfold duplicateSequence
  rw [show (2 * D + 1 - i) / 2 = D - i / 2 by omega]
  exact h (i / 2)

theorem antisymmetric_bernoulli {D : ℤ} {g : ℤ → ℝ}
    (h : Antisymmetric D g) :
    Antisymmetric (D + 1) (bernoulliSequence g) := by
  intro i
  unfold bernoulliSequence
  rw [show D + 1 - i = D - (i - 1) by omega,
      show D - (i - 1) - 1 = D - i by omega, h (i - 1), h i]
  ring

def folded : ℕ → ℤ → (ℤ → ℝ) → (ℤ → ℝ)
  | 0, D, f => cut (2 * D + 1) (duplicateSequence f)
  | r + 1, D, f =>
    cut (2 * D + 1 + ((r + 1 : ℕ) : ℤ)) (bernoulliSequence (folded r D f))

theorem antisymmetric_refined (r : ℕ) (D : ℤ) (g : ℤ → ℝ)
    (h : Antisymmetric D g) :
    Antisymmetric (2 * D + 1 + (r : ℤ)) (refinedSequence r g) := by
  induction r with
  | zero =>
    simpa [refinedSequence] using antisymmetric_duplicate h
  | succ r ih =>
    simpa [refinedSequence, Nat.cast_succ, add_assoc] using antisymmetric_bernoulli ih

/-- Exact equality, not an approximation or a positivity assumption. -/
theorem folded_eq_cut_refined (r : ℕ) (D : ℤ) (g : ℤ → ℝ)
    (h : Antisymmetric D g) :
    folded r D (cut D g) =
      cut (2 * D + 1 + (r : ℤ)) (refinedSequence r g) := by
  induction r with
  | zero => simpa [folded, refinedSequence] using (cut_duplicate D g h).symm
  | succ r ih =>
    simp only [folded, refinedSequence, ih, Nat.cast_succ, ← add_assoc]
    exact (cut_bernoulli _ _ (antisymmetric_refined r D g h)).symm

theorem cut_positiveInterval (D : ℤ) (f : ℤ → ℝ)
    (h : PositiveInterval f) : PositiveInterval (cut D f) := by
  intro i j k hij hjk hi hk
  have hik : 2 * k < D := by
    by_contra hn
    simp [cut, hn] at hk
  have hii : 2 * i < D := by omega
  have hij' : 2 * j < D := by omega
  simp only [cut, if_pos hii] at hi
  simp only [cut, if_pos hik] at hk
  simp only [cut, if_pos hij']
  exact h i j k hij hjk hi hk

theorem folded_positiveInterval (r : ℕ) (D : ℤ) (f : ℤ → ℝ)
    (h : PositiveInterval f) : PositiveInterval (folded r D f) := by
  induction r with
  | zero =>
    exact cut_positiveInterval _ _ (positiveInterval_duplicate _ h)
  | succ r ih =>
    exact cut_positiveInterval _ _ (positiveInterval_bernoulli _ ih)

theorem folded_sub (r : ℕ) (D : ℤ) (f g : ℤ → ℝ) (a : ℝ) :
    folded r D (fun i => f i - a * g i) =
      fun i => folded r D f i - a * folded r D g i := by
  induction r with
  | zero =>
    funext i
    simp only [folded, cut, duplicateSequence]
    split <;> ring
  | succ r ih =>
    funext i
    simp only [folded, ih, cut, bernoulliSequence]
    split <;> ring

theorem folded_comparison (r : ℕ) (D : ℤ) (f g : ℤ → ℝ) (a : ℝ)
    (h : PositiveInterval (fun i => f i - a * g i)) :
    PositiveInterval (fun i => folded r D f i - a * folded r D g i) := by
  rw [← folded_sub]
  exact folded_positiveInterval r D _ h

theorem cut_ratioOrder (D : ℤ) {f g : ℤ → ℝ} (h : RatioOrder f g) :
    RatioOrder (cut D f) (cut D g) := by
  intro i j hij
  by_cases hj : 2 * j < D
  · have hi : 2 * i < D := by omega
    simpa [cut, hi, hj] using h i j hij
  · simp [cut, hj]

theorem duplicate_ratioOrder {f g : ℤ → ℝ} (h : RatioOrder f g) :
    RatioOrder (duplicateSequence f) (duplicateSequence g) := by
  intro i j hij
  exact h (i / 2) (j / 2) (by omega)

theorem bernoulli_ratioOrder {f g : ℤ → ℝ} (h : RatioOrder f g) :
    RatioOrder (bernoulliSequence f) (bernoulliSequence g) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with he | hlt
  · rw [he]
  have h1 := h i j hij
  have h2 := h (i - 1) j (by omega)
  have h3 := h i (j - 1) (by omega)
  have h4 := h (i - 1) (j - 1) (by omega)
  unfold bernoulliSequence
  nlinarith only [h1, h2, h3, h4]

theorem folded_ratioOrder (r : ℕ) (D : ℤ) {f g : ℤ → ℝ}
    (h : RatioOrder f g) : RatioOrder (folded r D f) (folded r D g) := by
  induction r with
  | zero => exact cut_ratioOrder _ (duplicate_ratioOrder h)
  | succ r ih => exact cut_ratioOrder _ (bernoulli_ratioOrder ih)

/-- One strict ratio drop forces the next weak ratio drop, if every
positive scalar comparison has an interval of positive values. -/
theorem ratio_drop_of_intervals (f g : ℤ → ℝ) (i : ℤ)
    (ha : 0 < g (i - 1)) (hb : 0 < g i) (hc : 0 < g (i + 1))
    (h : ∀ a : ℝ, PositiveInterval (fun j => f j - a * g j))
    (hdrop : f i * g (i - 1) < f (i - 1) * g i) :
    f (i + 1) * g i ≤ f i * g (i + 1) := by
  by_contra! hbad
  have hleft : f i / g i < f (i - 1) / g (i - 1) :=
    (div_lt_div_iff₀ hb ha).2 hdrop
  have hright : f i / g i < f (i + 1) / g (i + 1) :=
    (div_lt_div_iff₀ hb hc).2 (by linarith only [hbad])
  obtain ⟨a, hmid, hedges⟩ :=
    exists_between (lt_min hleft hright)
  have hla : a < f (i - 1) / g (i - 1) := lt_of_lt_of_le hedges (min_le_left _ _)
  have hra : a < f (i + 1) / g (i + 1) := lt_of_lt_of_le hedges (min_le_right _ _)
  have hla' := (lt_div_iff₀ ha).1 hla
  have hra' := (lt_div_iff₀ hc).1 hra
  have hmid' := (div_lt_iff₀ hb).1 hmid
  have hp := h a (i - 1) i (i + 1) (by omega) (by omega)
    (by linarith only [hla']) (by linarith only [hra'])
  linarith only [hp, hmid']

end BBFM7.FoldedComparison
