import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Swarm.BBFM7.SignedWeightWindow

/-- The normalized triangular coefficient recurrence. The mixed second
difference is a nonnegative multiple of the shorter interval coefficient,
apart from the local forcing. -/
structure NormalRec (q u : ℤ → ℕ → ℝ) (g : ℕ → ℝ) : Prop where
  zero : ∀ a, u a 0 = q a 0
  one : ∀ a, u a 1 = q a 1 + u a 0 + u (a+1) 0
  step : ∀ a (d : ℕ), u a ((d+2 : ℕ)) = q a ((d+2 : ℕ)) + u a ((d+1 : ℕ)) +
    u (a+1) ((d+1 : ℕ)) - u (a+1) d + g d * u (a+1) d

/-- Positivity on the active window implies positivity on the entire
triangle, even when the original recurrence has a negative coefficient. -/
theorem nonneg_trim (q u : ℤ → ℕ → ℝ) (g : ℕ → ℝ)
    (h : NormalRec q u g) (hg : ∀ d, 0 ≤ g d) (l r : ℤ)
    (hq : ∀ a (d : ℕ), a < l ∨ r < a+(d:ℤ) → q a d = 0)
    (hactive : ∀ a (d : ℕ), l ≤ a → a+(d:ℤ) ≤ r → 0 ≤ u a d) :
    ∀ d a, 0 ≤ u a d := by
  have H : ∀ d : ℕ, (∀ a : ℤ, 0 ≤ u a d) ∧
      (∀ a : ℤ, a < l → u (a+1) d ≤ u a (d+1)) ∧
      (∀ a : ℤ, r < a+((d+1:ℕ):ℤ) → u a d ≤ u a (d+1)) := by
    intro d
    induction d with
    | zero =>
      have h0 : ∀ a : ℤ, 0 ≤ u a 0 := by
        intro a
        by_cases hl : a < l
        · simp only [h.zero, hq a 0 (Or.inl hl), le_refl]
        · by_cases hr : r < a
          · simp only [h.zero, hq a 0 (Or.inr (by omega)), le_refl]
          · exact hactive a 0 (by omega) (by omega)
      refine ⟨h0, ?_, ?_⟩
      · intro a ha
        rw [h.one, hq a 1 (Or.inl ha)]
        linarith only [h0 a]
      · intro a ha
        rw [h.one, hq a 1 (Or.inr (by omega))]
        linarith only [h0 (a+1)]
    | succ d ih =>
      obtain ⟨h0, hL, hR⟩ := ih
      have h1 : ∀ a : ℤ, 0 ≤ u a (d+1) := by
        intro a
        by_cases hl : a < l
        · exact (h0 (a+1)).trans (hL a hl)
        · by_cases hr : r < a+((d+1:ℕ):ℤ)
          · exact (h0 a).trans (hR a hr)
          · exact hactive a (d+1) (by omega) (by omega)
      refine ⟨h1, ?_, ?_⟩
      · intro a ha
        change u (a+1) (d+1) ≤ u a (d+2)
        rw [h.step, hq a (d+2) (Or.inl ha)]
        have hprod := mul_nonneg (hg d) (h0 (a+1))
        linarith only [hL a ha, hprod]
      · intro a ha
        have hh : r < (a+1)+((d+1:ℕ):ℤ) := by omega
        change u a (d+1) ≤ u a (d+2)
        rw [h.step, hq a (d+2) (Or.inr (by omega))]
        have hprod := mul_nonneg (hg d) (h0 (a+1))
        linarith only [hR (a+1) hh, hprod]
  exact fun d a => (H d).1 a

/-- The coefficient recurrence obtained by expanding the nonlocal defects
E_(a,b) = D_p(a-1,b) in monomials. -/
structure RawRec (p : ℝ) (q w : ℤ → ℕ → ℝ) : Prop where
  zero : ∀ a, (p+1)*w a 0 = q a 0
  one : ∀ a, (p+2)*w a 1 = q a 1 + w a 0 + w (a+1) 0
  step : ∀ a (d : ℕ), (p+((d:ℝ)+2)+1)*w a ((d+2 : ℕ)) =
    q a ((d+2 : ℕ)) + ((d:ℝ)+2)*(w a ((d+1 : ℕ))+w (a+1) ((d+1 : ℕ))) +
      (p-((d:ℝ)+2)+1)*w (a+1) d

noncomputable def scale (p : ℝ) : ℕ → ℝ
  | 0 => p+1
  | d+1 => scale p d * (p+(d:ℝ)+2) / ((d:ℝ)+1)

lemma scale_succ (p : ℝ) (d : ℕ) :
    scale p (d+1) = scale p d * (p+(d:ℝ)+2) / ((d:ℝ)+1) := rfl

lemma scale_pos (p : ℝ) (hp : 0 ≤ p) (d : ℕ) : 0 < scale p d := by
  induction d with
  | zero =>
    change 0 < p+1
    linarith
  | succ d ih =>
    rw [scale_succ]
    positivity

noncomputable def gain (p : ℝ) (d : ℕ) : ℝ :=
  p*(p+1)/(((d:ℝ)+2)*(((d:ℝ)+2)-1))

lemma gain_nonneg (p : ℝ) (hp : 0 ≤ p) (d : ℕ) : 0 ≤ gain p d := by
  unfold gain
  have h : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
  have h' : 0 ≤ (d:ℝ)+2-1 := by linarith
  exact div_nonneg (mul_nonneg hp (by linarith)) (mul_nonneg (by linarith) h')

/-- The raw coefficient p-d+1 can be negative. After scaling it is
exactly -1 + p(p+1)/(d(d-1)), allowing the mixed-difference induction. -/
lemma normalize_step (p d S q x y z w : ℝ) (hp : 0 ≤ p) (hd : 1 < d)
    (h : (p+d+1)*w = q+d*(x+y)+(p-d+1)*z) :
    (S*(p+d+1)/d)*w =
      S/d*q + S*x + S*y - (S*(d-1)/(p+d))*z +
      (p*(p+1)/(d*(d-1)))*((S*(d-1)/(p+d))*z) := by
  have hd0 : d ≠ 0 := by linarith
  have hd1 : d-1 ≠ 0 := by linarith
  have hpd : p+d ≠ 0 := by linarith
  calc
    _ = S/d*((p+d+1)*w) := by ring
    _ = S/d*(q+d*(x+y)+(p-d+1)*z) := by rw [h]
    _ = _ := by
      field_simp [hd0, hd1, hpd]
      ring

noncomputable def weighted (p : ℝ) (w : ℤ → ℕ → ℝ) (a : ℤ) (d : ℕ) : ℝ :=
  scale p d * w a d

noncomputable def scaledSource (p : ℝ) (q : ℤ → ℕ → ℝ) (a : ℤ) (d : ℕ) : ℝ :=
  scale p d / (p+(d:ℝ)+1) * q a d

theorem normal_of_raw (p : ℝ) (q w : ℤ → ℕ → ℝ) (hp : 0 ≤ p)
    (h : RawRec p q w) : NormalRec (scaledSource p q) (weighted p w) (gain p) := by
  constructor
  · intro a
    simp only [weighted, scaledSource, scale, Nat.cast_zero, add_zero]
    rw [div_self (by linarith : p+1 ≠ 0), one_mul]
    exact h.zero a
  · intro a
    have hs : scale p 1 = (p+1)*(p+2) := by norm_num [scale]
    have h0 : scale p 0 = p+1 := rfl
    have he : p+(1:ℝ)+1 = p+2 := by ring
    have hne : p+2 ≠ 0 := by linarith
    simp only [weighted, scaledSource, Nat.cast_one, hs, he, h0]
    have hdiv : (p+1)*(p+2)/(p+2) = p+1 := by field_simp [hne]
    rw [hdiv]
    calc
      _ = (p+1)*((p+2)*w a 1) := by ring
      _ = _ := by rw [h.one a]; ring
  · intro a d
    have hn : 0 ≤ (d:ℝ) := Nat.cast_nonneg d
    have hd : 1 < (d:ℝ)+2 := by linarith
    have hD : (d:ℝ)+2 ≠ 0 := by linarith
    have hD1 : (d:ℝ)+1 ≠ 0 := by linarith
    have hpd : p+((d:ℝ)+2) ≠ 0 := by linarith
    have hpd1 : p+((d:ℝ)+2)+1 ≠ 0 := by linarith
    have hs2 : scale p (d+2) =
        scale p (d+1)*(p+((d:ℝ)+2)+1)/((d:ℝ)+2) := by
      rw [scale_succ p (d+1)]
      push_cast
      ring
    have hs0 : scale p d =
        scale p (d+1)*(((d:ℝ)+2)-1)/(p+((d:ℝ)+2)) := by
      rw [scale_succ p d]
      field_simp [hD1, hpd]
      ring
    have hsQ : scale p (d+2)/(p+((d+2:ℕ):ℝ)+1) =
        scale p (d+1)/((d:ℝ)+2) := by
      rw [hs2]
      push_cast
      field_simp [hD, hpd1]
    simp only [weighted, scaledSource]
    rw [hsQ, hs2, hs0]
    unfold gain
    exact normalize_step p ((d:ℝ)+2) (scale p (d+1)) _ _ _ _ _ hp hd (h.step a d)

/-- The support-window extension theorem in the original, unscaled
canonical weights. -/
theorem raw_nonneg_trim (p : ℝ) (q w : ℤ → ℕ → ℝ) (hp : 0 ≤ p)
    (h : RawRec p q w) (l r : ℤ)
    (hq : ∀ a (d : ℕ), a < l ∨ r < a+(d:ℤ) → q a d = 0)
    (hactive : ∀ a (d : ℕ), l ≤ a → a+(d:ℤ) ≤ r → 0 ≤ w a d) :
    ∀ d a, 0 ≤ w a d := by
  have hh := nonneg_trim (scaledSource p q) (weighted p w) (gain p)
    (normal_of_raw p q w hp h) (gain_nonneg p hp) l r
    (fun a d ha => by simp [scaledSource, hq a d ha])
    (fun a d ha hb => mul_nonneg (scale_pos p hp d).le (hactive a d ha hb))
  intro d a
  exact nonneg_of_mul_nonneg_right (hh d a) (scale_pos p hp d)

noncomputable def folded (r D : ℤ) (B : ℤ → ℝ) (s i : ℤ) : ℝ :=
  if 0 ≤ i ∧ 2*i < D ∧ 2*s < 2*D+r then
    B (s-2*i) - B (s-2*(D-i))
  else 0

lemma folded_zero_outside (r D : ℤ) (B : ℤ → ℝ) (s i : ℤ)
    (hz : ∀ t, t < 0 ∨ r < t → B t = 0)
    (hout : s-2*i < 0 ∨ r < s-2*i) :
    folded r D B s i = 0 := by
  unfold folded
  split_ifs with h
  · obtain ⟨_, hi, hs⟩ := h
    have hy : s-2*(D-i) < 0 := by
      rcases hout with h | h <;> omega
    rw [hz _ hout, hz _ (Or.inl hy), sub_zero]
  · rfl

/-- All three rows of a reflected binomial kernel are supported in one
window whose length is controlled by the mask order, not the input degree. -/
theorem folded_rows_zero (r D k : ℤ) (B : ℤ → ℝ) (i : ℤ)
    (hz : ∀ t, t < 0 ∨ r < t → B t = 0)
    (hout : i < max 0 ((k-r)/2) ∨ min ((D-1)/2) ((k+1)/2) < i) :
    folded r D B (k-1) i = 0 ∧ folded r D B k i = 0 ∧
      folded r D B (k+1) i = 0 := by
  by_cases hi0 : 0 ≤ i
  · by_cases hiD : 2*i < D
    · have hwide : 2*i < k-1-r ∨ k+1 < 2*i := by
        rcases hout with hlo | hhi
        · have h : i < (k-r)/2 := by
            by_contra! h
            exact (not_lt_of_ge (max_le hi0 h)) hlo
          exact Or.inl (by omega)
        · have hbase : i ≤ (D-1)/2 := by omega
          have h : (k+1)/2 < i := by
            by_contra! h
            exact (not_lt_of_ge (le_min hbase h)) hhi
          exact Or.inr (by omega)
      refine ⟨folded_zero_outside r D B (k-1) i hz ?_,
        folded_zero_outside r D B k i hz ?_,
        folded_zero_outside r D B (k+1) i hz ?_⟩ <;>
        (rcases hwide with h | h <;> omega)
    · simp [folded, hiD]
  · simp [folded, hi0]

noncomputable def mixedCoeff (p : ℝ) (A B C : ℤ → ℝ) (i j : ℤ) : ℝ :=
  (p+1)*B i*B j - B i*(A j+C j) - (p-1)*A i*C j

noncomputable def quadraticCoeff (p : ℝ) (A B C : ℤ → ℝ) (a : ℤ) (d : ℕ) : ℝ :=
  if d = 0 then mixedCoeff p A B C a a
  else mixedCoeff p A B C a (a+(d:ℤ)) + mixedCoeff p A B C (a+(d:ℤ)) a

lemma quadraticCoeff_zero_left (p : ℝ) (A B C : ℤ → ℝ) (a : ℤ) (d : ℕ)
    (h : A a = 0 ∧ B a = 0 ∧ C a = 0) :
    quadraticCoeff p A B C a d = 0 := by
  obtain ⟨ha, hb, hc⟩ := h
  unfold quadraticCoeff
  split_ifs <;> simp [mixedCoeff, ha, hb, hc]

lemma quadraticCoeff_zero_right (p : ℝ) (A B C : ℤ → ℝ) (a : ℤ) (d : ℕ)
    (h : A (a+(d:ℤ)) = 0 ∧ B (a+(d:ℤ)) = 0 ∧ C (a+(d:ℤ)) = 0) :
    quadraticCoeff p A B C a d = 0 := by
  by_cases hd : d = 0
  · subst d
    simp only [Nat.cast_zero, add_zero] at h
    exact quadraticCoeff_zero_left p A B C a 0 h
  · obtain ⟨ha, hb, hc⟩ := h
    simp [quadraticCoeff, hd, mixedCoeff, ha, hb, hc]

noncomputable def foldedSource (p : ℝ) (r D k : ℤ) (B : ℤ → ℝ) :
    ℤ → ℕ → ℝ :=
  quadraticCoeff p (folded r D B (k-1)) (folded r D B k) (folded r D B (k+1))

/-- For the actual folded kernel coefficient problem only the active
triangle needs to be proved nonnegative. The input support can be arbitrary. -/
theorem folded_raw_nonneg (p : ℝ) (r D k : ℤ) (B : ℤ → ℝ)
    (w : ℤ → ℕ → ℝ) (hp : 0 ≤ p)
    (hz : ∀ t, t < 0 ∨ r < t → B t = 0)
    (h : RawRec p (foldedSource p r D k B) w)
    (hactive : ∀ a (d : ℕ), max 0 ((k-r)/2) ≤ a →
      a+(d:ℤ) ≤ min ((D-1)/2) ((k+1)/2) → 0 ≤ w a d) :
    ∀ d a, 0 ≤ w a d := by
  apply raw_nonneg_trim p _ w hp h (max 0 ((k-r)/2))
    (min ((D-1)/2) ((k+1)/2)) _ hactive
  intro a d ha
  rcases ha with hl | hr
  · exact quadraticCoeff_zero_left p _ _ _ a d
      (folded_rows_zero r D k B a hz (Or.inl hl))
  · exact quadraticCoeff_zero_right p _ _ _ a d
      (folded_rows_zero r D k B (a+(d:ℤ)) hz (Or.inr hr))

/-- At first reflection contact only the right coefficient changes. -/
lemma first_contact (p A B C x : ℝ) (hp : 1 ≤ p)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hx : 0 ≤ x) :
    (p+1)*B^2-B*(A+(C-x))-(p-1)*A*(C-x) ≥
      (p+1)*B^2-B*(A+C)-(p-1)*A*C := by
  have h : 0 ≤ x*(B+(p-1)*A) :=
    mul_nonneg hx (add_nonneg hb (mul_nonneg (by linarith) ha))
  nlinarith only [h]

/-- At the second contact the quadratic change cancels, so the standard
even-refinement growth bound suffices, even for a signed last input. -/
lemma second_contact (p A B C x : ℝ) (hx : 0 ≤ x)
    (hAB : (p+1)*B ≤ p^2*A) (hc : 0 ≤ C) :
    (p+1)*(B-x)^2-(B-x)*(A+(C-(p+1)*x))-
      (p-1)*A*(C-(p+1)*x) ≥
      (p+1)*B^2-B*(A+C)-(p-1)*A*C := by
  have h : 0 ≤ x*(C-(p+1)*B+p^2*A) :=
    mul_nonneg hx (by linarith)
  nlinarith only [h]

/-- p=8, D=1, k=4. The folded canonical diagonal coefficient is
strictly smaller than the sum of the unsigned ones. -/
theorem naive_dominance_false :
    (9*(90:ℤ)^2 - 90*(75+42)-7*75*42) <
      (9*(126:ℤ)^2-126*(84+126)-7*84*126) +
      (9*(36:ℤ)^2-36*(9+84)-7*9*84) := by
  norm_num

#print axioms raw_nonneg_trim
#print axioms folded_raw_nonneg
#print axioms second_contact

end Swarm.BBFM7.SignedWeightWindow
