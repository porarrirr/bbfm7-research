import Mathlib.Tactic

namespace Swarm.BBFM7.SignedCross

/-- Exact cross-reflection defect. The two differences may have opposite
signs; no quantitative PC assumption is needed for this part. -/
theorem cross_reflection_nonneg (p dist a b c d : ℤ)
    (hp : 0 ≤ p) (hd0 : 0 ≤ dist) (hdp : dist ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hprod : b*d ≤ a*c) :
    0 ≤ p*(a*c-b*d)-dist*(b-a)*(d-c) := by
  have hP := mul_nonneg hp (sub_nonneg.mpr hprod)
  by_cases hab : a ≤ b
  · by_cases hcd : c ≤ d
    · have h1 := mul_nonneg ha (sub_nonneg.mpr hcd)
      have h2 := mul_nonneg hc (sub_nonneg.mpr hab)
      have h3 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)
      have hz : (b-a)*(d-c) = 0 := by
        nlinarith only [h1, h2, h3, hprod]
      calc
        _ ≤ p*(a*c-b*d) := hP
        _ = _ := by rw [mul_assoc, hz, mul_zero, sub_zero]
    · have h1 := mul_nonneg hd0 (sub_nonneg.mpr hab)
      have h2 := mul_nonpos_of_nonneg_of_nonpos h1 (sub_nonpos.mpr (le_of_not_ge hcd))
      linarith only [hP, h2]
  · by_cases hcd : c ≤ d
    · have h1 := mul_nonpos_of_nonneg_of_nonpos hd0 (sub_nonpos.mpr (le_of_not_ge hab))
      have h2 := mul_nonpos_of_nonpos_of_nonneg h1 (sub_nonneg.mpr hcd)
      linarith only [hP, h2]
    · have hx : 0 ≤ a-b := sub_nonneg.mpr (le_of_not_ge hab)
      have hy : 0 ≤ c-d := sub_nonneg.mpr (le_of_not_ge hcd)
      have h1 := mul_nonneg hb hy
      have h2 := mul_nonneg hd hx
      have h3 : (a-b)*(c-d) ≤ a*c-b*d := by
        nlinarith only [h1,h2]
      have h4 := mul_le_mul_of_nonneg_right hdp (mul_nonneg hx hy)
      have h5 := mul_le_mul_of_nonneg_left h3 hp
      nlinarith only [h4,h5]

/-- This is the nonlocal defect from PR #71 for a signed sequence. -/
def defect (p : ℤ) (f : ℤ → ℤ) (i j : ℤ) : ℤ :=
  p*(f (i+1)*f j-f i*f (j+1))-(j-i)*(f (i+1)-f i)*(f (j+1)-f j)

/-- At an ordinary cross-reflection pair, the sole extra input is the
anti-diagonal product inequality for the nonnegative lower sequence. -/
theorem defect_cross_of_product (p D i j : ℤ) (f g : ℤ → ℤ)
    (hp : 1 ≤ p) (hij : i ≤ j) (hgap : 2*(j-i) ≤ p+1)
    (hn : ∀ t, 0 ≤ f t)
    (hi : g i = f i) (hi' : g (i+1) = f (i+1))
    (hj : g j = -f (D-j)) (hj' : g (j+1) = -f (D-1-j))
    (hprod : f (i+1)*f (D-j) ≤ f i*f (D-1-j)) :
    0 ≤ defect p g i j := by
  unfold defect
  rw [hi, hi', hj, hj']
  have h := cross_reflection_nonneg p (j-i) (f i) (f (i+1))
    (f (D-1-j)) (f (D-j)) (by omega) (by omega) (by omega)
    (hn _) (hn _) (hn _) (hn _) hprod
  nlinarith only [h]

/-- On an interval with nonnegative coefficients, a local PC inequality
bounds each nonzero next coefficient from below. -/
lemma pc_neighbor_bound (p a b c : ℤ)
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (hpc : 0 ≤ (p+1)*b^2-b*(a+c)-(p-1)*a*c) :
    a ≤ (p+1)*b := by
  have h1 := mul_nonneg hb.le hc
  have h2 := mul_nonneg (show 0 ≤ p-1 by omega) (mul_nonneg ha hc)
  have h3 : 0 ≤ b*((p+1)*b-a) := by nlinarith only [h1,h2,hpc]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h3 hb)

/-- At the odd central crossing, the sign change doubles the central
difference. Even in the maximal-gap case, the neighboring PC bound
absorbs the extra term. -/
lemma central_bridge_nonneg (p dist a b : ℤ)
    (hp : 1 ≤ p) (hd0 : 0 ≤ dist) (hgap : 2*dist ≤ p+1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ (p+1)*b) :
    0 ≤ p*(a+b)+2*dist*(b-a) := by
  by_cases h : a ≤ b
  · exact add_nonneg (mul_nonneg (by omega) (add_nonneg ha hb))
      (mul_nonneg (by omega) (sub_nonneg.mpr h))
  · have h1 := mul_le_mul_of_nonpos_right hgap (sub_nonpos.mpr (le_of_not_ge h))
    have h2 := mul_nonneg (show 0 ≤ p by omega) hb
    nlinarith only [h1,h2,hab]

theorem defect_at_central_bridge (p i j A a b : ℤ) (g : ℤ → ℤ)
    (hp : 1 ≤ p) (hij : i ≤ j) (hgap : 2*(j-i) ≤ p+1)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ (p+1)*b)
    (hi : g i = A) (hi' : g (i+1) = -A)
    (hj : g j = -b) (hj' : g (j+1) = -a) :
    0 ≤ defect p g i j := by
  unfold defect
  rw [hi,hi',hj,hj']
  have h := mul_nonneg hA (central_bridge_nonneg p (j-i) a b hp (by omega)
    hgap ha hb hab)
  nlinarith only [h]

/-- The anti-diagonal product inequalities need only be checked on
one diagonal. Ordered ratio inequalities propagate them to all pairs
above it. The finite support is [0,M]; its zero extension is allowed. -/
theorem antidiagonal_extend (f : ℤ → ℤ) (M H : ℤ) (hMH : M ≤ H)
    (hn : ∀ t, 0 ≤ f t)
    (hpos : ∀ t, 0 ≤ t → t ≤ M → 0 < f t)
    (hcross : ∀ i j, i ≤ j → f i*f (j+1) ≤ f (i+1)*f j)
    (hline : ∀ i j, 0 ≤ i → i ≤ M → 0 ≤ j → j ≤ M →
      i+j = H → f (i+1)*f (j+1) ≤ f i*f j) :
    ∀ i j, 0 ≤ i → i ≤ M → 0 ≤ j → j ≤ M →
      H ≤ i+j → f (i+1)*f (j+1) ≤ f i*f j := by
  intro i j hi hiM hj hjM hij
  let t := H-j
  have ht0 : 0 ≤ t := by dsimp [t]; omega
  have hti : t ≤ i := by dsimp [t]; omega
  have htM : t ≤ M := hti.trans hiM
  have h0 := hline t j ht0 htM hj hjM (by dsimp [t]; ring)
  have h1 := mul_le_mul_of_nonneg_right (hcross t i hti) (hn (j+1))
  have h2 := mul_le_mul_of_nonneg_right h0 (hn i)
  have h3 : f t*(f (i+1)*f (j+1)) ≤ f t*(f i*f j) := by
    nlinarith only [h1,h2]
  exact (mul_le_mul_iff_right₀ (hpos t ht0 htM)).mp h3

/-- An ordered binomial wedge has distance at most (p+1)/2 whenever
both entries in its positive product are nonzero. -/
theorem positive_wedge_gap (p h i j : ℤ) (B : ℤ → ℤ)
    (hs : ∀ t, B t ≠ 0 → 0 ≤ t ∧ t ≤ p)
    (hw : 0 < B (h-2*i-1)*B (h-2*j)-B (h-2*i)*B (h-2*j-1))
    (hn : ∀ t, 0 ≤ B t) :
    2*(j-i) ≤ p+1 := by
  have hother := mul_nonneg (hn (h-2*i)) (hn (h-2*j-1))
  have hm : 0 < B (h-2*i-1)*B (h-2*j) := by omega
  have hne1 : B (h-2*i-1) ≠ 0 := by
    intro hzero
    rw [hzero,zero_mul] at hm
    omega
  have hne2 : B (h-2*j) ≠ 0 := by
    intro hzero
    rw [hzero,mul_zero] at hm
    omega
  obtain ⟨h1,h2⟩ := hs _ hne1
  obtain ⟨h3,h4⟩ := hs _ hne2
  omega

#print axioms defect_cross_of_product
#print axioms defect_at_central_bridge
#print axioms antidiagonal_extend
#print axioms positive_wedge_gap

end Swarm.BBFM7.SignedCross
