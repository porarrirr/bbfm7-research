import Swarm.Contributions.BBFM7ExponentialLag

/-!
The first deficient scale in the literal iterated conditional source law.
Charge a path once, at the first level with fewer than half the reference
singleton pairs. The dimensionless charge is (W / w)^3. No independence
of the successive lags and no assumed bound for a stopped event.
-/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.SourcePathKernel.JointMoments.Exponential.Stopped

noncomputable section

def badIndicator (m l : ℕ) : ℝ :=
  if m/2 < l then 1 else 0

/-- Expected width-cubed cost of the first deficient level, not the sum
of independently sampled marginal events. After stopping, subsequent
levels contribute nothing. s is the number of fine levels left. -/
def firstCost : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, _, _, _, _ => 0
  | s+1, m, a, b, z =>
    conditional m a b z (fun l =>
      if m/2 < l then (8:ℝ)^(s+1)
      else firstCost s (m/2) ((m-l)/2) 0 (z^2))

lemma conditional_zero (m a b : ℕ) (z : ℝ) :
    conditional m a b z (fun _ => 0) = 0 := by
  simp [conditional, weighted]

lemma conditional_scale (m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f : ℕ → ℝ) (c : ℝ) :
    conditional m a b z (fun l => c*f l) =
      c*conditional m a b z f := by
  simpa only [zero_mul, add_zero] using
    conditional_linear m a b ha z hz f f c 0 0

lemma conditional_sum (m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z)
    (f : ℕ → ℕ → ℝ) (n : ℕ) :
    conditional m a b z (fun l => ∑ i ∈ range n, f i l) =
      ∑ i ∈ range n, conditional m a b z (f i) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, conditional_zero]
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    simpa only [one_mul, add_zero, ih] using
      conditional_linear m a b ha z hz (fun l => ∑ i ∈ range n, f i l) (f n) 1 1 0

lemma path_zero (d m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z) :
    pathExpect d m a b z (fun _ => 0) = 0 := by
  simpa only [zero_mul, zero_add] using
    path_linear d m a b ha z hz (fun _ => 0) (fun _ => 0) 0 0 0

lemma path_bad_nonneg (d m a b c : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ pathExpect d m a b z (badIndicator c) := by
  have h := path_mono d m a b ha z hz (fun _ => 0) (badIndicator c) (by
    intro l _
    unfold badIndicator
    split <;> norm_num)
  rwa [path_zero d m a b ha z hz] at h

/-- Reverse level index u: w=2^(s-1-u), so (W/w)^3=8^(u+1). -/
def marginalTerm (s m a b : ℕ) (z : ℝ) (u : ℕ) : ℝ :=
  (8:ℝ)^(u+1)*pathExpect (s-1-u) m a b z
    (badIndicator (levelRow (s-1-u) m))

def marginalScore (s m a b : ℕ) (z : ℝ) : ℝ :=
  ∑ u ∈ range s, marginalTerm s m a b z u

lemma marginalScore_nonneg (s m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ marginalScore s m a b z := by
  unfold marginalScore
  apply Finset.sum_nonneg
  intro u _
  exact mul_nonneg (by positivity) (path_bad_nonneg _ _ _ _ _ ha z hz)

lemma marginalTerm_root (s m a b : ℕ) (z : ℝ) :
    marginalTerm (s+1) m a b z s =
      (8:ℝ)^(s+1)*conditional m a b z (badIndicator m) := by
  unfold marginalTerm
  rw [show s+1-1-s=0 by omega]
  rfl

lemma marginalTerm_child (s m a b u : ℕ) (hu : u < s) (ha : a ≤ m)
    (z : ℝ) (hz : 0 ≤ z) :
    marginalTerm (s+1) m a b z u =
      conditional m a b z
        (fun l => marginalTerm s (m/2) ((m-l)/2) 0 (z^2) u) := by
  unfold marginalTerm
  rw [show s+1-1-u=(s-1-u)+1 by omega]
  simp only [pathExpect, levelRow]
  exact (conditional_scale m a b ha z hz _ _).symm

lemma marginalScore_succ (s m a b : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z) :
    marginalScore (s+1) m a b z =
      (8:ℝ)^(s+1)*conditional m a b z (badIndicator m) +
        conditional m a b z (fun l => marginalScore s (m/2) ((m-l)/2) 0 (z^2)) := by
  unfold marginalScore
  rw [Finset.sum_range_succ, marginalTerm_root, conditional_sum m a b ha z hz]
  have h : (∑ u ∈ range s, marginalTerm (s+1) m a b z u) =
      ∑ u ∈ range s, conditional m a b z
        (fun l => marginalTerm s (m/2) ((m-l)/2) 0 (z^2) u) := by
    apply Finset.sum_congr rfl
    intro u hu
    exact marginalTerm_child s m a b u (Finset.mem_range.mp hu) ha z hz
  rw [h, add_comm]

/-- The stopped event is bounded by the actual marginals. The proof
charges all deficient levels on an enlarged event, with the same
conditional transition; it never changes the source law. -/
theorem firstCost_le_marginals (s m a b : ℕ) (ha : a ≤ m)
    (z : ℝ) (hz : 0 ≤ z) :
    firstCost s m a b z ≤ marginalScore s m a b z := by
  induction s generalizing m a b z with
  | zero => simp [firstCost, marginalScore]
  | succ s ih =>
    rw [firstCost, marginalScore_succ s m a b ha z hz]
    have hlin : conditional m a b z
        (fun l => (8:ℝ)^(s+1)*badIndicator m l +
          marginalScore s (m/2) ((m-l)/2) 0 (z^2)) =
        (8:ℝ)^(s+1)*conditional m a b z (badIndicator m) +
          conditional m a b z (fun l => marginalScore s (m/2) ((m-l)/2) 0 (z^2)) := by
      simpa only [one_mul, add_zero] using
        conditional_linear m a b ha z hz (badIndicator m)
          (fun l => marginalScore s (m/2) ((m-l)/2) 0 (z^2)) ((8:ℝ)^(s+1)) 1 0
    rw [← hlin]
    apply conditional_mono m a b ha z hz
    intro l _
    by_cases hb : m/2 < l
    · have hnn := marginalScore_nonneg s (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z)
      simpa only [hb, ↓reduceIte, badIndicator, mul_one] using
        (le_add_of_nonneg_right hnn : (8:ℝ)^(s+1) ≤
          (8:ℝ)^(s+1) + marginalScore s (m/2) ((m-l)/2) 0 (z^2))
    · simpa only [hb, ↓reduceIte, badIndicator, mul_zero, zero_add] using
        ih (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z)

/-- Literal dyadic capacity bound, valid for arbitrary depth. -/
lemma capacity_lower (i u m M : ℕ) (hm : 2^(i+u)*M ≤ m) :
    2^u*M ≤ levelRow i m := by
  induction i generalizing m with
  | zero => simpa [levelRow] using hm
  | succ i ih =>
    have he : 2^(i+1+u)*M = 2*(2^(i+u)*M) := by
      rw [show i+1+u=i+u+1 by omega, pow_succ]
      ring
    rw [he] at hm
    exact ih (m/2) (by omega)

lemma levelTilt_pow (i : ℕ) (z : ℝ) : levelTilt i z = z^((2:ℕ)^i) := by
  induction i generalizing z with
  | zero => simp [levelTilt]
  | succ i ih =>
    rw [levelTilt, ih, ← pow_mul, pow_succ, Nat.mul_comm]

lemma pow_two_mono (i s : ℕ) (hi : i ≤ s) : (2:ℕ)^i ≤ 2^s := by
  have hs : s=i+(s-i) := by omega
  calc
    2^i = 2^i*1 := by simp
    _ ≤ 2^i*2^(s-i) := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))
    _ = 2^s := by rw [← pow_add, ← hs]

/-- The only tilt hypothesis is the original coarse rational tilt y=z^W
in [3/8,1]; every preceding fine level then meets #209's hypotheses. -/
lemma fine_tilt_range (s : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hy : 3/8 ≤ z^((2:ℕ)^s)) (i : ℕ) (hi : i < s) :
    3/5 ≤ levelTilt i z ∧ levelTilt i z ≤ 1 ∧
      3/8 ≤ (levelTilt i z)^2 := by
  have hnon : 0 ≤ levelTilt i z := by rw [levelTilt_pow]; positivity
  have hu : levelTilt i z ≤ 1 := by
    rw [levelTilt_pow]
    simpa using (pow_index_antitone z hz.le hz1 (Nat.zero_le ((2:ℕ)^i)))
  have hsq : 3/8 ≤ (levelTilt i z)^2 := by
    rw [← tilt_next, levelTilt_pow]
    exact hy.trans (pow_index_antitone z hz.le hz1 (pow_two_mono (i+1) s (by omega)))
  have hlo : 3/5 ≤ levelTilt i z := by
    by_contra! h
    have hp := mul_pos (show 0 < 3/5-levelTilt i z by linarith)
      (show 0 < 3/5+levelTilt i z by linarith)
    nlinarith only [hp, hsq]
  exact ⟨hlo, hu, hsq⟩

/-- Uniform dimensionless payment for the actual stopped path law, for
both source (b=0) and root-restricted core (b=1).  The capacity assumption
holds for M=floor(m/W), W=2^s.  No lag independence, source curvature,
interval certificate or prior-row induction hypothesis is used. -/
theorem actual_first_deficiency_budget (s m b M : ℕ) (hM : 256 ≤ M)
    (hm : 2^s*M ≤ m) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1)
    (hy : 3/8 ≤ z^((2:ℕ)^s)) :
    firstCost s m m b z ≤ 16*63*(4/9:ℝ)^257 := by
  apply (firstCost_le_marginals s m m b le_rfl z hz.le).trans
  refine le_trans ?_ (deficiency_budget M s hM)
  unfold marginalScore
  apply Finset.sum_le_sum
  intro u hu
  have hus := Finset.mem_range.mp hu
  let d := s-1-u
  have hds : d+(u+1)=s := by dsimp [d]; omega
  have hcap : 2^(u+1)*M ≤ levelRow d m := by
    apply capacity_lower
    rw [hds]
    exact hm
  rw [pow_succ, show 2^u*2*M=2*(2^u*M) by ring] at hcap
  have hhalf : 2^u*M ≤ levelRow d m/2 := by omega
  have hf : ∀ i ≤ d, 3/5 ≤ levelTilt i z ∧ levelTilt i z ≤ 1 ∧
      3/8 ≤ (levelTilt i z)^2 := by
    intro i hi
    exact fine_tilt_range s z hz hz1 hy i (by dsimp [d] at hi; omega)
  have htail := tail_probability_le d m b (2^u*M+1) z hf
  have hmono := path_mono d m m b le_rfl z hz.le
      (badIndicator (levelRow d m)) (fun l => if 2^u*M+1 ≤ l then 1 else 0) (by
        intro l _
        unfold badIndicator
        by_cases h1 : levelRow d m / 2 < l
        · have h2 : 2^u*M+1 ≤ l := by omega
          simp [h1, h2]
        · by_cases h2 : 2^u*M+1 ≤ l <;> simp [h1, h2])
  change (8:ℝ)^(u+1)*pathExpect d m m b z (badIndicator (levelRow d m)) ≤ _
  unfold deficiencyTerm
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (hmono.trans htail) (pow_nonneg (by norm_num : 0 ≤ (8:ℝ)) _)

/-- An earlier nondeficient fine level supplies at least 510 literal
singleton bits even after two root-unit deletions. In particular it
supplies all three untouched masks and the 128 classification masks. -/
theorem sufficient_singletons (m l q : ℕ) (hm : 512 ≤ m) (hl : l ≤ m/2)
    (hq : q ≤ 2) : 510 ≤ 2*(m-l)-q := by omega

end
#print axioms firstCost_le_marginals
#print axioms actual_first_deficiency_budget
#print axioms sufficient_singletons
end Swarm.BBFM7.SourcePathKernel.JointMoments.Exponential.Stopped
