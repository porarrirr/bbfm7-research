import Swarm.Contributions.BBFM7SourcePathMoments
import Mathlib.Tactic

/-! Stronger source-level tail bounds by recursive comparison of literal
prefix evaluations. The suffix need not be encoded as a set of complete
paths. This is complementary to the path-injection argument of PR #165.
-/

open Polynomial Finset BinaryResearch
open scoped BigOperators
namespace Swarm.BBFM7.SourcePathKernel

noncomputable def multiRatio : ℕ → ℝ → ℕ → ℝ
  | 0, _, _ => 1
  | d+1, z, h => rho z ^ h * multiRatio d (z^2) (h/2)

lemma multiRatio_nonnegative (d : ℕ) (z : ℝ) (h : ℕ) :
    0 ≤ multiRatio d z h := by
  induction d generalizing z h with
  | zero => simp [multiRatio]
  | succ d ih =>
    rw [multiRatio]
    exact mul_nonneg (pow_nonneg (rho_nonneg z) _) (ih _ _)

/-- A shifted block comparison implies a shifted PREFIX comparison.
The unused initial blocks in the larger prefix are positive. -/
theorem prefix_shift_of_blocks (m a h : ℕ) (hm : a+h ≤ m)
    (z C : ℝ) (hz : 0 ≤ z) (hC : 0 ≤ C)
    (hb : ∀ j ≤ a, mass z (sourceBlock m j) ≤
      C * mass z (sourceBlock m (h+j))) :
    mass z (prefixNumerator m a) ≤
      C * mass z (prefixNumerator m (a+h)) := by
  rw [prefixNumerator_eq_blocks m a (by omega),
    prefixNumerator_eq_blocks m (a+h) hm, map_sum, map_sum]
  calc
    _ ≤ ∑ j ∈ range (a+1), C * mass z (sourceBlock m (h+j)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact hb j (by have := Finset.mem_range.mp hj; omega)
    _ = C * (∑ j ∈ range (a+1), mass z (sourceBlock m (h+j))) := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      rw [show a+h+1 = h+(a+1) by omega, Finset.sum_range_add (fun j => mass z (sourceBlock m j)) h (a+1)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg (fun j _ =>
        mass_nonnegative z hz _ (sourceBlock_nonneg m j)))

lemma block_factor_shift (m j h : ℕ) (hm : j+h ≤ m)
    (z : ℝ) (hz : 0 < z) :
    (1+z)^(2*j) * (1+z^2)^(m-j) =
      rho z ^ h * ((1+z)^(2*(j+h)) * (1+z^2)^(m-(j+h))) := by
  let A : ℝ := 1+z
  let B : ℝ := 1+z^2
  change A^(2*j) * B^(m-j) =
    (B/A^2)^h * (A^(2*(j+h)) * B^(m-(j+h)))
  rw [div_pow, show m-j = m-(j+h)+h by omega,
    pow_add B (m-(j+h)) h, show 2*(j+h) = 2*j+2*h by omega,
    pow_add A (2*j) (2*h), pow_mul A 2 h]
  have hA : 0 < A := by dsimp [A]; positivity
  have hn : (A^2)^h ≠ 0 := pow_ne_zero h (pow_ne_zero 2 (ne_of_gt hA))
  field_simp [hn, ne_of_gt hA]

lemma block_shift_of_child (m j h : ℕ) (hm : j+h ≤ m)
    (z C : ℝ) (hz : 0 < z)
    (hc : mass (z^2) (prefixNumerator (m/2) (j/2)) ≤
      C * mass (z^2) (prefixNumerator (m/2) ((j+h)/2))) :
    mass z (sourceBlock m j) ≤ rho z ^ h * C * mass z (sourceBlock m (j+h)) := by
  rw [mass_block m j (by omega), mass_block m (j+h) hm]
  calc
    _ ≤ (1+z)^(2*j) * (1+z^2)^(m-j) *
        (C * mass (z^2) (prefixNumerator (m/2) ((j+h)/2))) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by rw [block_factor_shift m j h hm z hz]; ring

/-- Exact multiscale likelihood-ratio domination directly on the actual
polynomial. Expanding multiRatio gives the factor
product rho(z^(2^i))^floor(h/2^i). No measure-theoretic hypothesis. -/
theorem prefix_multiscale (d m a h : ℕ) (hm : a+h ≤ m)
    (z : ℝ) (hz : 0 < z) :
    mass z (prefixNumerator m a) ≤
      multiRatio d z h * mass z (prefixNumerator m (a+h)) := by
  induction d generalizing m a h z with
  | zero =>
    simp only [multiRatio, one_mul]
    exact mass_prefix_mono m a (a+h) (by omega) hm z hz.le
  | succ d ih =>
    apply prefix_shift_of_blocks m a h hm z (multiRatio (d+1) z h)
      hz.le (multiRatio_nonnegative _ _ _)
    intro j hj
    have hjm : j+h ≤ m := by omega
    have hp := ih (m/2) (j/2) (h/2) (by omega) (z^2) (sq_pos_of_pos hz)
    have hm' := mass_prefix_mono (m/2) (j/2+h/2) ((j+h)/2)
      (by omega) (by omega) (z^2) (sq_nonneg z)
    have hc := hp.trans (mul_le_mul_of_nonneg_left hm'
      (multiRatio_nonnegative d (z^2) (h/2)))
    have hblock := block_shift_of_child m j h hjm z (multiRatio d (z^2) (h/2)) hz hc
    simpa only [multiRatio, Nat.add_comm h j] using hblock

theorem block_multiscale (d m j h : ℕ) (hm : j+h ≤ m)
    (z : ℝ) (hz : 0 < z) :
    mass z (sourceBlock m j) ≤
      multiRatio (d+1) z h * mass z (sourceBlock m (j+h)) := by
  have hp := prefix_multiscale d (m/2) (j/2) (h/2)
    (by omega) (z^2) (sq_pos_of_pos hz)
  have hm' := mass_prefix_mono (m/2) (j/2+h/2) ((j+h)/2)
    (by omega) (by omega) (z^2) (sq_nonneg z)
  exact block_shift_of_child m j h hm z _ hz
    (hp.trans (mul_le_mul_of_nonneg_left hm' (multiRatio_nonnegative _ _ _)))

theorem actual_excess_multiscale_pointwise (d m a b e h : ℕ)
    (ha : a ≤ m) (z : ℝ) (hz : 0 < z) :
    excessWeight m a b z (e+h) ≤
      multiRatio (d+1) z h * excessWeight m a b z e := by
  by_cases hh : e+h ≤ a-b
  · have he : e ≤ a-b := by omega
    have hja : a-(e+h)+h = a-e := by omega
    have hb := block_multiscale d m (a-(e+h)) h (by omega) z hz
    rw [hja] at hb
    simpa only [excessWeight, ite_eq_left hh, ite_eq_left he] using hb
  · rw [excessWeight, ite_eq_right hh]
    exact mul_nonneg (multiRatio_nonnegative _ _ _)
      (excessWeight_nonneg m a b z hz.le e)

/-- Stronger actual conditional tail, for any depth of the comparison.
The last summands are automatically zero by the literal cutoff. -/
theorem actual_excess_multiscale_tail (d m a b h : ℕ)
    (ha : a ≤ m) (z : ℝ) (hz : 0 < z) :
    (∑ i ∈ range (a-b+1), excessWeight m a b z (i+h)) ≤
      multiRatio (d+1) z h * ∑ i ∈ range (a-b+1), excessWeight m a b z i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ =>
    actual_excess_multiscale_pointwise d m a b i h ha z hz)


lemma rho_fine_upper (z : ℝ) (hlo : 3/5 ≤ z) (hhi : z ≤ 1) :
    rho z ≤ 8/15 := by
  have hz : 0 < z := by linarith
  unfold rho
  apply (div_le_iff₀ (show 0 < (1+z)^2 by positivity)).2
  have hs := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  nlinarith only [hs, hlo]

lemma rho_coarse_upper (z : ℝ) (hlo : 3/8 ≤ z) (hhi : z ≤ 1) :
    rho z ≤ 73/121 := by
  have hz : 0 < z := by linarith
  unfold rho
  apply (div_le_iff₀ (show 0 < (1+z)^2 by positivity)).2
  have hs := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  nlinarith only [hs, hlo]

/-- The last fine level has a larger next-stride ratio than an interior
fine level, so use the weaker 73/121 for that ratio uniformly. -/
theorem actual_fine_two_step (m a b e : ℕ) (ha : a ≤ m)
    (z : ℝ) (hlo : 3/5 ≤ z) (hhi : z ≤ 1) (hcoarse : 3/8 ≤ z^2) :
    excessWeight m a b z (e+2) ≤
      (4672/27225)*excessWeight m a b z e := by
  have hz : 0 < z := by linarith
  have hz2 : z^2 ≤ 1 := by
    have hp := mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 1+z by positivity)
    nlinarith only [hp]
  have h1 := rho_fine_upper z hlo hhi
  have h2 := rho_coarse_upper (z^2) hcoarse hz2
  have hp := mul_le_mul h1 h1 (rho_nonneg z) (show 0 ≤ (8/15:ℝ) by norm_num)
  have hp' : rho z ^ 2 ≤ (8/15:ℝ)^2 := by simpa only [pow_two] using hp
  have hh := mul_le_mul hp' h2 (rho_nonneg (z^2)) (sq_nonneg (8/15:ℝ))
  have hf : multiRatio 2 z 2 ≤ (4672/27225:ℝ) := by
    norm_num [multiRatio] at hh ⊢
    exact hh
  exact (actual_excess_multiscale_pointwise 1 m a b e 2 ha z hz).trans
    (mul_le_mul_of_nonneg_right hf (excessWeight_nonneg m a b z hz.le e))

/-- Scalar payment after summing the exact two-scale tail bound.
All terms are unnormalized; S0 is the total path weight. -/
theorem two_scale_moment_budget (S0 S1 S2 : ℝ) (h0 : 0 ≤ S0)
    (h1 : (1-4672/27225)*S1 ≤ (8/15+4672/27225)*S0)
    (h2 : (1-4672/27225)*S2 ≤
      (8/15+3*(4672/27225))*S0+4*(4672/27225)*S1) :
    S1 ≤ (6/7)*S0 ∧ S2 ≤ 2*S0 := by
  constructor
  · linarith only [h1, h0]
  · linarith only [h1, h2, h0]

/-- This sharper invariant is paid by the exact two-scale excess moments,
rather than the one-scale geometric moments used in PR #162. -/
theorem lag_square_invariant_13 {ι : Type*} (s : Finset ι) (w l p e : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hl : ∀ i ∈ s, 0 ≤ l i)
    (hp : ∀ i ∈ s, 0 ≤ p i) (he : ∀ i ∈ s, 0 ≤ e i)
    (hrec : ∀ i ∈ s, l i ≤ (p i+1)/2+e i)
    (hW : (∑ i ∈ s, w i) = 1)
    (hP : (∑ i ∈ s, w i*(p i)^2) ≤ 13)
    (hE : (∑ i ∈ s, w i*e i) ≤ 6/7)
    (hE2 : (∑ i ∈ s, w i*(e i)^2) ≤ 2) :
    (∑ i ∈ s, w i*(l i)^2) ≤ 13 := by
  have hsum :
      (∑ i ∈ s, w i*(l i)^2) ≤
        ∑ i ∈ s, w i*((p i)^2/2+2*(e i)^2+2*e i+1/2) :=
    Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left
        (lag_square_pointwise _ _ _ (hl i hi) (hp i hi) (he i hi) (hrec i hi))
        (hw i hi))
  have hid :
      (∑ i ∈ s, w i*((p i)^2/2+2*(e i)^2+2*e i+1/2)) =
        (1/2)*(∑ i ∈ s, w i*(p i)^2) + 2*(∑ i ∈ s, w i*(e i)^2) +
          2*(∑ i ∈ s, w i*e i) + (1/2)*(∑ i ∈ s, w i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hid, hW] at hsum
  linarith only [hsum, hP, hE, hE2]

/-- The original central certificate therefore has four extra square
units of slack even when W=2 (the positive core previously used W>=8). -/
theorem central_budget_saving (A D U : ℝ) (hU : 0 ≤ U) :
    A+5/4+D^2+(3+U)^2+4 ≤ A+2+D^2+(7/2+U)^2 := by
  nlinarith only [hU]

#print axioms prefix_multiscale
#print axioms actual_excess_multiscale_tail

end Swarm.BBFM7.SourcePathKernel
