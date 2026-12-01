import Swarm.Contributions.BBFM7RetainedFourier
import Swarm.Contributions.BBFM7GaussianCutoffTail

/-! Exact finite-arc transport and the bounded-sine improvement of the
retained Fourier telescope. The weighted law is arbitrary; in particular
no independence of its path coordinates is used. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.RetainedFourier.ClippedPhase

noncomputable section

def rotatedGap (l : List Factor) (phase : ℝ) : ℝ :=
  Real.cos phase * ((l.map toComplex).prod).re -
  Real.sin phase * ((l.map toComplex).prod).im -
  Real.cos phase * (l.map Factor.gauss).prod

theorem abs_sin_clipped (x : ℝ) :
    |Real.sin x| ≤ min 1 |x| := by
  apply le_min
  · exact abs_le.mpr ⟨Real.neg_one_le_sin x, Real.sin_le_one x⟩
  · exact Real.abs_sin_le_abs

theorem rotated_product_error_clipped (l : List Factor)
    (h : ∀ a ∈ l, Valid a) (phase : ℝ) :
    |rotatedGap l phase| ≤
      retained 1 l * sumE l + retained 2 l * pairI l +
      min 1 |phase| * (retained 1 l * sumI l) := by
  have hi := (raw_nonneg l h).1
  have hr := retained_nonneg l h 1
  have hs := mul_le_mul_of_nonneg_right (abs_sin_clipped phase)
    (mul_nonneg hr hi)
  exact (rotated_product_error l h phase).trans
    (add_le_add_right hs _)

/-- Finite normalized expectations of the phase sine use the smaller
of the unit bound and the actual L2 phase bound. -/
theorem weighted_sine_clipped {ι : Type*} (s : Finset ι)
    (w phase : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hn : ∑ i ∈ s, w i = 1) (A : ℝ) (hA : 0 ≤ A)
    (hsq : ∑ i ∈ s, w i * (phase i)^2 ≤ A^2) :
    ∑ i ∈ s, w i * |Real.sin (phase i)| ≤ min 1 A := by
  let M : ℝ := ∑ i ∈ s, w i * |phase i|
  have hm : 0 ≤ M := Finset.sum_nonneg
    (fun i hi => mul_nonneg (hw i hi) (abs_nonneg _))
  have hv : 0 ≤ ∑ i ∈ s, w i * (|phase i|-M)^2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have hid : (∑ i ∈ s, w i * (|phase i|-M)^2) =
      (∑ i ∈ s, w i * (phase i)^2)-M^2 := by
    calc
      _ = ∑ i ∈ s, (w i * (phase i)^2 -
          (2*M)*(w i * |phase i|) + M^2*w i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← sq_abs (phase i)]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hn]
        change _ - 2*M*M+M^2*1 = _ - M^2
        ring
  rw [hid] at hv
  have hma : M ≤ A := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h)
      (show 0 < M+A by linarith only [h,hA])
    nlinarith only [hp,hv,hsq]
  apply le_min
  · calc
      _ ≤ ∑ i ∈ s, w i * 1 :=
        Finset.sum_le_sum (fun i hi =>
          mul_le_mul_of_nonneg_left
            ((abs_sin_clipped (phase i)).trans (min_le_left _ _)) (hw i hi))
      _ = 1 := by simpa using hn
  · have hh : (∑ i ∈ s, w i * |Real.sin (phase i)|) ≤ M :=
      Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_left
          ((abs_sin_clipped (phase i)).trans (min_le_right _ _)) (hw i hi))
    exact hh.trans hma

/-- Average the signed retained-product comparison under a finite
normalized nonnegative path law. The cubic cross term is clipped after
averaging; the fourth and pair terms remain unchanged. -/
theorem weighted_rotated_product_error {ι : Type*} (s : Finset ι)
    (w phase : ι → ℝ) (ls : ι → List Factor)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hn : ∑ i ∈ s, w i = 1)
    (hv : ∀ i ∈ s, ∀ a ∈ ls i, Valid a)
    (D U T A : ℝ) (hD : 0 ≤ D) (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hsq : ∑ i ∈ s, w i * (phase i)^2 ≤ A^2)
    (hpay : ∀ i ∈ s, retained 2 (ls i) ≤ D ∧
      sumE (ls i) ≤ U ∧ sumI (ls i) ≤ T) :
    (∑ i ∈ s, w i * |rotatedGap (ls i) (phase i)|) ≤
      D*(U+T^2/2+T*min 1 A) := by
  have hpt : ∀ i ∈ s, |rotatedGap (ls i) (phase i)| ≤
      D*(U+T^2/2+T*|Real.sin (phase i)|) := by
    intro i hi
    have hvalid := hv i hi
    obtain ⟨hr,he,ht⟩ := hpay i hi
    obtain ⟨hi0,he0,hp0⟩ := raw_nonneg (ls i) hvalid
    have h1 := (retained_mono (ls i) hvalid 1).trans hr
    have hsq' : (sumI (ls i))^2 ≤ T^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (add_nonneg hi0 hT)]
    have hp : pairI (ls i) ≤ T^2/2 :=
      (pairI_le_square (ls i)).trans (by linarith only [hsq'])
    have hb1 := mul_le_mul h1 he he0 hD
    have hb2 := mul_le_mul hr hp hp0 hD
    have hb3 := mul_le_mul_of_nonneg_left
      (mul_le_mul h1 ht hi0 hD) (abs_nonneg (Real.sin (phase i)))
    refine (rotated_product_error (ls i) hvalid (phase i)).trans ?_
    calc
      _ ≤ D*U+D*(T^2/2)+|Real.sin (phase i)| * (D*T) :=
        add_le_add (add_le_add hb1 hb2) hb3
      _ = _ := by ring
  have hs : (∑ i ∈ s, w i * |rotatedGap (ls i) (phase i)|) ≤
      ∑ i ∈ s, w i * (D*(U+T^2/2+T*|Real.sin (phase i)|)) :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (hw i hi))
  have heq : (∑ i ∈ s, w i * (D*(U+T^2/2+T*|Real.sin (phase i)|))) =
      D*(U+T^2/2+T*(∑ i ∈ s, w i * |Real.sin (phase i)|)) := by
    calc
      _ = ∑ i ∈ s, (D*(U+T^2/2)*w i + (D*T)*(w i*|Real.sin (phase i)|)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn]
        ring
  rw [heq] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (weighted_sine_clipped s w phase hw hn A hA hsq) hT) _) hD)

end
end Swarm.BBFM7.RetainedFourier.ClippedPhase

namespace BBFM7GaussianFiniteArc
open BBFM7GaussianCutoffTail MeasureTheory Set Filter
open scoped Topology

noncomputable section

private theorem arc_cont (d : ℝ) (n : ℕ) : Continuous (integrand d n) := by
  unfold integrand
  fun_prop

private theorem arc_tail_limit (d a : ℝ) (n : ℕ) (hd : 0 < d)
    (ha : 0 ≤ a) :
    Tendsto (fun b : ℝ => finiteMoment d a b n) atTop
      (𝓝 (tailMoment d a n)) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by
    have h := Nat.cast_nonneg (α := ℝ) n
    linarith
  have h : IntegrableOn (integrand d n) (Ioi (0 : ℝ)) := by
    convert integrableOn_rpow_mul_exp_neg_mul_sq hd hn using 1
    ext x
    simp [integrand, Real.rpow_natCast]
  exact intervalIntegral_tendsto_integral_Ioi a
    (h.mono_set (fun _ hx => lt_of_le_of_lt ha hx)) tendsto_id

/-- Exact finite-arc payment; no extension of every disjoint slab to
infinity is required. -/
theorem finite_tail_difference (d a b : ℝ) (n : ℕ) (hd : 0 < d)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    finiteMoment d a b n = tailMoment d a n - tailMoment d b n := by
  have hc := arc_cont d n
  have heq : (fun c : ℝ => finiteMoment d a c n) =
      (fun c : ℝ => finiteMoment d a b n + finiteMoment d b c n) := by
    funext c
    symm
    unfold finiteMoment
    exact intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable a b) (hc.intervalIntegrable b c)
  have h1 := arc_tail_limit d a n hd ha
  have h2 : Tendsto
      (fun c : ℝ => finiteMoment d a b n + finiteMoment d b c n)
      atTop (nhds (finiteMoment d a b n + tailMoment d b n)) :=
    tendsto_const_nhds.add (arc_tail_limit d b n hd (ha.trans hab))
  rw [heq] at h1
  have h := tendsto_nhds_unique h1 h2
  linarith only [h]

theorem finite_tail_budget (d a b : ℝ) (n : ℕ) (hd : 0 < d)
    (ha : 0 ≤ a) (hab : a ≤ b) (U L : ℝ)
    (hU : tailMoment d a n ≤ U) (hL : L ≤ tailMoment d b n) :
    finiteMoment d a b n ≤ U-L := by
  rw [finite_tail_difference d a b n hd ha hab]
  linarith only [hU,hL]

end
end BBFM7GaussianFiniteArc
