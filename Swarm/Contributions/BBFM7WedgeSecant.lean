import Swarm.Contributions.BBFM7ReflectedWedgeMetric

/-! Ordered triangle inequality from local log-concavity and interval
support. This abstracts the stride-two binomial row used in the
nonlocal-defect identity. -/

open Finset
open scoped BigOperators

namespace BBFM7.ReflectedWedgeMetric

def diff (f : ℤ → ℝ) (i : ℤ) : ℝ := f (i + 1) - f i

theorem diff_mono_on (f : ℤ → ℝ) (a b : ℤ)
    (h : ∀ i : ℤ, a ≤ i → i + 2 ≤ b → diff f i ≤ diff f (i + 1))
    (i j : ℤ) (hai : a ≤ i) (hij : i ≤ j) (hjb : j + 1 ≤ b) :
    diff f i ≤ diff f j := by
  let n : ℕ := (j - i).toNat
  have hn : j = i + (n : ℤ) := by
    dsimp [n]
    omega
  have aux : ∀ m : ℕ, i + (m : ℤ) + 1 ≤ b →
      diff f i ≤ diff f (i + (m : ℤ)) := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      have hm' : i + (m : ℤ) + 1 ≤ b := by omega
      have hs := h (i + (m : ℤ)) (by omega) (by omega)
      have he : i + ((m + 1 : ℕ) : ℤ) = i + (m : ℤ) + 1 := by omega
      rw [he]
      exact (ih hm').trans hs
  rw [hn]
  exact aux n (by omega)

theorem sum_diff (f : ℤ → ℝ) (i : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range n, diff f (i + (k : ℤ))) =
      f (i + (n : ℤ)) - f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have he : i + ((n + 1 : ℕ) : ℤ) = i + (n : ℤ) + 1 := by omega
    rw [he]
    unfold diff
    ring

/-- Discrete convexity on an integer interval implies its secant bound. -/
theorem convex_secant (f : ℤ → ℝ) (i t j : ℤ)
    (hit : i ≤ t) (htj : t ≤ j)
    (h : ∀ k : ℤ, i ≤ k → k + 2 ≤ j → diff f k ≤ diff f (k + 1)) :
    ((j : ℝ) - (i : ℝ)) * f t ≤
      ((j : ℝ) - (t : ℝ)) * f i + ((t : ℝ) - (i : ℝ)) * f j := by
  by_cases h1 : t = i
  · subst t
    ring_nf
    exact le_rfl
  by_cases h2 : t = j
  · subst t
    ring_nf
    exact le_rfl
  let n := (t - i).toNat
  let m := (j - t).toNat
  have hn : i + (n : ℤ) = t := by dsimp [n]; omega
  have hm : t + (m : ℤ) = j := by dsimp [m]; omega
  have ht : t + 1 ≤ j := by omega
  have hl : f t - f i ≤ (n : ℝ) * diff f t := calc
    _ = ∑ k ∈ Finset.range n, diff f (i + (k : ℤ)) := by
      rw [sum_diff, hn]
    _ ≤ ∑ _k ∈ Finset.range n, diff f t := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      exact diff_mono_on f i j h _ t (by omega) (by omega) ht
    _ = _ := by simp [nsmul_eq_mul]
  have hr : (m : ℝ) * diff f t ≤ f j - f t := calc
    _ = ∑ _k ∈ Finset.range m, diff f t := by simp [nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range m, diff f (t + (k : ℤ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      exact diff_mono_on f i j h t _ hit (by omega) (by omega)
    _ = _ := by rw [sum_diff, hm]
  have hnr : (n : ℝ) = (t : ℝ) - (i : ℝ) := by
    have e : (n : ℤ) = t - i := by omega
    exact_mod_cast e
  have hmr : (m : ℝ) = (j : ℝ) - (t : ℝ) := by
    have e : (m : ℤ) = j - t := by omega
    exact_mod_cast e
  have hp := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hq := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [hnr, hmr] at hp hq
  linarith only [hp,hq]

def wedge (b : ℤ → ℝ) (i j : ℤ) : ℝ :=
  |(j : ℝ) - (i : ℝ)| * b i * b j

theorem wedge_symm (b : ℤ → ℝ) (i j : ℤ) : wedge b i j = wedge b j i := by
  unfold wedge
  rw [abs_sub_comm (j : ℝ) (i : ℝ)]
  ring

/-- Every nonnegative log-concave row with no internal zero produces
the required ordered wedge triangle. -/
theorem wedge_ordered_triangle (b : ℤ → ℝ)
    (hn : ∀ i, 0 ≤ b i)
    (hpos : ∀ i t j : ℤ, i ≤ t → t ≤ j → 0 < b i → 0 < b j → 0 < b t)
    (hLC : ∀ i : ℤ, b i * b (i + 2) ≤ (b (i + 1))^2)
    (i t j : ℤ) (hit : i ≤ t) (htj : t ≤ j) :
    wedge b i j ≤ wedge b i t + wedge b t j := by
  have hitR : (i : ℝ) ≤ (t : ℝ) := by exact_mod_cast hit
  have htjR : (t : ℝ) ≤ (j : ℝ) := by exact_mod_cast htj
  unfold wedge
  rw [abs_of_nonneg (sub_nonneg.mpr (hitR.trans htjR)),
    abs_of_nonneg (sub_nonneg.mpr hitR), abs_of_nonneg (sub_nonneg.mpr htjR)]
  apply wedge_triangle (i : ℝ) (t : ℝ) (j : ℝ) (b i) (b t) (b j)
    hitR htjR (hn i) (hn t) (hn j) (hpos i t j hit htj)
  intro hi ht hj
  have hconv : ∀ k : ℤ, i ≤ k → k + 2 ≤ j →
      diff (fun x => 1 / b x) k ≤ diff (fun x => 1 / b x) (k + 1) := by
    intro k hik hkj
    have ha := hpos i k j hik (by omega) hi hj
    have hb := hpos i (k + 1) j (by omega) (by omega) hi hj
    have hc := hpos i (k + 2) j (by omega) hkj hi hj
    have hmid := reciprocal_midpoint (b k) (b (k + 1)) (b (k + 2)) ha hb hc (hLC k)
    unfold diff
    rw [show k + 1 + 1 = k + 2 by omega]
    have hnon : 0 ≤ (1 / b k + 1 / b (k + 2)) - 2 / b (k + 1) :=
      sub_nonneg.mpr hmid
    have hdiff : (1 / b (k + 2) - 1 / b (k + 1)) -
        (1 / b (k + 1) - 1 / b k) =
        (1 / b k + 1 / b (k + 2)) - 2 / b (k + 1) := by ring
    rw [← hdiff] at hnon
    exact sub_nonneg.mp hnon
  have hsec := convex_secant (fun x => 1 / b x) i t j hit htj hconv
  simpa [div_eq_mul_inv] using hsec

end BBFM7.ReflectedWedgeMetric
