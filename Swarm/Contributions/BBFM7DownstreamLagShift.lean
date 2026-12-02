import BBFM.Binary.Results
import Mathlib.Tactic

/-!
Exact downstream dyadic translation of the lag paths of the binary
numerator. The path coordinates are l_i = floor(m/2^i) - j_i.
Unlike a one-coordinate tail translation, this pays for the displaced
lag at every subsequent scale. No independence of lag coordinates,
previous-row log-concavity, or numerical certificate is assumed.
-/

open scoped BigOperators

namespace Swarm.BBFM7.DownstreamLagShift

abbrev Path (d m : ℕ) := Fin d → Fin (m + 1)

def Admissible {d m : ℕ} (a u : ℕ) (x : Path d m) : Prop :=
  (∀ i, (x i).val ≤ m / 2 ^ i.val) ∧
  (∀ i j, j.val = i.val + 1 →
    (x i).val ≤ 2 * (x j).val + (m / 2 ^ i.val) % 2) ∧
  (∀ i, i.val = 0 → a ≤ (x i).val ∧ (x i).val ≤ u)

def shift {d m : ℕ} (h : ℕ) (x : Path d m) : Path d m :=
  fun i => ⟨(x i).val - h / 2 ^ i.val,
    lt_of_le_of_lt (Nat.sub_le _ _) (x i).isLt⟩

lemma half_shift (h n : ℕ) :
    h / 2 ^ (n + 1) = (h / 2 ^ n) / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

/-- The actual binary parity slack is at most one, so a lag of size h
forces at least floor(h/2^i) lag at every later level i. -/
theorem forced_lag {d m a u h : ℕ} {x : Path d m}
    (hx : Admissible (a + h) u x) (i : Fin d) :
    h / 2 ^ i.val ≤ (x i).val := by
  have aux : ∀ (n : ℕ) (hn : n < d),
      h / 2 ^ n ≤ (x ⟨n, hn⟩).val := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hh := (hx.2.2 ⟨0, hn⟩ rfl).1
      simpa using (show h ≤ (x ⟨0, hn⟩).val by omega)
    | succ n ih =>
      intro hn
      have hp := ih (by omega)
      have ht := hx.2.1 ⟨n, by omega⟩ ⟨n + 1, hn⟩ rfl
      rw [half_shift]
      omega
  exact aux i.val i.isLt

/-- Subtract the dyadically transported lag at every later level.
All capacity constraints and actual binary carry inequalities survive. -/
theorem shift_admissible {d m a u h : ℕ} {x : Path d m}
    (hx : Admissible (a + h) u x) :
    Admissible a u (shift h x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact le_trans (Nat.sub_le _ _) (hx.1 i)
  · intro i j hij
    have hi := forced_lag hx i
    have hj := forced_lag hx j
    have ht := hx.2.1 i j hij
    have he : h / 2 ^ j.val = (h / 2 ^ i.val) / 2 := by
      rw [hij, half_shift]
    change (x i).val - h / 2 ^ i.val ≤
      2 * ((x j).val - h / 2 ^ j.val) + (m / 2 ^ i.val) % 2
    omega
  · intro i hi
    have hh := hx.2.2 i hi
    change a ≤ (x i).val - h / 2 ^ i.val ∧
      (x i).val - h / 2 ^ i.val ≤ u
    rw [hi, pow_zero, Nat.div_one]
    omega

theorem shift_injective_on {d m a u h : ℕ} {x y : Path d m}
    (hx : Admissible (a + h) u x) (hy : Admissible (a + h) u y)
    (he : shift h x = shift h y) : x = y := by
  funext i
  apply Fin.ext
  have hi := forced_lag hx i
  have hj := forced_lag hy i
  have hh := congrArg (fun z : Path d m => (z i).val) he
  change (x i).val - h / 2 ^ i.val =
    (y i).val - h / 2 ^ i.val at hh
  omega

noncomputable def paths (d m a u : ℕ) : Finset (Path d m) := by
  classical
  exact Finset.univ.filter (Admissible a u)

@[simp] theorem mem_paths {d m a u : ℕ} {x : Path d m} :
    x ∈ paths d m a u ↔ Admissible a u x := by
  classical
  simp [paths]

noncomputable def weight {d m : ℕ} (r : Fin d → ℝ) (x : Path d m) : ℝ :=
  ∏ i, (r i) ^ (x i).val

noncomputable def payment {d : ℕ} (r : Fin d → ℝ) (h : ℕ) : ℝ :=
  ∏ i, (r i) ^ (h / 2 ^ i.val)

theorem weight_shift {d m a u h : ℕ} {x : Path d m}
    (hx : Admissible (a + h) u x) (r : Fin d → ℝ) :
    weight r x = payment r h * weight r (shift h x) := by
  unfold weight payment
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_add]
  congr 1
  change (x i).val = h / 2 ^ i.val + ((x i).val - h / 2 ^ i.val)
  have hi := forced_lag hx i
  omega

/-- Exact conditional suffix tail bound, before normalization.
The cap u allows the positive-core exclusion as well as unrestricted
source paths. The weights may vary by scale, including modulus weights. -/
theorem suffix_tail_payment (d m a u h : ℕ) (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i) :
    (∑ x ∈ paths d m (a + h) u, weight r x) ≤
      payment r h * ∑ x ∈ paths d m a u, weight r x := by
  classical
  have hsub : (paths d m (a + h) u).image (shift h) ⊆ paths d m a u := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact mem_paths.mpr (shift_admissible (mem_paths.mp hx))
  have hinj : ∀ x ∈ paths d m (a + h) u, ∀ y ∈ paths d m (a + h) u,
      shift h x = shift h y → x = y := by
    intro x hx y hy he
    exact shift_injective_on (mem_paths.mp hx) (mem_paths.mp hy) he
  have hnon : 0 ≤ payment r h := by
    unfold payment
    exact Finset.prod_nonneg (fun i _ => pow_nonneg (hr i) _)
  calc
    _ = ∑ x ∈ paths d m (a + h) u, payment r h * weight r (shift h x) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact weight_shift (mem_paths.mp hx) r
    _ = payment r h * ∑ x ∈ paths d m (a + h) u, weight r (shift h x) := by
      rw [Finset.mul_sum]
    _ = payment r h * ∑ y ∈ (paths d m (a + h) u).image (shift h), weight r y := by
      rw [Finset.sum_image hinj]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hnon
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro y _ _
      unfold weight
      exact Finset.prod_nonneg (fun i _ => pow_nonneg (hr i) _)

end Swarm.BBFM7.DownstreamLagShift

#print axioms Swarm.BBFM7.DownstreamLagShift.shift_admissible
#print axioms Swarm.BBFM7.DownstreamLagShift.suffix_tail_payment
