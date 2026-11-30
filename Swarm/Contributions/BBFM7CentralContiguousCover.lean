import BBFM.Binary.Results
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Exact central certificate coverage from the literal dyadic fine mean.
The secant estimate uses no derivative, logarithm, or mesh interpolation.
This formalizes the overlap arithmetic of #162 section 7, not the
certificate replay or the final source curvature theorem. -/

open scoped BigOperators

namespace Swarm.BBFM7.CentralContiguousCover

noncomputable def prob (x : ℝ) : ℝ := x / (1 + x)

noncomputable def gap (x y : ℝ) : ℝ := x / y - 1

lemma gap_nonneg {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    0 ≤ gap x y := by
  unfold gap
  apply sub_nonneg.mpr
  exact (le_div_iff₀ hy).2 (by simpa using hxy)

lemma prob_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    prob x - prob y = (x - y) / ((1 + x) * (1 + y)) := by
  unfold prob
  have ha : 1 + x ≠ 0 := by positivity
  have hb : 1 + y ≠ 0 := by positivity
  field_simp [ha, hb] <;> ring

lemma prob_mono {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    prob y ≤ prob x := by
  apply sub_nonneg.mp
  rw [prob_sub (hy.le.trans hxy) hy.le]
  exact div_nonneg (sub_nonneg.mpr hxy) (by positivity)

lemma prob_gap {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    prob x - prob y ≤ gap x y / 4 := by
  have hx : 0 ≤ x := hy.le.trans hxy
  have hd : 4 * y ≤ (1 + x) * (1 + y) := by
    nlinarith only [sq_nonneg (y - 1),
      mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1 + y by positivity)]
  calc
    _ = (x - y) / ((1 + x) * (1 + y)) := prob_sub hx hy.le
    _ ≤ (x - y) / (4 * y) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) (by positivity) hd
    _ = _ := by
      unfold gap
      field_simp [ne_of_gt hy] <;> ring

lemma gap_square (x y : ℝ) : 2 * gap x y ≤ gap (x^2) (y^2) := by
  simp only [gap, ← div_pow]
  nlinarith only [sq_nonneg (x / y - 1)]

/-- The actual truncated all-zero-lag mean, in units of the original row. -/
noncomputable def fineMean (m : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | s+1, z => fineMean m s z +
      2 * ((m / (2:ℕ)^s : ℕ) : ℝ) * (((2:ℕ)^s : ℕ) : ℝ) *
        prob (z ^ ((2:ℕ)^s))

theorem fineMean_eq_sum (m s : ℕ) (z : ℝ) :
    fineMean m s z =
      ∑ i ∈ Finset.range s,
        2 * ((m / (2:ℕ)^i : ℕ) : ℝ) * (((2:ℕ)^i : ℕ) : ℝ) *
          prob (z ^ ((2:ℕ)^i)) := by
  induction s with
  | zero => simp [fineMean]
  | succ s ih => simp [fineMean, Finset.sum_range_succ, ih]

lemma fineMean_succ (m s : ℕ) (z : ℝ) :
    fineMean m (s+1) z = fineMean m s z +
      2 * ((m / (2:ℕ)^s : ℕ) : ℝ) * (((2:ℕ)^s : ℕ) : ℝ) *
        prob (z ^ ((2:ℕ)^s)) := rfl

theorem fineMean_mono (m s : ℕ) {z z' : ℝ}
    (hz' : 0 < z') (hz : z' ≤ z) :
    fineMean m s z' ≤ fineMean m s z := by
  rw [fineMean_eq_sum, fineMean_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact prob_mono (pow_pos hz' _)
    (pow_le_pow_left₀ hz'.le hz _)

/-- A stronger secant estimate than the (M+1)/2 bound in #162:
the multiplier in original-row units is exactly m/2.
The new scale costs at most m/2 times the preceding relative gap;
squaring the tilt ratio at least doubles that gap. -/
theorem fineMean_gap (m s : ℕ) {z z' : ℝ}
    (hz' : 0 < z') (hz : z' ≤ z) :
    fineMean m s z - fineMean m s z' ≤
      (m : ℝ) / 2 * gap (z ^ ((2:ℕ)^s)) (z' ^ ((2:ℕ)^s)) := by
  induction s with
  | zero =>
      simp only [fineMean, sub_self, pow_zero, pow_one]
      exact mul_nonneg (by positivity) (gap_nonneg hz' hz)
  | succ s ih =>
      let a := z ^ ((2:ℕ)^s)
      let b := z' ^ ((2:ℕ)^s)
      let C : ℝ :=
        2 * ((m / (2:ℕ)^s : ℕ) : ℝ) * (((2:ℕ)^s : ℕ) : ℝ)
      have hb : 0 < b := by dsimp [b]; positivity
      have hab : b ≤ a := by
        dsimp [a, b]
        exact pow_le_pow_left₀ hz'.le hz _
      have hg := gap_nonneg hb hab
      have hweight :
          ((m / (2:ℕ)^s : ℕ) : ℝ) * (((2:ℕ)^s : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self m ((2:ℕ)^s)
      have hC : C ≤ 2 * (m : ℝ) := by
        dsimp [C]
        linarith only [hweight]
      have hterm : C * (prob a - prob b) ≤ (m : ℝ) / 2 * gap a b := by
        calc
          _ ≤ C * (gap a b / 4) :=
            mul_le_mul_of_nonneg_left (prob_gap hb hab) (by dsimp [C]; positivity)
          _ ≤ (2 * (m : ℝ)) * (gap a b / 4) :=
            mul_le_mul_of_nonneg_right hC (by positivity)
          _ = _ := by ring
      have hscale := mul_le_mul_of_nonneg_left (gap_square a b)
        (show 0 ≤ (m : ℝ) / 2 by positivity)
      have hp (v : ℝ) : v ^ ((2:ℕ)^(s+1)) = (v ^ ((2:ℕ)^s))^2 := by
        rw [show (2:ℕ)^(s+1) = (2:ℕ)^s * 2 from pow_succ _ _, pow_mul]
      rw [fineMean_succ, fineMean_succ, hp z, hp z']
      change fineMean m s z + C * prob a - (fineMean m s z' + C * prob b) ≤
        (m : ℝ) / 2 * gap (a^2) (b^2)
      change fineMean m s z - fineMean m s z' ≤ (m : ℝ) / 2 * gap a b at ih
      calc
        _ = (fineMean m s z - fineMean m s z') + C * (prob a - prob b) := by ring
        _ ≤ (m : ℝ) / 2 * gap a b + (m : ℝ) / 2 * gap a b := add_le_add ih hterm
        _ = (m : ℝ) / 2 * (2 * gap a b) := by ring
        _ ≤ _ := hscale

/-- The actual fine/coarse split at an arbitrary cut, with no approximation. -/
theorem fineMean_split (m s t : ℕ) (z : ℝ) :
    fineMean m (s+t) z =
      fineMean m s z + (((2:ℕ)^s : ℕ) : ℝ) *
        fineMean (m / (2:ℕ)^s) t (z ^ ((2:ℕ)^s)) := by
  induction t with
  | zero => simp [fineMean]
  | succ t ih =>
      rw [Nat.add_succ, fineMean_succ, fineMean_succ, ih]
      simp only [pow_add, ← Nat.div_div_eq_div_mul, Nat.cast_mul, pow_mul]
      ring

lemma row_lt_next_coarse (m s : ℕ) :
    m ≤ (m / (2:ℕ)^s + 1) * (2:ℕ)^s := by
  have hw : 0 < (2:ℕ)^s := by positivity
  have hd : m / (2:ℕ)^s * (2:ℕ)^s + m % (2:ℕ)^s = m := by
    simpa [Nat.mul_comm] using Nat.div_add_mod m ((2:ℕ)^s)
  have hr := Nat.mod_lt m hw
  rw [Nat.add_mul, one_mul]
  omega

/-- Precisely the certificate's adjacent interval overlap condition, in
original coefficient coordinates. z and z' may be irrational W-th roots.
The only check on the tilts is a rational relative gap at coarse scale. -/
theorem interval_overlap (m s : ℕ) {z z' : ℝ} (hz' : 0 < z') (hz : z' ≤ z)
    (c c' h h' : ℝ)
    (hcheck : |c-c'| + (((m / (2:ℕ)^s : ℕ) : ℝ) + 1) / 2 *
        gap (z ^ ((2:ℕ)^s)) (z' ^ ((2:ℕ)^s)) ≤ h+h') :
    |(fineMean m s z + (((2:ℕ)^s : ℕ) : ℝ) * c) -
      (fineMean m s z' + (((2:ℕ)^s : ℕ) : ℝ) * c')| ≤
      (((2:ℕ)^s : ℕ) : ℝ) * h + (((2:ℕ)^s : ℕ) : ℝ) * h' := by
  let W : ℝ := (((2:ℕ)^s : ℕ) : ℝ)
  let M : ℝ := ((m / (2:ℕ)^s : ℕ) : ℝ)
  let g := gap (z ^ ((2:ℕ)^s)) (z' ^ ((2:ℕ)^s))
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hg : 0 ≤ g := by
    dsimp [g]
    exact gap_nonneg (pow_pos hz' _) (pow_le_pow_left₀ hz'.le hz _)
  have hm : (m : ℝ) ≤ (M+1)*W := by
    dsimp [M, W]
    exact_mod_cast row_lt_next_coarse m s
  have hgap : fineMean m s z - fineMean m s z' ≤ W*((M+1)/2*g) := by
    calc
      _ ≤ (m : ℝ)/2*g := fineMean_gap m s hz' hz
      _ ≤ ((M+1)*W)/2*g :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm (by norm_num)) hg
      _ = _ := by ring
  have hd := sub_nonneg.mpr (fineMean_mono m s hz' hz)
  have hc : |c-c'| + (M+1)/2*g ≤ h+h' := hcheck
  change |(fineMean m s z + W*c) - (fineMean m s z' + W*c')| ≤ W*h+W*h'
  calc
    _ = |(fineMean m s z - fineMean m s z') + W*(c-c')| := by congr 1 <;> ring
    _ ≤ |fineMean m s z - fineMean m s z'| + |W*(c-c')| := abs_add_le _ _
    _ = (fineMean m s z - fineMean m s z') + W*|c-c'| := by
      rw [abs_of_nonneg hd, abs_mul, abs_of_nonneg hW]
    _ ≤ W*((M+1)/2*g) + W*|c-c'| := add_le_add_right hgap _
    _ = W*(|c-c'| + (M+1)/2*g) := by ring
    _ ≤ W*(h+h') := mul_le_mul_of_nonneg_left hc hW
    _ = _ := by ring

/-- A finite ordered chain of accepted intervals covers all real indices
between the final left endpoint and first right endpoint. No monotonicity
of centers, interval endpoints or the certificate selection is needed. -/
theorem chain_covers (L U : ℕ → ℝ) (P : ℝ → Prop) (n : ℕ) :
    (∀ i ≤ n, ∀ x, L i ≤ x → x ≤ U i → P x) →
    (∀ i < n, L i ≤ U (i+1)) →
    ∀ x, L n ≤ x → x ≤ U 0 → P x := by
  induction n with
  | zero =>
      intro hlocal _ x hl hu
      exact hlocal 0 (by omega) x hl hu
  | succ n ih =>
      intro hlocal hover x hl hu
      by_cases h : L n ≤ x
      · exact ih (fun i hi => hlocal i (by omega))
          (fun i hi => hover i (by omega)) x h hu
      · exact hlocal (n+1) (by omega) x hl
          ((le_of_lt (lt_of_not_ge h)).trans (hover n (by omega)))

lemma exp_pow_nat (x : ℝ) (n : ℕ) :
    (Real.exp x)^n = Real.exp ((n : ℝ)*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, Real.exp_add]

/-- An exact rational alternative to the truncated logarithm-series test.
For y=n/q and M natural, its hypothesis is a single integer cross-product:
n * M^32 ≤ q * (M-4)^32. -/
theorem final_tilt_of_power (M : ℕ) (hM : 256 ≤ M) (y : ℝ)
    (hy : y ≤ (1 - 4/(M:ℝ))^32) :
    y ≤ Real.exp (-(128:ℝ)/(M:ℝ)) := by
  have hm : (256:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
  have hmpos : 0 < (M:ℝ) := by linarith
  have hb : 0 ≤ 1 - 4/(M:ℝ) := by
    have h : 4/(M:ℝ) ≤ 1 := (div_le_iff₀ hmpos).2 (by linarith)
    linarith
  have hexp : 1 - 4/(M:ℝ) ≤ Real.exp (-(4:ℝ)/(M:ℝ)) := by
    linarith only [Real.add_one_le_exp (-(4:ℝ)/(M:ℝ))]
  calc
    _ ≤ (1 - 4/(M:ℝ))^32 := hy
    _ ≤ (Real.exp (-(4:ℝ)/(M:ℝ)))^32 := pow_le_pow_left₀ hb hexp _
    _ = _ := by rw [exp_pow_nat]; congr 1 <;> norm_num <;> ring

end Swarm.BBFM7.CentralContiguousCover

#print axioms Swarm.BBFM7.CentralContiguousCover.fineMean_gap
#print axioms Swarm.BBFM7.CentralContiguousCover.fineMean_split
#print axioms Swarm.BBFM7.CentralContiguousCover.interval_overlap
#print axioms Swarm.BBFM7.CentralContiguousCover.chain_covers
#print axioms Swarm.BBFM7.CentralContiguousCover.final_tilt_of_power
