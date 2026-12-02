import Swarm.Contributions.BBFM7PairedMoments
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Finset

namespace Swarm.BBFM7.BinomialMoments

/-- A uniform relative bound on earlier moments in the lower index range. -/
theorem moment_drop_bound (m r d : ℕ) (K : ℚ) (hm : 0 < m)
    (hr : 2*r ≤ m) (hd : d ≤ r) (hK : (r : ℚ)+1 ≤ K)
    (w : ℕ → ℚ) (hw : Monotone w) (hw0 : 0 ≤ w 0) :
    binomialMoment m (r-d) w ≤ (2*K/(m : ℚ))^d * binomialMoment m r w := by
  have hK0 : 0 ≤ K := by linarith [show 0 ≤ (r : ℚ) by positivity]
  have hR : 0 ≤ 2*K/(m : ℚ) := by positivity
  have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
  have hwn (j : ℕ) : 0 ≤ w j := hw0.trans (hw (Nat.zero_le j))
  have hstep (a : ℕ) (ha : a < r) :
      binomialMoment m a w ≤ (2*K/(m : ℚ))*binomialMoment m (a+1) w := by
    have hn := binomialMoment_ratio_step m a w (by omega) hw hw0
    have hM : (m : ℚ) ≤ 2*((m : ℚ)-a) := by
      have h := show 2*a ≤ m by omega
      have hh : 2*(a : ℚ) ≤ m := by exact_mod_cast h
      linarith
    have hA : (a : ℚ)+2 ≤ K := by
      have hh : (a : ℚ)+1 ≤ r := by exact_mod_cast (show a+1 ≤ r by omega)
      linarith
    have h1 := mul_le_mul_of_nonneg_right hM (binomialMoment_nonneg m a w hwn)
    have h2 := mul_le_mul_of_nonneg_right hA (binomialMoment_nonneg m (a+1) w hwn)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hmQ).2
    nlinarith only [hn, h1, h2]
  induction d with
  | zero => simp
  | succ d ih =>
    have hidx : r-(d+1)+1=r-d := by omega
    calc
      _ ≤ (2*K/(m : ℚ))*binomialMoment m (r-d) w := by
        simpa only [hidx] using hstep (r-(d+1)) (by omega)
      _ ≤ (2*K/(m : ℚ))*((2*K/(m : ℚ))^d*binomialMoment m r w) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) hR
      _ = _ := by rw [pow_succ]; ring

lemma geometric_sum_mul (x : ℚ) (n : ℕ) :
    (1-x)*(∑ i ∈ range n, x^i) = 1-x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

lemma geometric_sum_bound (x : ℚ) (n : ℕ) (hx : 0 ≤ x) :
    (1-x)*(∑ i ∈ range n, x^i) ≤ 1 := by
  rw [geometric_sum_mul]
  exact sub_le_self _ (pow_nonneg hx _)

lemma paired_scale_identity (r d : ℕ) (hd : 2*d ≤ r) (K R B : ℚ) :
    (2 : ℚ)^(r-2*d)*(K^d*(R^d*B)) =
      ((2 : ℚ)^r*B)*(K*R/4)^d := by
  have hp : (2 : ℚ)^(r-2*d)*(4 : ℚ)^d = (2 : ℚ)^r := by
    calc
      _ = (2 : ℚ)^(r-2*d)*(2 : ℚ)^(2*d) := by rw [pow_mul]; norm_num
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hd]
  rw [div_pow, mul_pow, ← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero _ (by norm_num : (4 : ℚ) ≠ 0))).2
  calc
    _ = ((2 : ℚ)^(r-2*d)*(4 : ℚ)^d)*(B*K^d*R^d) := by ring
    _ = _ := by rw [hp]; ring

/-- A geometric-series bound on the excess from picking both members of a pair. -/
theorem leadingMoment_upper (m r : ℕ) (K : ℚ) (hm : 0 < m)
    (hr : 2*r ≤ m) (hK : (r : ℚ)+1 ≤ K)
    (hx : K*(2*K/(m : ℚ))/4 ≤ 1)
    (w : ℕ → ℚ) (hw : Monotone w) (hw0 : 0 ≤ w 0) :
    (1-K*(2*K/(m : ℚ))/4)*leadingMoment m r w ≤ scaledMoment m r w := by
  let R : ℚ := 2*K/(m : ℚ)
  let x : ℚ := K*R/4
  have hK0 : 0 ≤ K := by linarith [show 0 ≤ (r : ℚ) by positivity]
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := hx
  have hwn (j : ℕ) : 0 ≤ w j := hw0.trans (hw (Nat.zero_le j))
  have hs0 := scaledMoment_nonneg m r w hwn
  have hsum : leadingMoment m r w ≤
      scaledMoment m r w * (∑ d ∈ range (r+1), x^d) := by
    rw [leadingMoment_expand, mul_sum]
    apply sum_le_sum
    intro d hd
    have hdr : d ≤ r := by have := mem_range.mp hd; omega
    by_cases hrd : 2*d ≤ r
    · have hcast : ((r-d : ℕ) : ℚ) ≤ K := by
        have hh : ((r-d : ℕ) : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.sub_le r d
        linarith
      have hchoose : ((r-d).choose d : ℚ) ≤ K^d := by
        calc
          _ ≤ ((r-d : ℕ) : ℚ)^d := by exact_mod_cast Nat.choose_le_pow (r-d) d
          _ ≤ _ := by gcongr <;> positivity
      have hb := moment_drop_bound m r d K hm hr hdr hK w hw hw0
      have hprod := mul_le_mul hchoose hb
        (binomialMoment_nonneg m (r-d) w hwn) (show 0 ≤ K^d by positivity)
      calc
        _ = (2 : ℚ)^(r-2*d)*(((r-d).choose d : ℚ)*binomialMoment m (r-d) w) := by ring
        _ ≤ (2 : ℚ)^(r-2*d)*(K^d*(R^d*binomialMoment m r w)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = _ := paired_scale_identity r d hrd K R (binomialMoment m r w)
    · rw [Nat.choose_eq_zero_of_lt (by omega : r-d < d), Nat.cast_zero, zero_mul, zero_mul]
      exact mul_nonneg hs0 (pow_nonneg hx0 _)
  have hsum' := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hx1)
  have hgeom := geometric_sum_bound x (r+1) hx0
  have hh := mul_le_mul_of_nonneg_left hgeom hs0
  change (1-x)*leadingMoment m r w ≤ scaledMoment m r w
  nlinarith only [hsum', hh]

end Swarm.BBFM7.BinomialMoments

#print axioms Swarm.BBFM7.BinomialMoments.leadingMoment_upper
