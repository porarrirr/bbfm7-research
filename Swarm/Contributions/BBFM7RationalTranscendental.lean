import Mathlib
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Exact rational witnesses for the transcendental calls in the BBFM7
continuous Fourier certificates. No floating-point value is trusted.
-/
namespace Swarm.BBFM7.RationalTranscendental

open scoped BigOperators
open Finset

/-- Rational closed interval; the witness is valid only if its check passes. -/
structure QInterval where
  lo : ℚ
  hi : ℚ

def Contains (b : QInterval) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)

def encloses (b a : QInterval) : Prop :=
  b.lo ≤ a.lo ∧ a.hi ≤ b.hi

instance (b a : QInterval) : Decidable (encloses b a) :=
  inferInstanceAs (Decidable (b.lo ≤ a.lo ∧ a.hi ≤ b.hi))

theorem contains_of_encloses {b a : QInterval} {x : ℝ}
    (h : encloses b a) (hx : Contains a x) : Contains b x := by
  exact ⟨(show (b.lo : ℝ) ≤ (a.lo : ℝ) by exact_mod_cast h.1).trans hx.1,
    hx.2.trans (show (a.hi : ℝ) ≤ (b.hi : ℝ) by exact_mod_cast h.2)⟩

def expSum (q : ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ range n, q ^ j / (j.factorial : ℚ)

def expErr (q : ℚ) (n : ℕ) : ℚ :=
  |q| ^ n * ((n + 1 : ℕ) : ℚ) / ((n.factorial : ℚ) * n)

/-- The sum/error are rational; scaling avoids cancellation on large arguments. -/
def expSmall (q : ℚ) (n : ℕ) : QInterval :=
  ⟨max 0 (expSum q n - expErr q n), expSum q n + expErr q n⟩

def expScaled (q : ℚ) (n d : ℕ) : QInterval :=
  let b := expSmall (q / d) n
  ⟨b.lo ^ d, b.hi ^ d⟩

def expCheck (q : ℚ) (n d : ℕ) (b : QInterval) : Bool :=
  decide (0 < n ∧ 0 < d ∧ |q / (d : ℚ)| ≤ 1 ∧ encloses b (expScaled q n d))

private theorem expSmall_sound (q : ℚ) (n : ℕ) (hn : 0 < n)
    (hq : |q| ≤ 1) : Contains (expSmall q n) (Real.exp (q : ℝ)) := by
  have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
  have h := Real.exp_bound hq' hn
  have hs : ((expSum q n : ℚ) : ℝ) =
      ∑ j ∈ range n, (q : ℝ) ^ j / (j.factorial : ℝ) := by
    simp [expSum]
  have he : ((expErr q n : ℚ) : ℝ) =
      |(q : ℝ)| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) := by
    unfold expErr
    push_cast <;> ring
  rw [← hs, ← he] at h
  have hh := abs_le.mp h
  unfold Contains expSmall
  push_cast
  constructor
  · exact max_le (Real.exp_nonneg _) (by linarith [hh.1])
  · linarith [hh.2]

theorem expCheck_sound (q : ℚ) (n d : ℕ) (b : QInterval)
    (h : expCheck q n d b = true) : Contains b (Real.exp (q : ℝ)) := by
  have hh : 0 < n ∧ 0 < d ∧ |q / (d : ℚ)| ≤ 1 ∧
      encloses b (expScaled q n d) := of_decide_eq_true h
  obtain ⟨hn, hd, hq, hb⟩ := hh
  apply contains_of_encloses hb
  have hsmall := expSmall_sound (q / (d : ℚ)) n hn hq
  let a := expSmall (q / (d : ℚ)) n
  have ha : Contains a (Real.exp ((q : ℝ) / d)) := by
    simpa [a] using hsmall
  have hnon : 0 ≤ (a.lo : ℝ) := by
    dsimp [a, expSmall]
    exact_mod_cast (le_max_left (0 : ℚ) (expSum (q / d) n - expErr (q / d) n))
  have hx : Real.exp (q : ℝ) = Real.exp ((q : ℝ) / d) ^ d := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
    field_simp
  unfold Contains expScaled
  change (((a.lo ^ d : ℚ) : ℝ) ≤ Real.exp (q : ℝ) ∧
    Real.exp (q : ℝ) ≤ ((a.hi ^ d : ℚ) : ℝ))
  rw [hx]
  push_cast
  exact ⟨pow_le_pow_left₀ hnon ha.1 _, pow_le_pow_left₀ (Real.exp_nonneg _) ha.2 _⟩

/-- Inverse-function certificate: check exp at the proposed log endpoints. -/
def logCheck (q : ℚ) (b : QInterval) (n dl dh : ℕ)
    (el eh : QInterval) : Bool :=
  decide (0 < q ∧ el.hi ≤ q ∧ q ≤ eh.lo) &&
    expCheck b.lo n dl el && expCheck b.hi n dh eh

theorem logCheck_sound (q : ℚ) (b : QInterval) (n dl dh : ℕ)
    (el eh : QInterval) (h : logCheck q b n dl dh el eh = true) :
    Contains b (Real.log (q : ℝ)) := by
  simp only [logCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc : 0 < q ∧ el.hi ≤ q ∧ q ≤ eh.lo := by tauto
  obtain ⟨hq, hlo, hhi⟩ := hc
  have hl : expCheck b.lo n dl el = true := by tauto
  have hr : expCheck b.hi n dh eh = true := by tauto
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hl' := (expCheck_sound b.lo n dl el hl).2.trans
    (show (el.hi : ℝ) ≤ (q : ℝ) by exact_mod_cast hlo)
  have hr' := (show (q : ℝ) ≤ (eh.lo : ℝ) by exact_mod_cast hhi).trans
    (expCheck_sound b.hi n dh eh hr).1
  exact ⟨(Real.le_log_iff_exp_le hq').2 hl', (Real.log_le_iff_le_exp hq').2 hr'⟩

/-- A rational lower/upper sqrt witness is checked by squaring. -/
def sqrtCheck (q : ℚ) (b : QInterval) : Bool :=
  decide (0 ≤ b.lo ∧ b.lo ^ 2 ≤ q ∧ q ≤ b.hi ^ 2 ∧ 0 ≤ b.hi)

theorem sqrtCheck_sound (q : ℚ) (b : QInterval) (h : sqrtCheck q b = true) :
    Contains b (Real.sqrt (q : ℝ)) := by
  have hh : 0 ≤ b.lo ∧ b.lo ^ 2 ≤ q ∧ q ≤ b.hi ^ 2 ∧ 0 ≤ b.hi :=
    of_decide_eq_true h
  have h0 : 0 ≤ (b.lo : ℝ) := by exact_mod_cast hh.1
  have h1 : (b.lo : ℝ) ^ 2 ≤ (q : ℝ) := by exact_mod_cast hh.2.1
  have h2 : (q : ℝ) ≤ (b.hi : ℝ) ^ 2 := by exact_mod_cast hh.2.2.1
  have h3 : 0 ≤ (b.hi : ℝ) := by exact_mod_cast hh.2.2.2
  have hq : 0 ≤ (q : ℝ) := (sq_nonneg _).trans h1
  have hs := Real.sq_sqrt hq
  have hs0 := Real.sqrt_nonneg (q : ℝ)
  exact ⟨(sq_le_sq₀ h0 hs0).mp (h1.trans_eq hs.symm),
    (sq_le_sq₀ hs0 h3).mp (hs.trans_le h2)⟩

/-- Exact real and imaginary coefficients of the complex exponential series. -/
def trigTerm (q : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | j+1 => let p := trigTerm q j
           (-p.2 * q / (j+1 : ℕ), p.1 * q / (j+1 : ℕ))

def trigPartial (q : ℚ) (n : ℕ) : ℚ × ℚ :=
  (∑ j ∈ range n, (trigTerm q j).1, ∑ j ∈ range n, (trigTerm q j).2)

private def liftPair (p : ℚ × ℚ) : ℂ :=
  ⟨(p.1 : ℝ), (p.2 : ℝ)⟩

private theorem term_lift (q : ℚ) (j : ℕ) :
    liftPair (trigTerm q j) = ((q : ℂ) * Complex.I) ^ j / (j.factorial : ℂ) := by
  induction j with
  | zero => apply Complex.ext <;> simp [trigTerm, liftPair]
  | succ j ih =>
    have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hk : ((j : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero j)
    have hstep : liftPair (trigTerm q (j+1)) =
        liftPair (trigTerm q j) * ((q : ℂ) * Complex.I) / ((j : ℂ) + 1) := by
      have hn : ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hn]
      apply Complex.ext <;>
        simp [trigTerm, liftPair, Complex.mul_re, Complex.mul_im] <;>
        push_cast <;> ring
    rw [hstep, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    field_simp
    <;> ring

private theorem partial_lift (q : ℚ) (n : ℕ) :
    liftPair (trigPartial q n) = ∑ j ∈ range n,
      ((q : ℂ) * Complex.I) ^ j / (j.factorial : ℂ) := by
  calc
    _ = ∑ j ∈ range n, liftPair (trigTerm q j) := by
      apply Complex.ext <;> simp [liftPair, trigPartial]
    _ = _ := Finset.sum_congr rfl (fun j _ => term_lift q j)

def trigErr (q : ℚ) (n : ℕ) : ℚ :=
  2 * |q| ^ n / (n.factorial : ℚ)

private theorem trig_small (q : ℚ) (n : ℕ)
    (hq : |q| / (n.succ : ℚ) ≤ 1 / 2) :
    |Real.cos (q : ℝ) - ((trigPartial q n).1 : ℝ)| ≤ (trigErr q n : ℝ) ∧
    |Real.sin (q : ℝ) - ((trigPartial q n).2 : ℝ)| ≤ (trigErr q n : ℝ) := by
  have hn : ‖(q : ℂ) * Complex.I‖ = |(q : ℝ)| := by
    rw [Complex.norm_mul, Complex.norm_ratCast]
    simp
  have hq' : ‖(q : ℂ) * Complex.I‖ / (n.succ : ℝ) ≤ 1 / 2 := by
    rw [hn]
    exact_mod_cast hq
  have h := Complex.exp_bound' (x := (q : ℂ) * Complex.I) (n := n) hq'
  rw [← partial_lift, hn] at h
  have he : (trigErr q n : ℝ) = |(q : ℝ)| ^ n / (n.factorial : ℝ) * 2 := by
    unfold trigErr
    push_cast <;> ring
  rw [← he] at h
  have hr := (Complex.abs_re_le_norm _).trans h
  have hi := (Complex.abs_im_le_norm _).trans h
  constructor
  · simpa [liftPair, Complex.exp_ofReal_mul_I_re] using hr
  · simpa [liftPair, Complex.exp_ofReal_mul_I_im] using hi

def piLo : ℚ := 314159265358979323846 / 100000000000000000000
def piErr : ℚ := 1 / 100000000000000000000

private theorem pi_error : |Real.pi - (piLo : ℝ)| ≤ (piErr : ℝ) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  apply abs_le.mpr
  constructor <;> norm_num [piLo, piErr] at * <;> linarith

/-- A whole interval, not just a sample. The integer k is a range-reduction
witness; its correctness is checked by the reduced rational argument bound. -/
def trigBounds (q rad : ℚ) (k : ℤ) (n : ℕ) : QInterval × QInterval :=
  let r := q - (k : ℚ) * (2 * piLo)
  let p := trigPartial r n
  let e := trigErr r n + rad + |(k : ℚ)| * (2 * piErr)
  (⟨max (-1) (p.1 - e), min 1 (p.1 + e)⟩,
   ⟨max (-1) (p.2 - e), min 1 (p.2 + e)⟩)

def trigCheck (q rad : ℚ) (k : ℤ) (n : ℕ) (c s : QInterval) : Bool :=
  decide (0 ≤ rad ∧ |q - (k : ℚ) * (2 * piLo)| / (n.succ : ℚ) ≤ 1 / 2 ∧
    encloses c (trigBounds q rad k n).1 ∧ encloses s (trigBounds q rad k n).2)

theorem trigCheck_sound (q rad : ℚ) (k : ℤ) (n : ℕ) (c s : QInterval)
    (h : trigCheck q rad k n c s = true) (x : ℝ)
    (hx : |x - (q : ℝ)| ≤ (rad : ℝ)) :
    Contains c (Real.cos x) ∧ Contains s (Real.sin x) := by
  have hh : 0 ≤ rad ∧ |q - (k : ℚ) * (2 * piLo)| / (n.succ : ℚ) ≤ 1 / 2 ∧
      encloses c (trigBounds q rad k n).1 ∧ encloses s (trigBounds q rad k n).2 :=
    of_decide_eq_true h
  let r : ℚ := q - (k : ℚ) * (2 * piLo)
  let y : ℝ := x - (k : ℝ) * (2 * Real.pi)
  have hr : |y - (r : ℝ)| ≤ (rad : ℝ) + |(k : ℝ)| * (2 * (piErr : ℝ)) := by
    have he : y - (r : ℝ) = (x - (q : ℝ)) - (k : ℝ) * (2 * (Real.pi - (piLo : ℝ))) := by
      dsimp [y, r]
      push_cast
      ring
    rw [he]
    calc
      |x - (q : ℝ) - (k : ℝ) * (2 * (Real.pi - (piLo : ℝ)))| ≤
          |x - (q : ℝ)| + |(k : ℝ) * (2 * (Real.pi - (piLo : ℝ)))| := by
          simpa using abs_sub_le (x - (q : ℝ)) 0 ((k : ℝ) * (2 * (Real.pi - (piLo : ℝ))))
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact add_le_add hx (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left pi_error (by norm_num)) (abs_nonneg _))
  have hc : Real.cos y = Real.cos x := Real.cos_sub_int_mul_two_pi x k
  have hs : Real.sin y = Real.sin x := Real.sin_sub_int_mul_two_pi x k
  have hsm := trig_small r n hh.2.1
  have hcr := (Real.abs_cos_sub_cos_le y (r : ℝ)).trans hr
  have hsr := (Real.abs_sin_sub_sin_le y (r : ℝ)).trans hr
  rw [hc] at hcr
  rw [hs] at hsr
  have hcb : |Real.cos x - ((trigPartial r n).1 : ℝ)| ≤
      (trigErr r n : ℝ) + (rad : ℝ) + |(k : ℝ)| * (2 * (piErr : ℝ)) := by
    calc
      _ ≤ |Real.cos x - Real.cos (r : ℝ)| +
          |Real.cos (r : ℝ) - ((trigPartial r n).1 : ℝ)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith [hcr, hsm.1]
  have hsb : |Real.sin x - ((trigPartial r n).2 : ℝ)| ≤
      (trigErr r n : ℝ) + (rad : ℝ) + |(k : ℝ)| * (2 * (piErr : ℝ)) := by
    calc
      _ ≤ |Real.sin x - Real.sin (r : ℝ)| +
          |Real.sin (r : ℝ) - ((trigPartial r n).2 : ℝ)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith [hsr, hsm.2]
  constructor
  · apply contains_of_encloses hh.2.2.1
    have hcb' := abs_le.mp hcb
    unfold Contains trigBounds
    change ((max (-1) ((trigPartial r n).1 -
      (trigErr r n + rad + |(k : ℚ)| * (2 * piErr))) : ℚ) : ℝ) ≤ Real.cos x ∧
      Real.cos x ≤ ((min 1 ((trigPartial r n).1 +
      (trigErr r n + rad + |(k : ℚ)| * (2 * piErr))) : ℚ) : ℝ)
    push_cast
    exact ⟨max_le (Real.neg_one_le_cos _) (by linarith [hcb'.1]),
      le_min (Real.cos_le_one _) (by linarith [hcb'.2])⟩
  · apply contains_of_encloses hh.2.2.2
    have hsb' := abs_le.mp hsb
    unfold Contains trigBounds
    change ((max (-1) ((trigPartial r n).2 -
      (trigErr r n + rad + |(k : ℚ)| * (2 * piErr))) : ℚ) : ℝ) ≤ Real.sin x ∧
      Real.sin x ≤ ((min 1 ((trigPartial r n).2 +
      (trigErr r n + rad + |(k : ℚ)| * (2 * piErr))) : ℚ) : ℝ)
    push_cast
    exact ⟨max_le (Real.neg_one_le_sin _) (by linarith [hsb'.1]),
      le_min (Real.sin_le_one _) (by linarith [hsb'.2])⟩

/-- Check arctan using signs of sin(a)-q*cos(a), on the principal branch.
All four endpoint interval witnesses come from the rational trig checker. -/
def atanCheck (q : ℚ) (b : QInterval) (n : ℕ)
    (cl sl ch sh : QInterval) : Bool :=
  decide (-(piLo / 2) ≤ b.lo ∧ b.hi ≤ piLo / 2 ∧ b.lo ≤ b.hi ∧
    sl.hi ≤ min (q * cl.lo) (q * cl.hi) ∧
    max (q * ch.lo) (q * ch.hi) ≤ sh.lo) &&
    trigCheck b.lo 0 0 n cl sl && trigCheck b.hi 0 0 n ch sh

private theorem mul_interval (q : ℝ) {a x b : ℝ} (h : a ≤ x ∧ x ≤ b) :
    min (q * a) (q * b) ≤ q * x ∧ q * x ≤ max (q * a) (q * b) := by
  by_cases hq : 0 ≤ q
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h.1 hq),
      (mul_le_mul_of_nonneg_left h.2 hq).trans (le_max_right _ _)⟩
  · have hq' : q ≤ 0 := le_of_lt (lt_of_not_ge hq)
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h.2 hq'),
      (mul_le_mul_of_nonpos_left h.1 hq').trans (le_max_left _ _)⟩

theorem atanCheck_sound (q : ℚ) (b : QInterval) (n : ℕ)
    (cl sl ch sh : QInterval)
    (h : atanCheck q b n cl sl ch sh = true) :
    Contains b (Real.arctan (q : ℝ)) := by
  simp only [atanCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc : -(piLo / 2) ≤ b.lo ∧ b.hi ≤ piLo / 2 ∧ b.lo ≤ b.hi ∧
      sl.hi ≤ min (q * cl.lo) (q * cl.hi) ∧
      max (q * ch.lo) (q * ch.hi) ≤ sh.lo := by tauto
  obtain ⟨h0, h1, h2, h3, h4⟩ := hc
  have hl : trigCheck b.lo 0 0 n cl sl = true := by tauto
  have hh : trigCheck b.hi 0 0 n ch sh = true := by tauto
  have hp : (piLo : ℝ) < Real.pi := by
    simpa [piLo] using Real.pi_gt_d20
  have h0' : -(piLo : ℝ) / 2 ≤ (b.lo : ℝ) := by exact_mod_cast h0
  have h1' : (b.hi : ℝ) ≤ (piLo : ℝ) / 2 := by exact_mod_cast h1
  have h2' : (b.lo : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast h2
  have hlo : (b.lo : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have hhi : (b.hi : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have hb := trigCheck_sound b.lo 0 0 n cl sl hl (b.lo : ℝ) (by simp)
  have ht := trigCheck_sound b.hi 0 0 n ch sh hh (b.hi : ℝ) (by simp)
  have h3' : (sl.hi : ℝ) ≤ min ((q : ℝ) * (cl.lo : ℝ)) ((q : ℝ) * (cl.hi : ℝ)) := by
    exact_mod_cast h3
  have h4' : max ((q : ℝ) * (ch.lo : ℝ)) ((q : ℝ) * (ch.hi : ℝ)) ≤ (sh.lo : ℝ) := by
    exact_mod_cast h4
  have hc0 := Real.cos_pos_of_mem_Ioo hlo
  have hc1 := Real.cos_pos_of_mem_Ioo hhi
  have hlq : Real.sin (b.lo : ℝ) ≤ (q : ℝ) * Real.cos (b.lo : ℝ) :=
    hb.2.2.trans (h3'.trans (mul_interval (q : ℝ) hb.1).1)
  have hhq : (q : ℝ) * Real.cos (b.hi : ℝ) ≤ Real.sin (b.hi : ℝ) :=
    (mul_interval (q : ℝ) ht.1).2.trans (h4'.trans ht.2.1)
  have htl : Real.tan (b.lo : ℝ) ≤ (q : ℝ) := by
    rw [Real.tan_eq_sin_div_cos]
    exact (div_le_iff₀ hc0).2 hlq
  have hth : (q : ℝ) ≤ Real.tan (b.hi : ℝ) := by
    rw [Real.tan_eq_sin_div_cos]
    exact (le_div_iff₀ hc1).2 hhq
  exact ⟨by simpa [Real.arctan_tan hlo.1 hlo.2] using Real.arctan_mono htl,
    by simpa [Real.arctan_tan hhi.1 hhi.2] using Real.arctan_mono hth⟩

/-- Lift checked endpoint evaluations to every real input in the interval. -/
theorem interval_monotone {f : ℝ → ℝ} (hf : Monotone f)
    (a b l u : ℚ) (x : ℝ) (hx : (a : ℝ) ≤ x ∧ x ≤ (b : ℝ))
    (hl : (l : ℝ) ≤ f (a : ℝ)) (hu : f (b : ℝ) ≤ (u : ℝ)) :
    Contains ⟨l,u⟩ (f x) :=
  ⟨hl.trans (hf hx.1), (hf hx.2).trans hu⟩

theorem expInterval_sound (a b : ℚ) (n da db : ℕ) (ea eb : QInterval)
    (ha : expCheck a n da ea = true) (hb : expCheck b n db eb = true)
    (x : ℝ) (hx : (a : ℝ) ≤ x ∧ x ≤ (b : ℝ)) :
    Contains ⟨ea.lo,eb.hi⟩ (Real.exp x) :=
  interval_monotone Real.exp_monotone a b ea.lo eb.hi x hx
    (expCheck_sound a n da ea ha).1 (expCheck_sound b n db eb hb).2

theorem sqrtInterval_sound (a b : ℚ) (ea eb : QInterval)
    (ha : sqrtCheck a ea = true) (hb : sqrtCheck b eb = true)
    (x : ℝ) (hx : (a : ℝ) ≤ x ∧ x ≤ (b : ℝ)) :
    Contains ⟨ea.lo,eb.hi⟩ (Real.sqrt x) :=
  interval_monotone Real.sqrt_monotone a b ea.lo eb.hi x hx
    (sqrtCheck_sound a ea ha).1 (sqrtCheck_sound b eb hb).2

theorem logInterval_sound (a b : ℚ) (ea eb : QInterval) (n da db dc dd : ℕ)
    (ela eha elb ehb : QInterval)
    (ha : logCheck a ea n da db ela eha = true)
    (hb : logCheck b eb n dc dd elb ehb = true)
    (x : ℝ) (hx : (a : ℝ) ≤ x ∧ x ≤ (b : ℝ)) (hapos : 0 < a) :
    Contains ⟨ea.lo,eb.hi⟩ (Real.log x) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast hapos
  exact ⟨(logCheck_sound a ea n da db ela eha ha).1.trans (Real.log_le_log ha' hx.1),
    (Real.log_le_log (ha'.trans_le hx.1) hx.2).trans
      (logCheck_sound b eb n dc dd elb ehb hb).2⟩

/-- log1p needs no separately trusted function evaluation. -/
theorem logOneAddInterval_sound (a b : ℚ) (ea eb : QInterval) (n da db dc dd : ℕ)
    (ela eha elb ehb : QInterval)
    (ha : logCheck (1+a) ea n da db ela eha = true)
    (hb : logCheck (1+b) eb n dc dd elb ehb = true)
    (x : ℝ) (hx : (a : ℝ) ≤ x ∧ x ≤ (b : ℝ)) (hapos : 0 < 1+a) :
    Contains ⟨ea.lo,eb.hi⟩ (Real.log (1+x)) := by
  apply logInterval_sound (1+a) (1+b) ea eb n da db dc dd ela eha elb ehb ha hb (1+x) _ hapos
  push_cast
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem atanInterval_sound (a b : ℚ) (ea eb : QInterval) (n : ℕ)
    (cla sla cha sha clb slb chb shb : QInterval)
    (ha : atanCheck a ea n cla sla cha sha = true)
    (hb : atanCheck b eb n clb slb chb shb = true)
    (x : ℝ) (hx : (a : ℝ) ≤ x ∧ x ≤ (b : ℝ)) :
    Contains ⟨ea.lo,eb.hi⟩ (Real.arctan x) :=
  interval_monotone Real.arctan_mono a b ea.lo eb.hi x hx
    (atanCheck_sound a ea n cla sla cha sha ha).1
    (atanCheck_sound b eb n clb slb chb shb hb).2

end Swarm.BBFM7.RationalTranscendental
