import BBFM.Binary.Results
import Mathlib.Tactic

/-!
Exact central-certificate interval transport for PR #162, section 7.
The fine reference mean is the literal dyadic sum, not the actual
path-average mean. Power factorization proves its drift without calculus
or floating-point bounds. No monotonicity of the selected interval centers
is needed. The certificate list and the curvature on each interval are
separate obligations.
-/

open scoped BigOperators

namespace Swarm.BBFM7.CentralIntervalChain

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

noncomputable def probability (a : ℝ) : ℝ := a / (1+a)

lemma probability_sub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    probability b - probability a = (b-a)/((1+a)*(1+b)) := by
  unfold probability
  have hb : 0 ≤ b := ha.trans hab
  have h1 : 1+a ≠ 0 := by positivity
  have h2 : 1+b ≠ 0 := by positivity
  field_simp [h1, h2] <;> ring

lemma probability_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    probability a ≤ probability b := by
  apply sub_nonneg.mp
  rw [probability_sub a b ha hab]
  exact div_nonneg (sub_nonneg.mpr hab)
    (mul_nonneg (by linarith) (by linarith))

/-- Algebraic replacement for integrating the power derivative. -/
lemma power_gap (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (n : ℝ)*a^n*(b-a) ≤ a*(b^n-a^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : a^n ≤ b^n := pow_le_pow_left₀ ha hab n
    have hd := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hab)
    calc
      _ = a*((n : ℝ)*a^n*(b-a)) + a*(a^n*(b-a)) := by
        simp only [Nat.cast_succ, pow_succ]
        ring
      _ ≤ a*(a*(b^n-a^n)) + a*(b^n*(b-a)) :=
        add_le_add (mul_le_mul_of_nonneg_left ih ha)
          (mul_le_mul_of_nonneg_left hd ha)
      _ = a*(b^(n+1)-a^(n+1)) := by
        simp only [pow_succ]
        ring

/-- Secant bound for the Bernoulli success probability when a coarse
tilt is the L-th power of a fine tilt. Holds on the whole positive line. -/
theorem probability_power_gap {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {L : ℕ} (hL : 0 < L) :
    probability b - probability a ≤ (b^L-a^L)/(4*(L : ℝ)*a^L) := by
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have hden : 4*a ≤ (1+a)*(1+b) := by
    calc
      _ ≤ (1+a)^2 := by nlinarith [sq_nonneg (a-1)]
      _ ≤ _ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [probability_sub a b ha.le hab]
  calc
    _ ≤ (b-a)/(4*a) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity) hden
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      calc
        _ = 4*((L : ℝ)*a^L*(b-a)) := by ring
        _ ≤ 4*(a*(b^L-a^L)) :=
          mul_le_mul_of_nonneg_left (power_gap a b ha.le hab L) (by norm_num)
        _ = _ := by ring

noncomputable def fineTerm (m i : ℕ) (z : ℝ) : ℝ :=
  2*((m / 2^i : ℕ) : ℝ)*((2^i : ℕ) : ℝ)*
    probability (z^(2^i : ℕ))

noncomputable def fineMean (m s : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range s, fineTerm m i z

lemma fineMean_succ (m s : ℕ) (z : ℝ) :
    fineMean m (s+1) z = fineMean m s z + fineTerm m s z := by
  simp [fineMean, Finset.sum_range_succ]

theorem fineMean_mono (m s : ℕ) {z z' : ℝ} (hz : 0 ≤ z) (hzz : z ≤ z') :
    fineMean m s z ≤ fineMean m s z' := by
  unfold fineMean
  apply Finset.sum_le_sum
  intro i _
  unfold fineTerm
  exact mul_le_mul_of_nonneg_left
    (probability_mono (pow_nonneg hz _) (pow_le_pow_left₀ hz hzz _))
    (by positivity)

lemma dyadic_sum (s : ℕ) :
    (∑ i ∈ Finset.range s, (2 : ℝ)^i)+1 = (2 : ℝ)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

lemma row_lt (m W : ℕ) (hW : 0 < W) :
    m < (m/W+1)*W := by
  have heq : (m/W)*W+m%W = m := by
    simpa [Nat.mul_comm] using Nat.div_add_mod m W
  calc
    m = (m/W)*W+m%W := heq.symm
    _ < (m/W+1)*W := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left (Nat.mod_lt m hW) _

/-- The literal fine-mean bound underlying every rational adjacency check
in the central certificate. W=2^s and m<(M+1)W, with no restriction on
the number of scales or the original row. -/
theorem fine_mean_drift_ordered (m s W M : ℕ) (hW : W = 2^s)
    (hm : m < (M+1)*W) {z z' : ℝ} (hz : 0 < z) (hzz : z ≤ z') :
    fineMean m s z' - fineMean m s z ≤
      ((M : ℝ)+1)*(W : ℝ)/2*((z'^W-z^W)/z^W) := by
  let D : ℝ := (z'^W-z^W)/z^W
  have hD : 0 ≤ D := by
    dsimp [D]
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hz.le hzz W)) (by positivity)
  have hmR : (m : ℝ) ≤ ((M : ℝ)+1)*(W : ℝ) := by exact_mod_cast hm.le
  have hterm : ∀ i ∈ Finset.range s,
      fineTerm m i z' - fineTerm m i z ≤
        ((M : ℝ)+1)*(D/2)*((2^i : ℕ) : ℝ) := by
    intro i hi
    have his : i ≤ s := (Finset.mem_range.mp hi).le
    let w : ℕ := 2^i
    let L : ℕ := 2^(s-i)
    have hwL : w*L = W := by
      dsimp [w, L]
      rw [← pow_add, Nat.add_sub_of_le his, ← hW]
    have hL : 0 < L := by dsimp [L]; positivity
    have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
    have hwLr : (w : ℝ)*(L : ℝ) = (W : ℝ) := by exact_mod_cast hwL
    have ha : (z^w)^L = z^W := by rw [← pow_mul, hwL]
    have hb : (z'^w)^L = z'^W := by rw [← pow_mul, hwL]
    have hg := probability_power_gap (a := z^w) (b := z'^w)
      (pow_pos hz w) (pow_le_pow_left₀ hz.le hzz w) hL
    rw [ha, hb] at hg
    have hg' : probability (z'^w)-probability (z^w) ≤ D/(4*(L : ℝ)) := by
      calc
        _ ≤ _ := hg
        _ = _ := by
          dsimp [D]
          field_simp [hLr.ne', (pow_pos hz W).ne']
    have hweight : ((m/w : ℕ) : ℝ)*(w : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self m w
    change fineTerm m i z' - fineTerm m i z ≤ ((M : ℝ)+1)*(D/2)*(w : ℝ)
    calc
      _ = 2*((m/w : ℕ) : ℝ)*(w : ℝ)*
          (probability (z'^w)-probability (z^w)) := by
        unfold fineTerm
        dsimp [w]
        ring
      _ ≤ 2*((m/w : ℕ) : ℝ)*(w : ℝ)*(D/(4*(L : ℝ))) :=
        mul_le_mul_of_nonneg_left hg' (by positivity)
      _ ≤ 2*((M : ℝ)+1)*(W : ℝ)*(D/(4*(L : ℝ))) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hweight, hmR])
          (by positivity)
      _ = _ := by
        rw [← hwLr]
        field_simp [hLr.ne'] <;> ring
  have hsum : (∑ i ∈ Finset.range s, ((2^i : ℕ) : ℝ)) ≤ (W : ℝ) := by
    rw [hW]
    push_cast
    linarith [dyadic_sum s]
  unfold fineMean
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range s, ((M : ℝ)+1)*(D/2)*((2^i : ℕ) : ℝ) :=
      Finset.sum_le_sum hterm
    _ = ((M : ℝ)+1)*(D/2)*(∑ i ∈ Finset.range s, ((2^i : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ ((M : ℝ)+1)*(D/2)*(W : ℝ) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by dsimp [D]; ring

theorem fine_mean_drift (m s W M : ℕ) (hW : W = 2^s)
    (hm : m < (M+1)*W) {z z' : ℝ} (hz : 0 < z) (hz' : 0 < z') :
    |fineMean m s z' - fineMean m s z| ≤
      ((M : ℝ)+1)*(W : ℝ)/2*(|z'^W-z^W|/min (z'^W) (z^W)) := by
  by_cases h : z ≤ z'
  · have hp := pow_le_pow_left₀ hz.le h W
    rw [abs_of_nonneg (sub_nonneg.mpr (fineMean_mono m s hz.le h)),
      abs_of_nonneg (sub_nonneg.mpr hp), min_eq_right hp]
    exact fine_mean_drift_ordered m s W M hW hm hz h
  · have h' : z' ≤ z := le_of_not_ge h
    have hp := pow_le_pow_left₀ hz'.le h' W
    simp only [abs_of_nonpos (sub_nonpos.mpr (fineMean_mono m s hz'.le h')),
      abs_of_nonpos (sub_nonpos.mpr hp), min_eq_left hp, neg_sub]
    exact fine_mean_drift_ordered m s W M hW hm hz' h'

/-- Exact cut into fine and coarse reference means, for all depths. -/
theorem reference_split (m s t : ℕ) (z : ℝ) :
    fineMean m (s+t) z =
      fineMean m s z + ((2^s : ℕ) : ℝ)*fineMean (m/2^s) t (z^(2^s : ℕ)) := by
  induction t with
  | zero => simp [fineMean]
  | succ t ih =>
    rw [show s+(t+1) = (s+t)+1 by omega, fineMean_succ,
      fineMean_succ (m/2^s) t, ih]
    have ht : fineTerm m (s+t) z =
        ((2^s : ℕ) : ℝ)*fineTerm (m/2^s) t (z^(2^s : ℕ)) := by
      unfold fineTerm
      rw [show (2 : ℕ)^(s+t) = 2^s*2^t by rw [pow_add],
        ← Nat.div_div_eq_div_mul, pow_mul]
      push_cast
      ring
    rw [ht]
    ring

noncomputable def intervalCenter (m s W : ℕ) (z shift : ℝ) : ℝ :=
  fineMean m s z + (W : ℝ)*shift

/-- The exact rational test in #162 implies overlap in original-row units.
The shift is xi_M-gamma. -/
theorem adjacent_overlap (m s W M : ℕ) (hW : W = 2^s)
    (hm : m < (M+1)*W) (z z' shift shift' h h' : ℝ)
    (hz : 0 < z) (hz' : 0 < z')
    (hcheck : |shift'-shift| +
      ((M : ℝ)+1)/2*(|z'^W-z^W|/min (z'^W) (z^W)) ≤ h+h') :
    |intervalCenter m s W z' shift' - intervalCenter m s W z shift| ≤
      (W : ℝ)*(h+h') := by
  have hd := fine_mean_drift m s W M hW hm hz hz'
  unfold intervalCenter
  rw [show fineMean m s z' + (W : ℝ)*shift' -
      (fineMean m s z + (W : ℝ)*shift) =
      (fineMean m s z'-fineMean m s z)+(W : ℝ)*(shift'-shift) by ring]
  calc
    _ ≤ |fineMean m s z'-fineMean m s z| + |(W : ℝ)*(shift'-shift)| :=
      abs_add_le _ _
    _ ≤ ((M : ℝ)+1)*(W : ℝ)/2*(|z'^W-z^W|/min (z'^W) (z^W)) +
        (W : ℝ)*|shift'-shift| := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (W : ℝ) by positivity)]
      exact add_le_add hd le_rfl
    _ = (W : ℝ)*(|shift'-shift| +
        ((M : ℝ)+1)/2*(|z'^W-z^W|/min (z'^W) (z^W))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcheck (by positivity)

/-- Finite chain coverage, even if certificate centers move backwards. -/
theorem chain_covers (c r : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    (∀ i < n, |c (i+1)-c i| ≤ r i+r (i+1)) →
    c n-r n ≤ x → x ≤ c 0+r 0 →
    ∃ i ≤ n, c i-r i ≤ x ∧ x ≤ c i+r i := by
  induction n with
  | zero =>
    intro _ hlo hhi
    exact ⟨0, le_rfl, hlo, hhi⟩
  | succ n ih =>
    intro hs hlo hhi
    by_cases hn : c n-r n ≤ x
    · obtain ⟨i, hi, hil, hir⟩ :=
        ih (fun j hj => hs j (by omega)) hn hhi
      exact ⟨i, by omega, hil, hir⟩
    · refine ⟨n+1, le_rfl, hlo, ?_⟩
      have ht := (abs_le.mp (hs n (Nat.lt_succ_self n))).1
      linarith

theorem rational_chain_covers (m s W M n : ℕ) (hW : W = 2^s)
    (hm : m < (M+1)*W) (z shift h : ℕ → ℝ)
    (hz : ∀ i ≤ n, 0 < z i)
    (hsteps : ∀ i < n, |shift (i+1)-shift i| +
      ((M : ℝ)+1)/2*(|(z (i+1))^W-(z i)^W|/
        min ((z (i+1))^W) ((z i)^W)) ≤ h i+h (i+1))
    (k : ℝ)
    (hlo : intervalCenter m s W (z n) (shift n)-(W : ℝ)*h n ≤ k)
    (hhi : k ≤ intervalCenter m s W (z 0) (shift 0)+(W : ℝ)*h 0) :
    ∃ i ≤ n, |k-intervalCenter m s W (z i) (shift i)| ≤ (W : ℝ)*h i := by
  have hs : ∀ i < n,
      |intervalCenter m s W (z (i+1)) (shift (i+1)) -
        intervalCenter m s W (z i) (shift i)| ≤
        (W : ℝ)*h i+(W : ℝ)*h (i+1) := by
    intro i hi
    have hh := adjacent_overlap m s W M hW hm (z i) (z (i+1))
      (shift i) (shift (i+1)) (h i) (h (i+1))
      (hz i hi.le) (hz (i+1) (by omega)) (hsteps i hi)
    rw [mul_add] at hh
    exact hh
  obtain ⟨i, hi, hil, hir⟩ := chain_covers
    (fun i => intervalCenter m s W (z i) (shift i)) (fun i => (W : ℝ)*h i)
    k n hs hlo hhi
  exact ⟨i, hi, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Final exact coarse-endpoint check transports to the unbounded original
row, once the certified tilt comparison z<=zstar is established. -/
theorem final_endpoint (m s t W M : ℕ) (hW : W = 2^s) (hM : M = m/W)
    (z zstar shift h : ℝ) (hz : 0 ≤ z) (hzz : z ≤ zstar)
    (hcert : shift-h ≤ fineMean M t (z^W)-5*((M : ℝ)+1)/128) :
    intervalCenter m s W z shift-(W : ℝ)*h ≤
      fineMean m (s+t) zstar-5*(m : ℝ)/128 := by
  have hWp : 0 < W := by rw [hW]; positivity
  have hm : m < (M+1)*W := by rw [hM]; exact row_lt m W hWp
  have hmR : (m : ℝ) ≤ ((M : ℝ)+1)*(W : ℝ) := by exact_mod_cast hm.le
  have hsplit := reference_split m s t z
  rw [← hW, ← hM] at hsplit
  have hmono := fineMean_mono m (s+t) hz hzz
  calc
    _ = fineMean m s z+(W : ℝ)*(shift-h) := by unfold intervalCenter; ring
    _ ≤ fineMean m s z+(W : ℝ)*(fineMean M t (z^W)-5*((M : ℝ)+1)/128) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hcert (Nat.cast_nonneg W))
    _ = fineMean m (s+t) z-5*((M : ℝ)+1)*(W : ℝ)/128 := by rw [hsplit]; ring
    _ ≤ _ := by nlinarith only [hmR, hmono]

/-- At tilt one the exact initial coarse-center test covers all three
families q=0,1,2 (the q unit factors shift the center by q/2). -/
theorem initial_endpoint (m s t W M : ℕ) (hW : W = 2^s) (hM : M = m/W)
    (shift h q : ℝ) (hq : 0 ≤ q) (hq2 : q ≤ 2)
    (hcert : |fineMean M t 1-shift|+1 ≤ h) :
    |(fineMean m (s+t) 1-q/2)-intervalCenter m s W 1 shift| ≤
      (W : ℝ)*h := by
  have hWp : 0 < W := by rw [hW]; positivity
  have hWr : 1 ≤ (W : ℝ) := by
    exact_mod_cast (show 1 ≤ W by omega)
  have hsplit := reference_split m s t (1 : ℝ)
  rw [← hW, ← hM, one_pow] at hsplit
  have he : (fineMean m (s+t) 1-q/2)-intervalCenter m s W 1 shift =
      (W : ℝ)*(fineMean M t 1-shift)+ -(q/2) := by
    rw [hsplit]
    unfold intervalCenter
    ring
  rw [he]
  calc
    _ ≤ |(W : ℝ)*(fineMean M t 1-shift)|+|-(q/2)| := abs_add_le _ _
    _ = (W : ℝ)*|fineMean M t 1-shift|+q/2 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (W : ℝ) by positivity),
        abs_neg, abs_of_nonneg (show 0 ≤ q/2 by linarith)]
    _ ≤ (W : ℝ)*(|fineMean M t 1-shift|+1) := by
      nlinarith only [hWr, hq2]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcert (by positivity)

/-- Coverage of every real, hence integer, position between the literal
reference shoulder and the center. All chain conditions are exactly in
coarse units. No derivative or monotonicity hypothesis on shifts. -/
theorem central_certificate_covers (m s t W M n : ℕ)
    (hW : W = 2^s) (hM : M = m/W) (z shift h : ℕ → ℝ)
    (hz : ∀ i ≤ n, 0 < z i) (hz0 : z 0 = 1)
    (zstar q k : ℝ) (hq : 0 ≤ q) (hq2 : q ≤ 2)
    (hzt : z n ≤ zstar)
    (hfirst : |fineMean M t 1-shift 0|+1 ≤ h 0)
    (hlast : shift n-h n ≤ fineMean M t ((z n)^W)-5*((M : ℝ)+1)/128)
    (hsteps : ∀ i < n, |shift (i+1)-shift i| +
      ((M : ℝ)+1)/2*(|(z (i+1))^W-(z i)^W|/
        min ((z (i+1))^W) ((z i)^W)) ≤ h i+h (i+1))
    (hklo : fineMean m (s+t) zstar-5*(m : ℝ)/128 ≤ k)
    (hkhi : k ≤ fineMean m (s+t) 1-q/2) :
    ∃ i ≤ n, |k-intervalCenter m s W (z i) (shift i)| ≤ (W : ℝ)*h i := by
  have hWp : 0 < W := by rw [hW]; positivity
  have hm : m < (M+1)*W := by rw [hM]; exact row_lt m W hWp
  have hL := final_endpoint m s t W M hW hM (z n) zstar
    (shift n) (h n) (hz n le_rfl).le hzt hlast
  have hU := initial_endpoint m s t W M hW hM (shift 0) (h 0) q hq hq2 hfirst
  apply rational_chain_covers m s W M n hW hm z shift h hz hsteps k (hL.trans hklo)
  rw [hz0]
  linarith only [hkhi, (abs_le.mp hU).2]

/-- The actual protected center equals the full reference mean at tilt one.
This removes the source-identification premise from the initial endpoint. -/
theorem reference_at_one_eq_center (m t : ℕ) (ht : m < 2^t) :
    fineMean m t 1 = (BinaryResearch.center (2*m) : ℝ) := by
  induction t generalizing m with
  | zero =>
    have hm : m = 0 := by simpa using ht
    subst m
    simp [fineMean, BinaryResearch.center]
  | succ t ih =>
    have ht' : m/2 < 2^t := by
      rw [pow_succ] at ht
      omega
    have h1 : fineMean m 1 1 = (m : ℝ) := by
      simp [fineMean, fineTerm, probability] <;> ring
    have hsplit := reference_split m 1 t (1 : ℝ)
    rw [show 1+t = t+1 by omega, h1] at hsplit
    norm_num at hsplit
    calc
      fineMean m (t+1) 1 = (m : ℝ)+2*fineMean (m/2) t 1 := hsplit
      _ = (m : ℝ)+2*(BinaryResearch.center (2*(m/2)) : ℝ) := by rw [ih (m/2) ht']
      _ = _ := by
        rw [BinaryResearch.center_double m, BinaryResearch.center_even_part m]
        push_cast
        ring

/-- Coverage stated using the literal protected centers on both the
original and coarse rows, with no assumption identifying those centers
with the reference mean. The full-depth condition includes all scales. -/
theorem source_certificate_covers (m s t W M n : ℕ)
    (hW : W = 2^s) (hM : M = m/W) (hdepth : m < 2^(s+t))
    (z shift h : ℕ → ℝ) (hz : ∀ i ≤ n, 0 < z i) (hz0 : z 0 = 1)
    (zstar q k : ℝ) (hq : 0 ≤ q) (hq2 : q ≤ 2) (hzt : z n ≤ zstar)
    (hfirst : |(BinaryResearch.center (2*M) : ℝ)-shift 0|+1 ≤ h 0)
    (hlast : shift n-h n ≤ fineMean M t ((z n)^W)-5*((M : ℝ)+1)/128)
    (hsteps : ∀ i < n, |shift (i+1)-shift i| +
      ((M : ℝ)+1)/2*(|(z (i+1))^W-(z i)^W|/
        min ((z (i+1))^W) ((z i)^W)) ≤ h i+h (i+1))
    (hklo : fineMean m (s+t) zstar-5*(m : ℝ)/128 ≤ k)
    (hkhi : k ≤ (BinaryResearch.center (2*m) : ℝ)-q/2) :
    ∃ i ≤ n, |k-intervalCenter m s W (z i) (shift i)| ≤ (W : ℝ)*h i := by
  have hmul : M*W ≤ m := by rw [hM]; exact Nat.div_mul_le_self m W
  have hpow : (2 : ℕ)^(s+t) = W*2^t := by rw [hW, pow_add]
  have hct : M < 2^t := by
    by_contra! hbad
    have hle := Nat.mul_le_mul_right W hbad
    rw [Nat.mul_comm (2^t) W, ← hpow] at hle
    omega
  have hfirst' : |fineMean M t 1-shift 0|+1 ≤ h 0 := by
    rw [reference_at_one_eq_center M t hct]
    exact hfirst
  have hhi' : k ≤ fineMean m (s+t) 1-q/2 := by
    rw [reference_at_one_eq_center m (s+t) hdepth]
    exact hkhi
  exact central_certificate_covers m s t W M n hW hM z shift h hz hz0
    zstar q k hq hq2 hzt hfirst' hlast hsteps hklo hhi'

end Swarm.BBFM7.CentralIntervalChain

#print axioms Swarm.BBFM7.CentralIntervalChain.fine_mean_drift
#print axioms Swarm.BBFM7.CentralIntervalChain.reference_split
#print axioms Swarm.BBFM7.CentralIntervalChain.central_certificate_covers

#print axioms Swarm.BBFM7.CentralIntervalChain.reference_at_one_eq_center
#print axioms Swarm.BBFM7.CentralIntervalChain.source_certificate_covers
