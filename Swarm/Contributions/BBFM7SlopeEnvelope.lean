import Swarm.Contributions.BBFM7BlockLag

/-!
A scale-dependent sufficient bound for the terminal slope-proximity
inequality.  This module isolates the real arithmetic from the polynomial
coefficient estimates; the accompanying note derives the latter from the
actual source blocks.
-/
namespace Swarm.BBFM7.SlopeEnvelope
set_option linter.unnecessarySeqFocus false

theorem error_budget (m k : ℝ) (hk : 512 ≤ k) (hm : 1024*k ≤ m)
    (hc : 256*k^3 ≤ m^2) :
    6*k^3*(3+5*m/k^2)^2 ≤ m^2 := by
  have hk0 : 0 < k := by linarith
  have hm0 : 0 < m := by linarith
  have h1 := mul_le_mul_of_nonneg_right hc hk0.le
  have h2 := mul_le_mul_of_nonneg_right hm (mul_nonneg hm0.le hk0.le)
  have h3 := mul_le_mul_of_nonneg_right hk (sq_nonneg m)
  have hb : 54*k^4+180*m*k^2+150*m^2 ≤ m^2*k := by
    nlinarith only [h1,h2,h3]
  have he : 6*k^3*(3+5*m/k^2)^2*k =
      54*k^4+180*m*k^2+150*m^2 := by
    field_simp [ne_of_gt hk0]
    <;> ring
  exact le_of_mul_le_mul_right (by rwa [he]) hk0

/-- Normalized slope proximity follows from a relative error of order
1 + m/k^2 in each adjacent ratio, with smoothing curvature of order m/k^2. -/
theorem slope_of_error_budget (m k a a' b b' : ℝ)
    (hk : 512 ≤ k) (hm : 1024*k ≤ m) (hc : 256*k^3 ≤ m^2)
    (ha : m/k ≤ a)
    (he : |b-a| ≤ 3+5*m/k^2) (he' : |b'-a'| ≤ 3+5*m/k^2)
    (hcurv : m/(3*k^2) ≤ b-b') :
    2*((b-a)/a)*(b'-a') ≤ b-b' := by
  have hk0 : 0 < k := by linarith
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < a := (div_pos hm0 hk0).trans_le ha
  let d := 3+5*m/k^2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hprod : (b-a)*(b'-a') ≤ d^2 := by
    calc
      (b-a)*(b'-a') ≤ |(b-a)*(b'-a')| := le_abs_self _
      _ = |b-a| * |b'-a'| := abs_mul _ _
      _ ≤ d*d := mul_le_mul he he' (abs_nonneg _) hd
      _ = d^2 := by ring
  have hka : m ≤ k*a := by
    have h := (div_le_iff₀ hk0).mp ha
    simpa [mul_comm] using h
  have hbudget : 6*k^3*d^2 ≤ m^2 := error_budget m k hk hm hc
  have hbig : 6*k^3*((b-a)*(b'-a')) ≤ m^2 :=
    (mul_le_mul_of_nonneg_left hprod (by positivity)).trans hbudget
  have hsmall : 6*k^2*((b-a)*(b'-a')) ≤ m*a := by
    apply le_of_mul_le_mul_right _ hk0
    calc
      (6*k^2*((b-a)*(b'-a')))*k ≤ m^2 := by
        simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using hbig
      _ ≤ (m*a)*k := by
        have h := mul_le_mul_of_nonneg_left hka hm0.le
        simpa [pow_two,mul_assoc,mul_left_comm,mul_comm] using h
  have hratio : 2*((b-a)/a)*(b'-a') ≤ m/(3*k^2) := by
    have hz : 0 < 3*k^2 := by positivity
    have htarget : 2*((b-a)/a)*(b'-a') = (2*((b-a)*(b'-a')))/a := by ring
    rw [htarget]
    apply (div_le_iff₀ ha0).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hz).mpr
    nlinarith only [hsmall]
  exact hratio.trans hcurv

/-- Curvature of a positive smoothing sequence in adjacent-ratio coordinates.
The local power-concavity hypothesis is the exact integer PC after division
by the two positive neighboring coefficients. -/
theorem curvature_from_pc (m k b b' : ℝ)
    (hk : 2 ≤ k) (hm : 2*k ≤ m)
    (hl : 2*m-k+1 ≤ k*b) (hu : k*b ≤ 2*m+k-1)
    (hpc : b'*(b+2*m-2) ≤ 2*m*b-1) :
    m/(3*k^2) ≤ b-b' := by
  have hk0 : 0 < k := by linarith
  have hm0 : 0 < m := by linarith
  have hb : m ≤ k*(b-1) := by linarith
  have hb0 : 0 ≤ b-1 := by
    by_contra! hn
    have hn' := mul_neg_of_pos_of_neg hk0 hn
    linarith
  have hbu : b ≤ m+1 := by
    have hsub : k*(b-1) ≤ 2*m-1 := by linarith
    have hdiv : b-1 ≤ (2*m-1)/k := (le_div_iff₀ hk0).mpr (by simpa [mul_comm] using hsub)
    have hscale : (2*m-1)/k ≤ m := by
      apply (div_le_iff₀ hk0).mpr
      nlinarith
    linarith
  have hfac : 0 < b+2*m-2 := by linarith
  have hh : (b-1)^2 ≤ (b-b')*(b+2*m-2) := by nlinarith only [hpc]
  have hdiff : 0 ≤ b-b' := by
    by_contra! hn
    have h := mul_neg_of_neg_of_pos hn hfac
    nlinarith only [hh,h,sq_nonneg (b-1)]
  have hh' : (b-1)^2 ≤ (b-b')*(3*m) :=
    hh.trans (mul_le_mul_of_nonneg_left (by linarith) hdiff)
  have hsq : m^2 ≤ (k*(b-1))^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ k*(b-1)+m by positivity)]
  have hh'' := mul_le_mul_of_nonneg_left hh' (sq_nonneg k)
  apply (div_le_iff₀ (by positivity : 0 < 3*k^2)).mpr
  apply le_of_mul_le_mul_right _ hm0
  nlinarith only [hsq,hh'']

end Swarm.BBFM7.SlopeEnvelope
