import Mathlib.Tactic

/-! Finite tail replacement for the untruncated geometric stages in #160.
The last atom of a capped geometric law is replaced by two nonnegative
real atoms. It retains the exact uncapped first two moments while
dominating the capped law for every increasing real payoff. No infinite
sums, limit exchange, or independence of the literal source lags. -/

namespace Swarm.BBFM7.FiniteGeometricTail

noncomputable section
open Finset

/-- A finite geometric prefix with either its capped last atom or a
two-atom tail. The latter has geometric mean and variance. -/
def stagePay (r : ℝ) (full : Bool) : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => if full then
      (1/(1+r))*f 0 + (r/(1+r))*f ((1+r)/(1-r))
    else f 0
  | K+1, f => (1-r)*f 0 + r*stagePay r full K (fun e => f (e+1))

theorem stagePay_mono (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (full : Bool) (K : ℕ) (f g : ℝ → ℝ) (h : ∀ x, f x ≤ g x) :
    stagePay r full K f ≤ stagePay r full K g := by
  induction K generalizing f g with
  | zero =>
    cases full
    · simpa [stagePay] using h 0
    · simp [stagePay]
      have hp : 0 < 1+r := by linarith
      exact add_le_add
        (mul_le_mul_of_nonneg_left (h 0) (inv_nonneg.mpr hp.le))
        (mul_le_mul_of_nonneg_left (h ((1+r)/(1-r))) (div_nonneg hr hp.le))
  | succ K ih =>
    rw [stagePay, stagePay]
    exact add_le_add (mul_le_mul_of_nonneg_left (h 0) (sub_nonneg.mpr hr1))
      (mul_le_mul_of_nonneg_left (ih _ _ (fun x => h (x+1))) hr)

/-- Identifies the capped branch with the finite law used in #210/#211. -/
theorem capped_sum (r : ℝ) (K : ℕ) (f : ℝ → ℝ) :
    stagePay r false K f =
      (∑ e ∈ range K, (1-r)*r^e*f (e:ℝ)) + r^K*f (K:ℝ) := by
  induction K generalizing f with
  | zero => simp [stagePay]
  | succ K ih =>
    rw [stagePay, ih]
    have hs : r*(∑ e ∈ range K, (1-r)*r^e*f ((e:ℝ)+1)) =
        ∑ e ∈ range K, (1-r)*r^(e+1)*f ((e:ℝ)+1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      rw [pow_succ]
      ring
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_succ, Nat.cast_zero, pow_zero, mul_one]
    rw [mul_add, hs, pow_succ]
    ring

/-- The surrogate dominates the cap itself, not merely its first moments.
Thus any monotone envelope of a signed phase payoff can use it. -/
theorem stagePay_dominates (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (K : ℕ) (f : ℝ → ℝ) (hf : Monotone f) :
    stagePay r false K f ≤ stagePay r true K f := by
  induction K generalizing f with
  | zero =>
    simp [stagePay]
    have hp : 0 < 1+r := by linarith
    have hd : 0 < 1-r := by linarith
    have hw : 1/(1+r)+r/(1+r) = 1 := by
      field_simp [hp.ne']
    calc
      f 0 = (1/(1+r))*f 0 + (r/(1+r))*f 0 := by
        rw [← add_mul, hw, one_mul]
      _ ≤ _ := by
        simpa [one_div] using add_le_add_right
          (mul_le_mul_of_nonneg_left (hf (div_nonneg hp.le hd.le))
            (div_nonneg hr hp.le)) ((1+r)⁻¹*f 0)
  | succ K ih =>
    rw [stagePay, stagePay]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (ih (fun e => f (e+1)) (fun _ _ h => hf (add_le_add_left h 1))) hr) _

/-- Exact mean and central variance by the one-step mixture identity. -/
def stageMoments (r : ℝ) (full : Bool) : ℕ → ℝ × ℝ
  | 0 => if full then (r/(1-r), r/(1-r)^2) else (0,0)
  | K+1 =>
    let p := stageMoments r full K
    (r*(1+p.1), r*p.2+r*(1-r)*(1+p.1)^2)

/-- Every affine square has exactly the advertised finite moments. -/
theorem stagePay_square (r : ℝ) (hr : 0 ≤ r)
    (full : Bool) (hfull : full = true → r < 1)
    (K : ℕ) (A a c : ℝ) :
    stagePay r full K (fun e => A+(a+c*e)^2) =
      A+(a+c*(stageMoments r full K).1)^2+
        c^2*(stageMoments r full K).2 := by
  induction K generalizing a with
  | zero =>
    cases full with
    | false => simp [stagePay, stageMoments]
    | true =>
      have hp : 1+r ≠ 0 := by linarith
      have hd : 1-r ≠ 0 := by have h := hfull rfl; linarith
      simp [stagePay, stageMoments]
      field_simp [hp, hd]
      ring
  | succ K ih =>
    rw [stagePay]
    have he : (fun e : ℝ => A+(a+c*(e+1))^2) =
        (fun e : ℝ => A+((a+c)+c*e)^2) := by
      funext e
      ring
    rw [he, ih (a+c)]
    simp only [stageMoments]
    ring

/-- The uncapped moments are EXACT, for every finite prefix length.
No term depending on K has to be enclosed or discarded. -/
theorem full_moments (r : ℝ) (hr1 : r < 1) (K : ℕ) :
    stageMoments r true K = (r/(1-r), r/(1-r)^2) := by
  have hd : 1-r ≠ 0 := by linarith
  induction K with
  | zero => simp [stageMoments]
  | succ K ih =>
    rw [stageMoments, ih]
    apply Prod.ext <;> dsimp <;> field_simp [hd] <;> ring

theorem full_square (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (K : ℕ) (A a c : ℝ) :
    stagePay r true K (fun e => A+(a+c*e)^2) =
      A+(a+c*(r/(1-r)))^2+c^2*(r/(1-r)^2) := by
  rw [stagePay_square r hr true (fun _ => hr1), full_moments r hr1]

/-- Independent mixed reference innovations with the same dyadic recursion
as the actual-source comparison in #211. "full" chooses the tail replacement
independently at each stage. -/
def lagPay (r b : ℕ → ℝ) (K : ℕ → ℕ → ℕ)
    (full : ℕ → Bool) (F : ℝ → ℝ) :
    ℕ → ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, _, _, _, x => F x
  | d+1, m, w, p, x =>
    stagePay (r w) (full w) (K m w) (fun e =>
      lagPay r b K full F d (m/2) (2*w)
        ((p+e+1)/2) (x+b w*(p+e)))

theorem lagPay_mono (r b : ℕ → ℝ) (K : ℕ → ℕ → ℕ)
    (full : ℕ → Bool) (F : ℝ → ℝ)
    (hr : ∀ w, 0 ≤ r w) (hr1 : ∀ w, r w ≤ 1)
    (hb : ∀ w, 0 ≤ b w) (hF : Monotone F)
    (d m w : ℕ) (p P x X : ℝ) (hp : p ≤ P) (hx : x ≤ X) :
    lagPay r b K full F d m w p x ≤ lagPay r b K full F d m w P X := by
  induction d generalizing m w p P x X with
  | zero => exact hF hx
  | succ d ih =>
    rw [lagPay, lagPay]
    apply stagePay_mono _ (hr w) (hr1 w)
    intro e
    apply ih
    · linarith
    · exact add_le_add hx (mul_le_mul_of_nonneg_left
        (add_le_add_left hp e) (hb w))

/-- Arbitrary mixed replacement of capped stages is sound for every
increasing payoff; rho=1 is allowed only in the deterministic capped case. -/
theorem lagPay_dominates (r b : ℕ → ℝ) (K : ℕ → ℕ → ℕ)
    (full : ℕ → Bool) (F : ℝ → ℝ)
    (hr : ∀ w, 0 ≤ r w) (hr1 : ∀ w, r w ≤ 1)
    (hfull : ∀ w, full w = true → r w < 1)
    (hb : ∀ w, 0 ≤ b w) (hF : Monotone F)
    (d m w : ℕ) (p x : ℝ) :
    lagPay r b K (fun _ => false) F d m w p x ≤
      lagPay r b K full F d m w p x := by
  induction d generalizing m w p x with
  | zero => rfl
  | succ d ih =>
    let f : ℝ → ℝ := fun e => lagPay r b K full F d (m/2) (2*w)
      ((p+e+1)/2) (x+b w*(p+e))
    have hf : Monotone f := by
      intro e e' he
      dsimp only [f]
      apply lagPay_mono r b K full F hr hr1 hb hF
      · linarith
      · exact add_le_add_right (mul_le_mul_of_nonneg_left
          (add_le_add_right he p) (hb w)) x
    rw [lagPay, lagPay]
    change _ ≤ stagePay (r w) (full w) (K m w) f
    calc
      _ ≤ stagePay (r w) false (K m w) f := by
        apply stagePay_mono _ (hr w) (hr1 w)
        intro e
        exact ih (m/2) (2*w) ((p+e+1)/2) (x+b w*(p+e))
      _ ≤ _ := by
        cases he : full w
        · rfl
        · exact stagePay_dominates (r w) (hr w) (hfull w he) (K m w) f hf

def lagCoeff (b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | d+1, w => b w+lagCoeff b d (2*w)/2

def lagMean (r b : ℕ → ℝ) (K : ℕ → ℕ → ℕ) (full : ℕ → Bool) :
    ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | d+1, m, w =>
    lagMean r b K full d (m/2) (2*w)+lagCoeff b d (2*w)/2+
      lagCoeff b (d+1) w*(stageMoments (r w) (full w) (K m w)).1

def lagVariance (r b : ℕ → ℝ) (K : ℕ → ℕ → ℕ) (full : ℕ → Bool) :
    ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | d+1, m, w =>
    lagVariance r b K full d (m/2) (2*w)+
      (lagCoeff b (d+1) w)^2*(stageMoments (r w) (full w) (K m w)).2

/-- Exact mixed reference evaluation, retaining the signed cross term. -/
theorem lagPay_square (r b : ℕ → ℝ) (K : ℕ → ℕ → ℕ)
    (full : ℕ → Bool) (hr : ∀ w, 0 ≤ r w)
    (hfull : ∀ w, full w = true → r w < 1)
    (A h : ℝ) (d m w : ℕ) (p x : ℝ) :
    lagPay r b K full (fun y => A+(y-h)^2) d m w p x =
      A+(x-h+lagCoeff b d w*p+lagMean r b K full d m w)^2+
        lagVariance r b K full d m w := by
  induction d generalizing m w p x with
  | zero => simp [lagPay, lagCoeff, lagMean, lagVariance]
  | succ d ih =>
    let c := lagCoeff b d (2*w)
    let o := lagMean r b K full d (m/2) (2*w)
    let v := lagVariance r b K full d (m/2) (2*w)
    let C := b w+c/2
    calc
      _ = stagePay (r w) (full w) (K m w)
          (fun e => A+v+(x-h+c/2+o+C*p+C*e)^2) := by
        rw [lagPay]
        apply congrArg (stagePay (r w) (full w) (K m w))
        funext e
        rw [ih]
        dsimp [c, o, v, C]
        ring
      _ = _ := by
        rw [stagePay_square (r w) (hr w) (full w) (hfull w)]
        simp only [lagCoeff, lagMean, lagVariance]
        dsimp [c, o, v, C]
        ring

/-- Pointwise comparison on the nonnegative support of the mixed law. -/
theorem stagePay_nonneg_support (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (full : Bool) (hfull : full = true → r < 1) (K : ℕ)
    (f g : ℝ → ℝ) (h : ∀ x, 0 ≤ x → f x ≤ g x) :
    stagePay r full K f ≤ stagePay r full K g := by
  induction K generalizing f g with
  | zero =>
    cases full with
    | false => simpa [stagePay] using h 0 le_rfl
    | true =>
      have hp : 0 < 1+r := by linarith
      have hd : 0 < 1-r := by have hh := hfull rfl; linarith
      simp [stagePay]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (h 0 le_rfl) (inv_nonneg.mpr hp.le))
        (mul_le_mul_of_nonneg_left (h _ (div_nonneg hp.le hd.le))
          (div_nonneg hr hp.le))
  | succ K ih =>
    rw [stagePay, stagePay]
    exact add_le_add (mul_le_mul_of_nonneg_left (h 0 le_rfl) (sub_nonneg.mpr hr1))
      (mul_le_mul_of_nonneg_left
        (ih _ _ (fun x hx => h (x+1) (by linarith))) hr)

theorem lagPay_nonneg_support (r b : ℕ → ℝ) (K : ℕ → ℕ → ℕ)
    (full : ℕ → Bool) (F G : ℝ → ℝ)
    (hr : ∀ w, 0 ≤ r w) (hr1 : ∀ w, r w ≤ 1)
    (hfull : ∀ w, full w = true → r w < 1) (hb : ∀ w, 0 ≤ b w)
    (hFG : ∀ y, 0 ≤ y → F y ≤ G y)
    (d m w : ℕ) (p x : ℝ) (hp : 0 ≤ p) (hx : 0 ≤ x) :
    lagPay r b K full F d m w p x ≤ lagPay r b K full G d m w p x := by
  induction d generalizing m w p x with
  | zero => exact hFG x hx
  | succ d ih =>
    rw [lagPay, lagPay]
    apply stagePay_nonneg_support _ (hr w) (hr1 w) _ (hfull w)
    intro e he
    apply ih
    · linarith
    · exact add_nonneg hx (mul_nonneg (hb w) (add_nonneg hp he))

/-- The monotone envelope used in #211. It is important NOT to compare the
signed square directly, as it need not be increasing. -/
def signedEnvelope (h y : ℝ) : ℝ := max (h^2) ((max 0 y-h)^2)

theorem signedEnvelope_mono (h : ℝ) : Monotone (signedEnvelope h) := by
  intro x y hxy
  have hxy' : max 0 x ≤ max 0 y := max_le_max le_rfl hxy
  unfold signedEnvelope
  apply max_le
  · exact le_max_left _ _
  · by_cases hs : max 0 x ≤ 2*h
    · have hh := mul_nonneg (le_max_left 0 x) (sub_nonneg.mpr hs)
      exact (show (max 0 x-h)^2 ≤ h^2 by nlinarith only [hh]).trans
        (le_max_left _ _)
    · have hs' : 2*h < max 0 x := lt_of_not_ge hs
      have hy0 : 0 ≤ max 0 y := le_max_left _ _
      have hh := mul_nonneg (sub_nonneg.mpr hxy')
        (show 0 ≤ max 0 y+max 0 x-2*h by linarith)
      exact (show (max 0 x-h)^2 ≤ (max 0 y-h)^2 by nlinarith only [hh]).trans
        (le_max_right _ _)

/-- This is the actual interface needed after the capped geometric
comparison: the signed-envelope expectation under the all-capped law is
bounded by the precise mixed mean/variance expression of the certificate,
even with some stages using untruncated moments. -/
theorem capped_signed_upper (r b : ℕ → ℝ) (K : ℕ → ℕ → ℕ)
    (full : ℕ → Bool) (hr : ∀ w, 0 ≤ r w) (hr1 : ∀ w, r w ≤ 1)
    (hfull : ∀ w, full w = true → r w < 1) (hb : ∀ w, 0 ≤ b w)
    (h : ℝ) (d m w : ℕ) (p x : ℝ) (hp : 0 ≤ p) (hx : 0 ≤ x) :
    lagPay r b K (fun _ => false) (signedEnvelope h) d m w p x ≤
      h^2+(x-h+lagCoeff b d w*p+lagMean r b K full d m w)^2+
        lagVariance r b K full d m w := by
  have hdom := lagPay_dominates r b K full (signedEnvelope h) hr hr1 hfull hb
    (signedEnvelope_mono h) d m w p x
  have hbound := lagPay_nonneg_support r b K full (signedEnvelope h)
    (fun y => h^2+(y-h)^2) hr hr1 hfull hb (fun y hy => by
      unfold signedEnvelope
      rw [max_eq_right hy]
      exact max_le (by nlinarith only [sq_nonneg (y-h)])
        (by nlinarith only [sq_nonneg h])) d m w p x hp hx
  rw [lagPay_square r b K full hr hfull] at hbound
  exact hdom.trans hbound

end
end Swarm.BBFM7.FiniteGeometricTail
