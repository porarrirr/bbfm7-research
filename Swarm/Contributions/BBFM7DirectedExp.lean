import Swarm.Contributions.BBFM7OuterReferenceMoments

/-! Exact directed fixed-point primitives for the #418 certificate.
No series remainder, floating point, or trusted numerical oracle is used.
The executable exponential enclosure is just natural division and squaring.
The clipped-geometric moment comparison never replaces a finite mean lower
bound by the untruncated mean. -/

namespace Swarm.BBFM7.DirectedExp

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

noncomputable def scaled (Q a : ℕ) : ℝ := (a:ℝ)/(Q:ℝ)

theorem floor_div_le (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/(b:ℝ) := by
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  apply (le_div_iff₀ hbR).2
  exact_mod_cast Nat.div_mul_le_self a b

theorem le_ceil_div (a b : ℕ) (hb : 0 < b) :
    (a:ℝ)/(b:ℝ) ≤ (ceilDiv a b:ℝ) := by
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hmod := Nat.mod_lt (a+b-1) hb
  have hsum : (a+b-1)/b*b+(a+b-1)%b = a+b-1 := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod (a+b-1) b
  have h : a ≤ (a+b-1)/b*b := by omega
  apply (div_le_iff₀ hbR).2
  unfold ceilDiv
  exact_mod_cast h

def squareStep (Q : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1*p.1/Q, ceilDiv (p.2*p.2) Q)

def squareLoop (Q : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | n+1, p => squareStep Q (squareLoop Q n p)

theorem step_lower (Q a : ℕ) (hQ : 0 < Q) :
    scaled Q (a*a/Q) ≤ (scaled Q a)^2 := by
  have hQR : (0:ℝ) < Q := by exact_mod_cast hQ
  calc
    scaled Q (a*a/Q) ≤ (((a*a:ℕ):ℝ)/(Q:ℝ))/(Q:ℝ) :=
      div_le_div_of_nonneg_right (floor_div_le (a*a) Q hQ) hQR.le
    _ = (scaled Q a)^2 := by push_cast; unfold scaled; ring

theorem step_upper (Q a : ℕ) (hQ : 0 < Q) :
    (scaled Q a)^2 ≤ scaled Q (ceilDiv (a*a) Q) := by
  have hQR : (0:ℝ) < Q := by exact_mod_cast hQ
  calc
    (scaled Q a)^2 = (((a*a:ℕ):ℝ)/(Q:ℝ))/(Q:ℝ) := by
      push_cast; unfold scaled; ring
    _ ≤ scaled Q (ceilDiv (a*a) Q) :=
      div_le_div_of_nonneg_right (le_ceil_div (a*a) Q hQ) hQR.le

theorem squareLoop_sound (Q : ℕ) (hQ : 0 < Q) (r : ℕ)
    (p : ℕ × ℕ) (x : ℝ)
    (hL : scaled Q p.1 ≤ Real.exp (-x))
    (hU : Real.exp (-x) ≤ scaled Q p.2) :
    scaled Q (squareLoop Q r p).1 ≤ Real.exp (-((2:ℝ)^r*x)) ∧
    Real.exp (-((2:ℝ)^r*x)) ≤ scaled Q (squareLoop Q r p).2 := by
  induction r with
  | zero => simpa [squareLoop] using And.intro hL hU
  | succ n ih =>
    have hpow : Real.exp (-((2:ℝ)^(n+1)*x)) =
        (Real.exp (-((2:ℝ)^n*x)))^2 := by
      rw [pow_two, ← Real.exp_add, pow_succ]
      congr 1
      ring
    rw [hpow]
    change scaled Q ((squareLoop Q n p).1*(squareLoop Q n p).1/Q) ≤ _ ∧
      _ ≤ scaled Q (ceilDiv ((squareLoop Q n p).2*(squareLoop Q n p).2) Q)
    constructor
    · exact (step_lower Q _ hQ).trans
        (pow_le_pow_left₀ (by unfold scaled; positivity) ih.1 2)
    · exact (pow_le_pow_left₀ (Real.exp_pos _).le ih.2 2).trans
        (step_upper Q _ hQ)

def expSeed (Q a d : ℕ) : ℕ × ℕ :=
  (Q*(d-a)/d, ceilDiv (Q*d) (d+a))

theorem expSeed_sound (Q a d : ℕ) (hQ : 0 < Q) (hd : 0 < d)
    (ha : a ≤ d) :
    scaled Q (expSeed Q a d).1 ≤ Real.exp (-(a:ℝ)/d) ∧
      Real.exp (-(a:ℝ)/d) ≤ scaled Q (expSeed Q a d).2 := by
  have hQR : (0:ℝ) < Q := by exact_mod_cast hQ
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hx : 0 ≤ (a:ℝ)/d := by positivity
  have hL : scaled Q (expSeed Q a d).1 ≤ 1-(a:ℝ)/d := by
    calc
      _ ≤ (((Q*(d-a):ℕ):ℝ)/(d:ℝ))/(Q:ℝ) :=
        div_le_div_of_nonneg_right (floor_div_le (Q*(d-a)) d hd) hQR.le
      _ = _ := by
        push_cast [Nat.cast_sub ha]
        field_simp [hQR.ne', hdR.ne'] <;> ring
  have hU : 1/(1+(a:ℝ)/d) ≤ scaled Q (expSeed Q a d).2 := by
    have hda : 0 < d+a := by omega
    have hdaR : (0:ℝ) < (d:ℝ)+a := by positivity
    calc
      _ = (((Q*d:ℕ):ℝ)/((d+a:ℕ):ℝ))/(Q:ℝ) := by
        push_cast
        field_simp [hQR.ne', hdR.ne', hdaR.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_ceil_div (Q*d) (d+a) hda) hQR.le
  have hE : 1-(a:ℝ)/d ≤ Real.exp (-(a:ℝ)/d) := by
    calc
      _ = -(a:ℝ)/d+1 := by ring
      _ ≤ _ := Real.add_one_le_exp _
  have hE' : Real.exp (-(a:ℝ)/d) ≤ 1/(1+(a:ℝ)/d) := by
    rw [show -(a:ℝ)/d = -((a:ℝ)/d) by ring, Real.exp_neg, inv_eq_one_div]
    exact (div_le_div_iff₀ (Real.exp_pos _) (by linarith only [hx])).2
      (by linarith only [Real.add_one_le_exp ((a:ℝ)/d)])
  exact ⟨hL.trans hE, hE'.trans hU⟩

def expBounds (Q a b r : ℕ) : ℕ × ℕ :=
  squareLoop Q r (expSeed Q a (b*2^r))

/-- Literal soundness of the executable integer evaluator, for every
nonnegative rational argument a/b and adequate scaling exponent r. -/
theorem expBounds_sound (Q a b r : ℕ) (hQ : 0 < Q) (hb : 0 < b)
    (ha : a ≤ b*2^r) :
    scaled Q (expBounds Q a b r).1 ≤ Real.exp (-(a:ℝ)/b) ∧
      Real.exp (-(a:ℝ)/b) ≤ scaled Q (expBounds Q a b r).2 := by
  have hd : 0 < b*2^r := Nat.mul_pos hb (by positivity)
  have hs := expSeed_sound Q a (b*2^r) hQ hd ha
  have hneg : -(a:ℝ)/((b*2^r:ℕ):ℝ) = -((a:ℝ)/((b*2^r:ℕ):ℝ)) := by ring
  rw [hneg] at hs
  have h := squareLoop_sound Q hQ r (expSeed Q a (b*2^r))
    ((a:ℝ)/((b*2^r:ℕ):ℝ)) hs.1 hs.2
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hscale : -((2:ℝ)^r*((a:ℝ)/((b*2^r:ℕ):ℝ))) = -(a:ℝ)/b := by
    push_cast
    field_simp [hbR.ne', show (2:ℝ)^r ≠ 0 by positivity]
  rw [hscale] at h
  exact h

/-- Division-free certificates for any proposed square-root endpoints.
The checker can compute them however it likes; this theorem verifies
only exact natural-number comparisons. -/
theorem sqrtBounds_sound (Q a b l u : ℕ) (hQ : 0 < Q) (hb : 0 < b)
    (hl : l*l*b ≤ a*Q*Q) (hu : a*Q*Q ≤ u*u*b) :
    scaled Q l ≤ Real.sqrt ((a:ℝ)/b) ∧
      Real.sqrt ((a:ℝ)/b) ≤ scaled Q u := by
  have hQR : (0:ℝ) < Q := by exact_mod_cast hQ
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  have hlR : (l:ℝ)*(l:ℝ)*b ≤ (a:ℝ)*Q*Q := by exact_mod_cast hl
  have huR : (a:ℝ)*Q*Q ≤ (u:ℝ)*(u:ℝ)*b := by exact_mod_cast hu
  have hL : (scaled Q l)^2 ≤ (a:ℝ)/b := by
    unfold scaled
    rw [div_pow]
    apply (div_le_div_iff₀ (by positivity : 0 < (Q:ℝ)^2) hbR).2
    nlinarith only [hlR]
  have hU : (a:ℝ)/b ≤ (scaled Q u)^2 := by
    unfold scaled
    rw [div_pow]
    apply (div_le_div_iff₀ hbR (by positivity : 0 < (Q:ℝ)^2)).2
    nlinarith only [huR]
  have hs := Real.sq_sqrt (show 0 ≤ (a:ℝ)/b by positivity)
  have hn := Real.sqrt_nonneg ((a:ℝ)/b)
  have hln : 0 ≤ scaled Q l := by unfold scaled; positivity
  have hun : 0 ≤ scaled Q u := by unfold scaled; positivity
  constructor
  · by_contra! hc
    have hp := mul_pos (sub_pos.mpr hc) (show 0 < scaled Q l+Real.sqrt ((a:ℝ)/b) by linarith)
    nlinarith only [hp, hs, hL]
  · by_contra! hc
    have hp := mul_pos (sub_pos.mpr hc) (show 0 < Real.sqrt ((a:ℝ)/b)+scaled Q u by linarith)
    nlinarith only [hp, hs, hU]

/-! Exact clipped-geometric first and second moments. For the variable
min(G,K), tail probabilities are r^i for 1 <= i <= K. These definitions
are the corresponding finite tail-sum moments. -/

def clippedMean (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => clippedMean r n + r^(n+1)

def clippedSecond (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => clippedSecond r n + (2*(n:ℝ)+1)*r^(n+1)

theorem clippedMean_nonneg (r : ℝ) (hr : 0 ≤ r) (K : ℕ) :
    0 ≤ clippedMean r K := by
  induction K with
  | zero => simp [clippedMean]
  | succ n ih =>
    exact add_nonneg ih (pow_nonneg hr _)

theorem clippedMean_closed (r : ℝ) (hr : r < 1) (K : ℕ) :
    clippedMean r K = r*(1-r^K)/(1-r) := by
  have hn : 1-r ≠ 0 := by linarith
  induction K with
  | zero => simp [clippedMean]
  | succ n ih =>
    rw [clippedMean, ih, pow_succ]
    field_simp [hn]
    ring

theorem clippedSecond_closed (r : ℝ) (hr : r < 1) (K : ℕ) :
    clippedSecond r K =
      r*((1+r)-((2*(K:ℝ)+1)-(2*(K:ℝ)-1)*r)*r^K)/(1-r)^2 := by
  have hn : 1-r ≠ 0 := by linarith
  induction K with
  | zero => simp [clippedSecond]
  | succ n ih =>
    rw [clippedSecond, ih, pow_succ]
    push_cast
    field_simp [hn] <;> ring

/-- Safe finite clipping, including K>=4096. A lower bound for the
finite mean must never be replaced by the infinite mean. -/
theorem clipped_moment_bounds (r l h : ℝ) (K : ℕ)
    (hr : 0 ≤ r) (hr1 : r < 1) (hl : l ≤ r^K) (hh : r^K ≤ h) :
    let mlo := max 0 (r*(1-h)/(1-r))
    let mhi := r*(1-l)/(1-r)
    let ehi := r*((1+r)-((2*(K:ℝ)+1)-(2*(K:ℝ)-1)*r)*l)/(1-r)^2
    mlo ≤ clippedMean r K ∧ clippedMean r K ≤ mhi ∧
      clippedSecond r K - (clippedMean r K)^2 ≤ ehi-mlo^2 := by
  dsimp
  have hpos : 0 < 1-r := by linarith
  have hm := clippedMean_nonneg r hr K
  have hml : r*(1-h)/(1-r) ≤ clippedMean r K := by
    rw [clippedMean_closed r hr1 K]
    apply div_le_div_of_nonneg_right _ hpos.le
    exact mul_le_mul_of_nonneg_left (by linarith only [hh]) hr
  have hmh : clippedMean r K ≤ r*(1-l)/(1-r) := by
    rw [clippedMean_closed r hr1 K]
    apply div_le_div_of_nonneg_right _ hpos.le
    exact mul_le_mul_of_nonneg_left (by linarith only [hl]) hr
  have hc : 0 ≤ (2*(K:ℝ)+1)-(2*(K:ℝ)-1)*r := by
    have he : (2*(K:ℝ)+1)-(2*(K:ℝ)-1)*r =
        2*(K:ℝ)*(1-r)+(1+r) := by ring
    rw [he]
    positivity
  have he : clippedSecond r K ≤
      r*((1+r)-((2*(K:ℝ)+1)-(2*(K:ℝ)-1)*r)*l)/(1-r)^2 := by
    rw [clippedSecond_closed r hr1 K]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hr
    linarith only [mul_le_mul_of_nonneg_left hl hc]
  have hmlo := max_le hm hml
  have hs := pow_le_pow_left₀ (le_max_left 0 (r*(1-h)/(1-r))) hmlo 2
  exact ⟨hmlo, hmh, by linarith only [he, hs]⟩

#print axioms expBounds_sound
#print axioms sqrtBounds_sound
#print axioms clipped_moment_bounds

end Swarm.BBFM7.DirectedExp
