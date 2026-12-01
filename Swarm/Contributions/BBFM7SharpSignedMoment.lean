import Swarm.Contributions.BBFM7AdaptivePhaseMoments

/-! A tunable rational quadratic majorant for the literal signed-phase
payoff, sharper than paying an additional midpoint/radius RMS error.
The actual adaptive lag comparison is inherited from verified #211. -/

namespace Swarm.BBFM7.SharpSignedMoment
open Swarm.BBFM7.AdaptivePhase

noncomputable section

def base (l u : ℝ) : ℝ := max (l^2) (u^2)

def intervalPay (l u z : ℝ) : ℝ := max (u^2) (signedPay l z)

theorem intervalPay_mono (l u : ℝ) : Monotone (intervalPay l u) := by
  intro x y hxy
  exact max_le_max le_rfl (signedPay_mono l hxy)

/-- The bound applies even if h varies with the path. It only needs the
pointwise endpoint interval and the nonnegative accumulated lag. -/
theorem intervalPay_dominates (l u h y z : ℝ)
    (hl : l ≤ h) (hu : h ≤ u) (hy : 0 ≤ y) (hyz : y ≤ z) :
    (h-y)^2 ≤ intervalPay l u z := by
  unfold intervalPay signedPay
  rw [max_eq_right (hy.trans hyz)]
  by_cases hh : 0 ≤ h-y
  · exact (pow_le_pow_left₀ hh (show h-y ≤ u by linarith) 2).trans (le_max_left _ _)
  · have hneg : 0 ≤ y-h := by linarith
    calc
      (h-y)^2 = (y-h)^2 := by ring
      _ ≤ (z-l)^2 := pow_le_pow_left₀ hneg (by linarith) 2
      _ ≤ max (u^2) (max (l^2) ((z-l)^2)) :=
        (le_max_right _ _).trans (le_max_right _ _)

private theorem quadratic_of_payment (l u z t C : ℝ)
    (hz : 0 ≤ z) (hC : 0 ≤ C)
    (hpay : z*(z-2*l) ≤ C*(z-t)^2) :
    intervalPay l u z ≤ base l u+C*(z-t)^2 := by
  have hnon := mul_nonneg hC (sq_nonneg (z-t))
  have hL : l^2 ≤ base l u := le_max_left _ _
  have hU : u^2 ≤ base l u := le_max_right _ _
  unfold intervalPay signedPay
  rw [max_eq_right hz]
  exact max_le (by linarith) (max_le (by linarith) (by nlinarith only [hpay,hL]))

/-- Completing the square gives a continuum of valid quadratic
majorants. The certificate checks only a rational scalar condition,
not positivity of an arbitrary polynomial on an unbounded interval. -/
theorem shifted_payment (l z t C : ℝ)
    (ht : 0 < t) (ht' : t < 2*l)
    (hC : l^2 ≤ C*t*(2*l-t)) :
    z*(z-2*l) ≤ C*(z-t)^2 := by
  let D := t*(2*l-t)
  have hD : 0 < D := mul_pos ht (sub_pos.mpr ht')
  have hbudget : l^2 ≤ C*D := by
    dsimp [D]
    nlinarith only [hC]
  have h1 := mul_le_mul_of_nonneg_right hbudget (sq_nonneg (z-t))
  have h2 : D*(z*(z-2*l)) ≤ l^2*(z-t)^2 := by
    dsimp [D]
    nlinarith only [sq_nonneg ((l-t)*z+l*t)]
  have h3 : D*(z*(z-2*l)) ≤ D*(C*(z-t)^2) := by
    calc
      _ ≤ l^2*(z-t)^2 := h2
      _ ≤ (C*D)*(z-t)^2 := h1
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 hD

theorem intervalPay_shifted (l u z t C : ℝ)
    (hz : 0 ≤ z) (ht : 0 < t) (ht' : t < 2*l) (hC0 : 0 ≤ C)
    (hC : l^2 ≤ C*t*(2*l-t)) :
    intervalPay l u z ≤ base l u+C*(z-t)^2 :=
  quadratic_of_payment l u z t C hz hC0 (shifted_payment l z t C ht ht' hC)

theorem intervalPay_zero_shift (l u z : ℝ) (hl : 0 ≤ l) (hz : 0 ≤ z) :
    intervalPay l u z ≤ base l u+z^2 := by
  have hpay : z*(z-2*l) ≤ (1:ℝ)*(z-0)^2 := by
    nlinarith only [mul_nonneg hz hl]
  simpa using quadratic_of_payment l u z 0 1 hz (by norm_num) hpay

theorem intervalPay_nonpos (l u z : ℝ) (hl : l ≤ 0) (hz : 0 ≤ z) :
    intervalPay l u z ≤ base l u-l^2+(z-l)^2 := by
  have hnon : 0 ≤ (z-l)^2-l^2 := by
    nlinarith only [sq_nonneg z,mul_nonpos_of_nonneg_of_nonpos hz hl]
  have hL : l^2 ≤ base l u := le_max_left _ _
  have hU : u^2 ≤ base l u := le_max_right _ _
  unfold intervalPay signedPay
  rw [max_eq_right hz]
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

/-- Uniform grid t=i*l/8, C=64/(i*(16-i)) for 1<=i<=15.
The rational comparisons can instead be checked without division by
multiplying the positive denominator. -/
theorem grid_majorant (l u z : ℝ) (i : ℕ) (hl : 0 < l)
    (hz : 0 ≤ z) (hi : 1 ≤ i) (hi' : i ≤ 15) :
    intervalPay l u z ≤ base l u+
      (64/((i:ℝ)*(16-(i:ℝ))))*(z-(i:ℝ)*l/8)^2 := by
  have hi0 : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hi16 : (i:ℝ) < 16 := by exact_mod_cast (show i < 16 by omega)
  have hD : 0 < (i:ℝ)*(16-(i:ℝ)) := mul_pos hi0 (sub_pos.mpr hi16)
  have ht : 0 < (i:ℝ)*l/8 := by positivity
  have ht' : (i:ℝ)*l/8 < 2*l := by
    nlinarith only [mul_pos (sub_pos.mpr hi16) hl]
  apply intervalPay_shifted l u z ((i:ℝ)*l/8) (64/((i:ℝ)*(16-(i:ℝ)))) hz ht ht' (by positivity)
  have hE : (64/((i:ℝ)*(16-(i:ℝ))))*((i:ℝ)*l/8)*(2*l-(i:ℝ)*l/8) = l^2 := by
    field_simp [ne_of_gt hD, ne_of_gt hi0, ne_of_gt (sub_pos.mpr hi16)] <;> ring
  exact hE.ge

theorem refLagPay_scale (ρ b : ℕ → ℝ) (K : ℕ → ℕ → ℕ)
    (F : ℝ → ℝ) (C : ℝ) (d m w : ℕ) (p x : ℝ) :
    refLagPay ρ b K (fun y => C*F y) d m w p x =
      C*refLagPay ρ b K F d m w p x := by
  induction d generalizing m w p x with
  | zero => rfl
  | succ d ih =>
    rw [refLagPay, refLagPay]
    simp only [ih, geoPay_scale]

/-- The reference quadratic expectation is exact, including the signed
cross term. No independence of the actual constrained lags is used. -/
theorem refLagPay_scaled_square (ρ b : ℕ → ℝ) (K : ℕ → ℕ → ℕ)
    (A t C : ℝ) (hC : 0 < C) (d m w : ℕ) (p x : ℝ) :
    refLagPay ρ b K (fun y => A+C*(y-t)^2) d m w p x =
      A+C*((x-t+lagCoeff b d w*p+refOffset ρ b K d m w)^2+
        refVariance ρ b K d m w) := by
  have he : (fun y : ℝ => A+C*(y-t)^2) = fun y => C*(A/C+(y-t)^2) := by
    funext y
    field_simp [ne_of_gt hC] <;> ring
  rw [he, refLagPay_scale, refLagPay_square]
  field_simp [ne_of_gt hC] <;> ring

/-- Actual source-path envelope, accepting outward upper lag coefficients
and any of the proved scalar majorants. This is an unnormalized bound. -/
theorem actual_interval_quad (r ρ b B : ℕ → ℝ) (K : ℕ → ℕ → ℕ)
    (hr : ∀ w, 0 ≤ r w) (hρ : ∀ w, 0 ≤ ρ w) (hρ' : ∀ w, ρ w ≤ 1)
    (hdom : ∀ w, r w ≤ ρ w ∨ ρ w = 1)
    (hb : ∀ w, 0 ≤ b w) (hB : ∀ w, b w ≤ B w)
    (hK : ∀ m w, m ≤ K m w)
    (d m lo a w : ℕ) (p x X l u A t C : ℝ)
    (ha : a ≤ m) (hlo : lo ≤ a)
    (hp : ((m-a : ℕ) : ℝ) ≤ p) (hx : 0 ≤ x) (hX : x ≤ X)
    (hC : 0 < C)
    (hquad : ∀ z : ℝ, 0 ≤ z → intervalPay l u z ≤ A+C*(z-t)^2) :
    actualLagPay r b (intervalPay l u) d m lo a w x ≤
      cutMass r d m lo a w *
        (A+C*((X-t+lagCoeff B d w*p+refOffset ρ B K d m w)^2+
          refVariance ρ B K d m w)) := by
  have hb' : ∀ w, 0 ≤ B w := fun w => (hb w).trans (hB w)
  have hp0 : 0 ≤ p := (Nat.cast_nonneg _).trans hp
  have hm := actualLagPay_weights_le r b B (intervalPay l u) hr hB
    (intervalPay_mono l u) d m lo a w x X hX
  have h1 := actual_lag_compare r ρ B K (intervalPay l u) hr hρ hρ' hdom hb' hK
    (intervalPay_mono l u) d m lo a w p X ha hlo hp
  have h2 := refLagPay_payoff_le ρ B K (intervalPay l u) (fun y => A+C*(y-t)^2)
    hρ hρ' hb' hquad d m w p X hp0 (hx.trans hX)
  rw [refLagPay_scaled_square ρ B K A t C hC] at h2
  exact hm.trans (h1.trans (mul_le_mul_of_nonneg_left h2
    (cutMass_nonneg r hr d m lo a w)))

/-- Direct application to the literal modulus-reweighted root, including
the full numerator lo=0. The interval bound may then be used for a
path-dependent offset by the pointwise intervalPay_dominates lemma. -/
theorem modulus_interval_grid (z : ℂ) (ρ b B : ℕ → ℝ) (K : ℕ → ℕ → ℕ)
    (hρ : ∀ w, 0 ≤ ρ w) (hρ' : ∀ w, ρ w ≤ 1)
    (hdom : ∀ w, Swarm.BBFM7.LiteralDyadicPaths.factorRatio
        (Swarm.BBFM7.LiteralDyadicPaths.complexA z)
        (Swarm.BBFM7.LiteralDyadicPaths.complexB z) w ≤ ρ w ∨ ρ w = 1)
    (hb : ∀ w, 0 ≤ b w) (hB : ∀ w, b w ≤ B w)
    (hK : ∀ m w, m ≤ K m w)
    (d m lo i : ℕ) (hlo : lo ≤ m) (l u : ℝ) (hl : 0 < l)
    (hi : 1 ≤ i) (hi' : i ≤ 15) :
    let r := Swarm.BBFM7.LiteralDyadicPaths.factorRatio
      (Swarm.BBFM7.LiteralDyadicPaths.complexA z)
      (Swarm.BBFM7.LiteralDyadicPaths.complexB z)
    actualLagPay r b (intervalPay l u) (d+1) m lo m 1 0 ≤
      cutMass r (d+1) m lo m 1 *
        (base l u+(64/((i:ℝ)*(16-(i:ℝ))))*
          ((0-(i:ℝ)*l/8+lagCoeff B (d+1) 1*0+refOffset ρ B K (d+1) m 1)^2+
            refVariance ρ B K (d+1) m 1)) := by
  dsimp only
  have hi0 : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hi16 : (i:ℝ) < 16 := by exact_mod_cast (show i < 16 by omega)
  exact actual_interval_quad _ ρ b B K
    (Swarm.BBFM7.LiteralDyadicPaths.complex_ratio_nonneg z) hρ hρ' hdom hb hB hK
    (d+1) m lo m 1 0 0 0 l u (base l u) ((i:ℝ)*l/8)
    (64/((i:ℝ)*(16-(i:ℝ)))) le_rfl hlo (by simp) le_rfl le_rfl
    (by positivity) (fun y hy => grid_majorant l u y i hl hy hi hi')

end

#print axioms intervalPay_dominates
#print axioms shifted_payment
#print axioms actual_interval_quad
#print axioms modulus_interval_grid

end Swarm.BBFM7.SharpSignedMoment
