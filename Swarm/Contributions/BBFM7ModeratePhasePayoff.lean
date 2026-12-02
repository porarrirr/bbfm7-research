import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace Swarm.BBFM7.ModeratePhasePayoff
noncomputable section

/-- Discard favorable phase displacement before taking a square. -/
theorem signed_loss_bound (S D T B t : ℝ)
    (hD0 : 0 ≤ D) (_hB : 0 ≤ B) (hT : 0 ≤ T) (hTB : T ≤ B) (ht : 0 ≤ t) :
    t^2*max 0 (D*(D-2*S))/2+t*max 0 (D-S)*T+T^2/2 ≤
      t^2*(max 0 (D-S))^2/2+t*max 0 (D-S)*B+B^2/2 := by
  have hF : 0 ≤ max 0 (D-S) := le_max_left _ _
  have hD : max 0 (D*(D-2*S)) ≤ (max 0 (D-S))^2 := by
    by_cases h : 0 ≤ D-S
    · rw [max_eq_right h]
      exact max_le (sq_nonneg _) (by nlinarith only [sq_nonneg S])
    · have h' : D-S ≤ 0 := le_of_not_ge h
      rw [max_eq_left h']
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0)]
      apply max_le le_rfl
      exact mul_nonpos_of_nonneg_of_nonpos hD0 (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hD (show 0 ≤ t^2/2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hTB (mul_nonneg ht hF)
  have h3 := pow_le_pow_left₀ hT hTB 2
  nlinarith only [h1,h2,h3]

/-- The expectation operator needs only linearity, preservation of
constants, and monotonicity on its support. No independence is involved. -/
theorem expected_loss {α : Type} (E : (α → ℝ) → ℝ) (P : α → Prop)
    (hmono : ∀ f g, (∀ x, P x → f x ≤ g x) → E f ≤ E g)
    (hadd : ∀ f g, E (fun x => f x+g x) = E f+E g)
    (hscale : ∀ c : ℝ, ∀ f, E (fun x => c*f x) = c*E f)
    (hconst : ∀ c : ℝ, E (fun _ => c) = c)
    (D T : α → ℝ) (S B t m q p : ℝ)
    (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hD : ∀ x, P x → 0 ≤ D x)
    (hT : ∀ x, P x → 0 ≤ T x ∧ T x ≤ B)
    (hQ : E (fun x => (max 0 (D x-S))^2) ≤ m*q)
    (hP : E (fun x => max 0 (D x-S)) ≤ Real.sqrt m*p) :
    E (fun x => t^2*max 0 (D x*(D x-2*S))/2+
      t*max 0 (D x-S)*T x+(T x)^2/2) ≤
        m*q*t^2/2+Real.sqrt m*p*B*t+B^2/2 := by
  let F := fun x => max 0 (D x-S)
  have hpoint := hmono (fun x => t^2*max 0 (D x*(D x-2*S))/2+
      t*max 0 (D x-S)*T x+(T x)^2/2)
    (fun x => (t^2/2)*(F x)^2+(t*B)*F x+B^2/2)
    (fun x hx => by
      have hh := signed_loss_bound S (D x) (T x) B t (hD x hx) hB
        (hT x hx).1 (hT x hx).2 ht
      dsimp [F]
      nlinarith only [hh])
  have he : E (fun x => (t^2/2)*(F x)^2+(t*B)*F x+B^2/2) =
      (t^2/2)*E (fun x => (F x)^2)+(t*B)*E F+B^2/2 := by
    rw [hadd,hadd,hscale,hscale,hconst]
  rw [he] at hpoint
  have h1 := mul_le_mul_of_nonneg_left hQ (show 0 ≤ t^2/2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hP (mul_nonneg ht hB)
  dsimp [F] at hpoint
  nlinarith only [hpoint,h1,h2]

/-- Exact normalized ledger coefficients, with no upper cutoff on m. -/
theorem normalized_loss (m M r V vl q p J t : ℝ)
    (hm : 0 < m) (hM : 0 < M) (hMm : M ≤ m) (hr : 0 < r)
    (hrm : r ≤ Real.sqrt m) (hvl : 0 < vl) (hV : m*vl ≤ V)
    (hq : 0 ≤ q) (hp : 0 ≤ p) (hJ : 0 ≤ J) :
    m*q*t^2/2 + Real.sqrt m*p*(m*J/6)*t^4 + (m*J)^2*t^6/72 ≤
      q/(2*vl)*(Real.sqrt V*t)^2 +
      p*J/(6*r*vl^2)*(Real.sqrt V*t)^4 +
      J^2/(72*M*vl^3)*(Real.sqrt V*t)^6 := by
  have hV0 : 0 < V := (mul_pos hm hvl).trans_le hV
  have hs : (Real.sqrt V*t)^2 = V*t^2 := by
    rw [mul_pow, Real.sq_sqrt hV0.le]
  have hs4 : (Real.sqrt V*t)^4 = V^2*t^4 := by
    calc
      _ = ((Real.sqrt V*t)^2)^2 := by ring
      _ = _ := by rw [hs]; ring
  have hs6 : (Real.sqrt V*t)^6 = V^3*t^6 := by
    calc
      _ = ((Real.sqrt V*t)^2)^3 := by ring
      _ = _ := by rw [hs]; ring
  rw [hs,hs4,hs6]
  have h1 : m ≤ V/vl := (le_div_iff₀ hvl).2 hV
  have h2 : Real.sqrt m*m ≤ V^2/(r*vl^2) := by
    apply (le_div_iff₀ (by positivity : 0 < r*vl^2)).2
    have hroot := mul_le_mul_of_nonneg_right hrm (Real.sqrt_nonneg m)
    rw [← pow_two, Real.sq_sqrt hm.le] at hroot
    have hh := mul_le_mul_of_nonneg_right hroot (show 0 ≤ m*vl^2 by positivity)
    have hpow := pow_le_pow_left₀ (show 0 ≤ m*vl by positivity) hV 2
    calc
      _ = (r*Real.sqrt m)*(m*vl^2) := by ring
      _ ≤ m*(m*vl^2) := hh
      _ = (m*vl)^2 := by ring
      _ ≤ _ := hpow
  have h3 : m^2 ≤ V^3/(M*vl^3) := by
    apply (le_div_iff₀ (by positivity : 0 < M*vl^3)).2
    have hh := mul_le_mul_of_nonneg_right hMm (show 0 ≤ m^2*vl^3 by positivity)
    have hpow := pow_le_pow_left₀ (show 0 ≤ m*vl by positivity) hV 3
    calc
      _ = M*(m^2*vl^3) := by ring
      _ ≤ m*(m^2*vl^3) := hh
      _ = (m*vl)^3 := by ring
      _ ≤ _ := hpow
  have hA := mul_le_mul_of_nonneg_right h1 (show 0 ≤ q*t^2/2 by positivity)
  have hB := mul_le_mul_of_nonneg_right h2 (show 0 ≤ p*J*t^4/6 by positivity)
  have hC := mul_le_mul_of_nonneg_right h3 (show 0 ≤ J^2*t^6/72 by positivity)
  have eA : (V/vl)*(q*t^2/2) = q/(2*vl)*(V*t^2) := by ring
  have eB : (V^2/(r*vl^2))*(p*J*t^4/6) = p*J/(6*r*vl^2)*(V^2*t^4) := by ring
  have eC : (V^3/(M*vl^3))*(J^2*t^6/72) = J^2/(72*M*vl^3)*(V^3*t^6) := by ring
  rw [eA] at hA
  rw [eB] at hB
  rw [eC] at hC
  nlinarith only [hA,hB,hC]

/-- The pole factor is nonnegative on the low arc. -/
theorem pole_arc (z t : ℝ) (hz : 0 ≤ z) (hz1 : z < 1)
    (ht : 0 ≤ t) (hta : t ≤ 1-z) :
    0 ≤ 2*z^2/(1-z^2)^2*t^2 ∧ 2*z^2/(1-z^2)^2*t^2 ≤ 1/2 := by
  have hden : 0 < 1-z^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hz1) (show 0 < 1+z by linarith)]
  refine ⟨by positivity, ?_⟩
  have ht2 := pow_le_pow_left₀ ht hta 2
  have hprod := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ 2*z^2/(1-z^2)^2 by positivity)
  have he : 2*z^2/(1-z^2)^2*(1-z)^2 = 2*z^2/(1+z)^2 := by
    have hn : 1-z ≠ 0 := by linarith
    have hp : 1+z ≠ 0 := by linarith
    field_simp [ne_of_gt hden,hn,hp]
    ring
  rw [he] at hprod
  apply hprod.trans
  apply (div_le_iff₀ (show 0 < (1+z)^2 by positivity)).2
  nlinarith only [mul_nonneg (show 0 ≤ 1-z by linarith) (show 0 ≤ 1+3*z by linarith)]

/-- Use exact positive factors rather than multiplying signed lower
envelopes for amplitude and reference cosine. -/
theorem reference_product (A V K E S t : ℝ) (hK : 0 ≤ K)
    (hE : 0 ≤ E*t^2) (hE1 : E*t^2 ≤ 1)
    (hcos : 0 ≤ Real.cos (S*t))
    (hA : Real.exp (-(V*t^2/2+K)) ≤ A) :
    Real.exp (-(V*t^2/2))*(1-S^2*t^2/2-E*t^2-K) ≤
      A*(1-E*t^2)*Real.cos (S*t) := by
  let a := Real.exp (-K)
  let b := 1-E*t^2
  let c := Real.cos (S*t)
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hK)
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hlin : 1-K ≤ a := by
    dsimp [a]; linarith only [Real.add_one_le_exp (-K)]
  have hcos' : 1-S^2*t^2/2 ≤ c := by
    dsimp [c]; nlinarith only [Real.one_sub_sq_div_two_le_cos (x := S*t)]
  have hab1 : a*b ≤ 1 := by
    calc
      _ ≤ 1*b := mul_le_mul_of_nonneg_right ha1 hb
      _ ≤ 1 := by simpa using hb1
  have hprod : 1-S^2*t^2/2-E*t^2-K ≤ a*b*c := by
    have h1 := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)
    have h2 := mul_nonneg (sub_nonneg.mpr hab1) (sub_nonneg.mpr hc1)
    dsimp [b] at h1 h2
    nlinarith only [h1,h2,hlin,hcos']
  have hg : 0 ≤ Real.exp (-(V*t^2/2)) := (Real.exp_pos _).le
  have hh := mul_le_mul_of_nonneg_left hprod hg
  rw [neg_add,Real.exp_add] at hA
  have hA' := mul_le_mul_of_nonneg_right hA (mul_nonneg hb hcos)
  change Real.exp (-(V*t^2/2))*(1-S^2*t^2/2-E*t^2-K) ≤ A*b*c
  calc
    _ ≤ Real.exp (-(V*t^2/2))*(a*b*c) := hh
    _ = (Real.exp (-(V*t^2/2))*a)*(b*c) := by ring
    _ ≤ A*(b*c) := hA'
    _ = _ := by ring

/-- Positivity of the exact cubic cost, including at zero frequency. -/
theorem logistic_cost_nonneg (x t : ℝ) (hx : 0 ≤ x) (hx1 : x < 1)
    (ht : 0 ≤ t) :
    let p := x/(1+x)
    let v := p*(1-p)
    0 ≤ v*(1-2*p)*t^3/(6*(1-v*min 4 (t^2))) := by
  let p := x/(1+x)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p < 1/2 := by
    dsimp [p]
    apply (div_lt_iff₀ (show 0 < 1+x by linarith)).2
    linarith
  let v := p*(1-p)
  have hv : 0 ≤ v := by dsimp [v]; exact mul_nonneg hp (by linarith)
  have hm := mul_le_mul_of_nonneg_left (min_le_left (4:ℝ) (t^2)) hv
  have hs : 0 < (1-2*p)^2 := pow_pos (by linarith) _
  have hd : 0 < 1-v*min 4 (t^2) := by
    dsimp [v] at hm ⊢
    nlinarith only [hm,hs]
  exact div_nonneg (mul_nonneg (mul_nonneg hv (by linarith)) (pow_nonneg ht _)) (by positivity)

theorem tilt_lt_one (z : ℝ) (i : ℕ) (hz : 0 ≤ z) (hz1 : z < 1) :
    z^(2^i:ℕ) < 1 := by
  exact pow_lt_one₀ hz hz1 (by positivity)

end
#print axioms logistic_cost_nonneg
#print axioms tilt_lt_one
#print axioms signed_loss_bound
#print axioms expected_loss
#print axioms normalized_loss
#print axioms pole_arc
#print axioms reference_product
end Swarm.BBFM7.ModeratePhasePayoff
