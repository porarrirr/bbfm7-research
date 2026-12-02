import Swarm.Contributions.BBFM7ParityShortMask

/-! Explicit telescoping bounds for the spaced linear-factor profiles.
This supplies the ratio hypothesis of parity_suppression with no unknown
property of the input equality polynomial. -/

namespace Swarm.BBFM7.ParityShortMask

def offsets : ℕ → List ℝ
  | 0 => []
  | p+1 => (2*(p:ℝ)) :: offsets p

def rise (p : ℕ) (x : ℝ) : ℝ := base (offsets p) x

lemma offsets_nonneg (p : ℕ) : ∀ a ∈ offsets p, 0 ≤ a := by
  induction p with
  | zero => simp [offsets]
  | succ p ih =>
    intro a ha
    simp only [offsets,List.mem_cons] at ha
    rcases ha with he | ht
    · rw [he]
      positivity
    · exact ih a ht

lemma rise_pos (p : ℕ) (x : ℝ) (hx : 0 < x) : 0 < rise p x :=
  base_pos _ (offsets_nonneg p) x hx

lemma rise_step (p : ℕ) (x : ℝ) :
    rise (p+1) x = (x+2*(p:ℝ))*rise p x := rfl

/-- R(x)^2 <= (x+2p-1)/(x-1), written without division. -/
theorem rise_ratio_squared (p : ℕ) (x : ℝ) (hx : 1 < x) :
    (x-1)*(rise p (x+1))^2 ≤ (x+2*(p:ℝ)-1)*(rise p x)^2 := by
  induction p with
  | zero => simp [rise,offsets,base]
  | succ p ih =>
    let z : ℝ := x+2*(p:ℝ)
    have hz : 0 ≤ z+1 := by
      dsimp [z]
      linarith [show 0 ≤ (p:ℝ) by positivity]
    have h₁ := mul_le_mul_of_nonneg_right ih (sq_nonneg (z+1))
    have h₂ : (z-1)*(z+1)^2 ≤ (z+1)*z^2 := by
      nlinarith only [hz]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (rise p x))
    rw [rise_step,rise_step,Nat.cast_succ]
    dsimp [z] at h₁ h₃
    nlinarith only [h₁,h₃]

/-- R(x) <= (x+p)/x: the spacing two factors are no larger
than the corresponding spacing one factors in the telescoping product. -/
theorem rise_ratio_linear (p : ℕ) (x : ℝ) (hx : 0 < x) :
    x*rise p (x+1) ≤ (x+(p:ℝ))*rise p x := by
  induction p with
  | zero => simp [rise,offsets,base]
  | succ p ih =>
    have hp : 0 ≤ (p:ℝ) := by positivity
    have h₁ := mul_le_mul_of_nonneg_right ih
      (show 0 ≤ x+1+2*(p:ℝ) by linarith)
    have h₂ : (x+(p:ℝ))*(x+1+2*(p:ℝ)) ≤
        (x+(p:ℝ)+1)*(x+2*(p:ℝ)) := by nlinarith only [hp]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (rise_pos p x hx).le
    rw [rise_step,rise_step,Nat.cast_succ]
    nlinarith only [h₁,h₃]

/-- The first-order ratio on the entire half-line x>=2 is
bounded by any s>=1 with s^2>=2p+1. -/
theorem rise_ratio_sqrt (p : ℕ) (x s : ℝ) (hx : 2 ≤ x)
    (hs : 1 ≤ s) (hsq : 2*(p:ℝ)+1 ≤ s^2) :
    rise p (x+1) ≤ s*rise p x := by
  have hp : 0 ≤ (p:ℝ) := by positivity
  have hx' : 1 < x := by linarith
  have h₁ := rise_ratio_squared p x hx'
  have h₂ : x+2*(p:ℝ)-1 ≤ (x-1)*(2*(p:ℝ)+1) := by
    nlinarith only [mul_nonneg hp (show 0 ≤ x-2 by linarith)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (rise p x))
  have h₄ : (x-1)*(rise p (x+1))^2 ≤
      (x-1)*((2*(p:ℝ)+1)*(rise p x)^2) := by nlinarith only [h₁,h₃]
  have h₅ := le_of_mul_le_mul_left h₄ (show 0 < x-1 by linarith)
  have h₆ := mul_le_mul_of_nonneg_right hsq (sq_nonneg (rise p x))
  have hp₁ := rise_pos p x (by linarith)
  have hp₂ := rise_pos p (x+1) (by linarith)
  by_contra! hbad
  have hbad' := mul_pos (sub_pos.mpr hbad)
    (add_pos hp₂ (mul_pos (show 0 < s by linarith) hp₁))
  nlinarith only [h₅,h₆,hbad']

/-- Move the linear bound to any fixed left endpoint, so all
higher differences can use exactly the same theta. -/
theorem rise_ratio_from (p : ℕ) (x₀ x : ℝ) (hx₀ : 0 < x₀)
    (hx : x₀ ≤ x) :
    x₀*rise p (x+1) ≤ (x₀+(p:ℝ))*rise p x := by
  have hp : 0 ≤ (p:ℝ) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (rise_ratio_linear p x (by linarith)) hx₀.le
  have h₂ : x₀*(x+(p:ℝ)) ≤ x*(x₀+(p:ℝ)) := by
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr hx)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (rise_pos p x (by linarith)).le
  have h₄ : x*(x₀*rise p (x+1)) ≤ x*((x₀+(p:ℝ))*rise p x) := by
    nlinarith only [h₁,h₃]
  exact le_of_mul_le_mul_left h₄ (by linarith)

/-- Fully specified parity suppression for every spaced equality profile,
using the explicit local error p/(2*x₀+p). -/
theorem explicit_local_suppression (p r : ℕ) (x₀ x : ℝ)
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) :
    0 ≤ deltaN r (rise p) x ∧
      deltaN r (rise p) x ≤ ((p:ℝ)/(2*x₀+(p:ℝ)))^r*plusN r (rise p) x := by
  let θ : ℝ := (p:ℝ)/(2*x₀+(p:ℝ))
  have hp : 0 ≤ (p:ℝ) := by positivity
  have hden : 0 < 2*x₀+(p:ℝ) := by positivity
  have hθ : 0 ≤ θ := div_nonneg hp hden.le
  have hθ' : θ ≤ 1 := by
    dsimp [θ]
    exact (div_le_iff₀ hden).mpr (by linarith)
  have hθeq : θ*(2*x₀+(p:ℝ))=(p:ℝ) := by
    dsimp [θ]
    field_simp [ne_of_gt hden]
  apply parity_suppression (offsets p) (rise p) (cone_base (offsets p))
    (offsets_nonneg p) x₀ θ hx₀ hθ hθ' _ r x hx
  intro z hz
  change (1-θ)*rise p (z+1) ≤ (1+θ)*rise p z
  have h₁ := rise_ratio_from p x₀ z hx₀ hz
  have h₂ : (2*x₀+(p:ℝ))*(1-θ)=2*x₀ := by nlinarith only [hθeq]
  have h₃ : (2*x₀+(p:ℝ))*(1+θ)=2*(x₀+(p:ℝ)) := by nlinarith only [hθeq]
  have h₄ : (2*x₀+(p:ℝ))*((1-θ)*rise p (z+1)) ≤
      (2*x₀+(p:ℝ))*((1+θ)*rise p z) := by
    calc
      _ = ((2*x₀+(p:ℝ))*(1-θ))*rise p (z+1) := by ring
      _ = 2*x₀*rise p (z+1) := by rw [h₂]
      _ ≤ 2*(x₀+(p:ℝ))*rise p z := by nlinarith only [h₁]
      _ = ((2*x₀+(p:ℝ))*(1+θ))*rise p z := by rw [h₃]
      _ = _ := by ring
  exact le_of_mul_le_mul_left h₄ hden

/-- Uniform square-root-scale suppression, independent of the evaluation
position on x>=2. This is the second, independent explicit estimate. -/
theorem explicit_sqrt_suppression (p r : ℕ) (x s : ℝ)
    (hx : 2 ≤ x) (hs : 1 ≤ s) (hsq : 2*(p:ℝ)+1 ≤ s^2) :
    0 ≤ deltaN r (rise p) x ∧
      deltaN r (rise p) x ≤ (1-1/s)^r*plusN r (rise p) x := by
  let θ : ℝ := 1-1/s
  have hs' : 0 < s := by linarith
  have ht : 1/s ≤ 1 := (div_le_iff₀ hs').mpr (by linarith)
  have ht' : 0 ≤ 1/s := by positivity
  have hθ : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ' : θ ≤ 1 := by dsimp [θ]; linarith
  apply parity_suppression (offsets p) (rise p) (cone_base (offsets p))
    (offsets_nonneg p) 2 θ (by norm_num) hθ hθ' _ r x hx
  intro z hz
  change (1-θ)*rise p (z+1) ≤ (1+θ)*rise p z
  have h := rise_ratio_sqrt p z s hz hs hsq
  have h₁ : (1/s)*rise p (z+1) ≤ rise p z := by
    have hh := mul_le_mul_of_nonneg_left h ht'
    have he : (1/s)*(s*rise p z)=rise p z := by field_simp [ne_of_gt hs']
    rwa [he] at hh
  have h₂ : rise p z ≤ (1+θ)*rise p z := by
    have hn := mul_nonneg hθ (rise_pos p z (by linarith)).le
    nlinarith only [hn]
  have h₃ : 1-θ=1/s := by dsimp [θ]; ring
  rw [h₃]
  exact h₁.trans h₂

#print axioms rise_ratio_squared
#print axioms explicit_local_suppression
#print axioms explicit_sqrt_suppression

end Swarm.BBFM7.ParityShortMask
