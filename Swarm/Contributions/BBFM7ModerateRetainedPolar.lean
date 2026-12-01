import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Retained-row coefficient transport and signed lattice envelope.
The bounds are pointwise on every supported lag path. -/
namespace Swarm.BBFM7.ModerateRetainedPolar
noncomputable section

def v (p : ℝ) : ℝ := p*(1-p)
def den (V t : ℝ) : ℝ := 1-V*min 4 (t^2)
def quartic (p t : ℝ) : ℝ := (v p)^2/den (v p) t
def cubic (p t : ℝ) : ℝ := v p*(1-2*p)/den (v p) t

theorem variance_mono_half {p P : ℝ} (hp : p ≤ P) (hP : P ≤ 1/2) :
    v p ≤ v P := by
  unfold v
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 1-P-p by linarith)]

theorem variance_nonneg {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1/2) : 0 ≤ v p :=
  mul_nonneg hp (by linarith)

theorem den_antitone {u V t A : ℝ} (hu : 0 ≤ u) (hUV : u ≤ V)
    (ht : 0 ≤ t) (hA : t ≤ A) : den V A ≤ den u t := by
  have hsq : t^2 ≤ A^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ A+t by linarith)]
  have hm : min (4:ℝ) (t^2) ≤ min 4 (A^2) := min_le_min le_rfl hsq
  have h := mul_le_mul hUV hm (le_min (by norm_num) (sq_nonneg t)) (hu.trans hUV)
  unfold den
  linarith only [h]

/-- Directional transport of both polar cost denominators. -/
theorem cost_transport (p L P V t A : ℝ)
    (hL : 0 ≤ L) (hLp : L ≤ p) (hpP : p ≤ P) (hP : P ≤ 1/2)
    (hV : v P ≤ V) (ht : 0 ≤ t) (hA : t ≤ A)
    (hden : 0 < den V A) :
    0 ≤ quartic p t ∧ quartic p t ≤ V^2/den V A ∧
    0 ≤ cubic p t ∧ cubic p t ≤ V*(1-2*L)/den V A := by
  have hp := hL.trans hLp
  have hv0 := variance_nonneg hp (hpP.trans hP)
  have hv := (variance_mono_half hpP hP).trans hV
  have hV0 := hv0.trans hv
  have hd := den_antitone hv0 hv ht hA
  have hd0 := hden.trans_le hd
  have hc0 : 0 ≤ v p*(1-2*p) := mul_nonneg hv0 (by linarith)
  have hc : v p*(1-2*p) ≤ V*(1-2*L) :=
    mul_le_mul hv (by linarith) (by linarith) hV0
  have hq : (v p)^2 ≤ V^2 := pow_le_pow_left₀ hv0 hv 2
  refine ⟨div_nonneg (sq_nonneg _) hd0.le, ?_, div_nonneg hc0 hd0.le, ?_⟩
  · unfold quartic
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hden hd).trans
      (div_le_div_of_nonneg_right hq hden.le)
  · unfold cubic
    exact (div_le_div_of_nonneg_left hc0 hden hd).trans
      (div_le_div_of_nonneg_right hc hden.le)

/-- Exact worst group cost on the actual supported interval 0 ≤ l ≤ n.
No averaging or independent path distribution enters this inequality. -/
theorem cubic_group_bound (n l w theta A B : ℝ)
    (hl : 0 ≤ l) (hln : l ≤ n) (hw : 0 ≤ w) (ht : 0 ≤ theta) :
    2*(n-l)*A*(w*theta)^3/6 + l*B*(2*w*theta)^3/6 ≤
      n*max (2*A) (8*B)*(w*theta)^3/6 := by
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (2*A) (8*B))
    (sub_nonneg.mpr hln)
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (2*A) (8*B)) hl
  have h3 : (n-l)*(2*A)+l*(8*B) ≤ n*max (2*A) (8*B) := by
    linarith only [h1,h2]
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (w*theta)^3/6 by positivity)
  linarith only [show 2*(n-l)*A*(w*theta)^3/6+l*B*(2*w*theta)^3/6 =
      ((n-l)*(2*A)+l*(8*B))*((w*theta)^3/6) by ring,
      show n*max (2*A) (8*B)*(w*theta)^3/6 =
        (n*max (2*A) (8*B))*((w*theta)^3/6) by ring,h4]

theorem capacity_normalization (m n w theta Q J : ℝ)
    (hw : 0 ≤ w) (ht : 0 ≤ theta) (hQ : 0 ≤ Q) (hJ : 0 ≤ J)
    (hcap : w*n ≤ m) :
    n*Q*(w*theta)^4 ≤ m*(w^3*Q)*theta^4 ∧
    n*J*(w*theta)^3/6 ≤ m*(w^2*J)*theta^3/6 := by
  constructor
  · have h := mul_le_mul_of_nonneg_right hcap
      (show 0 ≤ w^3*Q*theta^4 by positivity)
    nlinarith only [h]
  · have h := mul_le_mul_of_nonneg_right hcap
      (show 0 ≤ w^2*J*theta^3/6 by positivity)
    nlinarith only [h]

/-- The pole payment stays below one half on the actual low arc.
This is needed before replacing a nonnegative reference amplitude
by a lower bound: the remaining factor cannot reverse the inequality. -/
theorem pole_payment_le_half (z theta : ℝ) (hz : 0 ≤ z)
    (hz1 : z < 1) (ht : 0 ≤ theta) (hcut : theta ≤ 1-z) :
    2*z^2/(1-z^2)^2*theta^2 ≤ 1/2 := by
  have hA : 0 < 1-z^2 := by nlinarith [mul_pos (show 0 < 1-z by linarith) (show 0 < 1+z by linarith)]
  have htheta : theta^2 ≤ (1-z)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hcut) (show 0 ≤ 1-z+theta by linarith)]
  have h1 : 2*z^2*theta^2 ≤ 2*z^2*(1-z)^2 :=
    mul_le_mul_of_nonneg_left htheta (by positivity)
  have h2 : 4*z^2 ≤ (1+z)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-z by linarith) (show 0 ≤ 1+3*z by linarith)]
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (1-z))
  have h4 : 2*z^2*theta^2 ≤ (1-z^2)^2/2 := by
    nlinarith only [h1,h3]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (sq_pos_of_pos hA)).2
  linarith only [h4]

/-- The reference deficit is charged before applying the lattice
weight. The signed source P and its polynomial lower bracket are
not assumed nonnegative. -/
theorem lattice_weighted_lower (theta S C Q G R L P E : ℝ)
    (hG : 0 ≤ G) (hR : G*Real.exp (-Q) ≤ R)
    (hQ : 0 ≤ Q) (hC : 0 ≤ C*theta^2) (hC1 : C*theta^2 ≤ 1)
    (hcos : 0 ≤ Real.cos (S*theta))
    (hL0 : 0 ≤ L) (hL1 : L ≤ theta^2)
    (hL2 : theta^2-theta^4/12 ≤ L)
    (hE : 0 ≤ E)
    (hP : R*(1-C*theta^2)*Real.cos (S*theta)-E ≤ P) :
    G*(theta^2-(S*theta)^2*theta^2/2-C*theta^4-Q*theta^2-theta^4/12)
        -theta^2*E ≤ L*P := by
  have hB0 : 0 ≤ 1-C*theta^2 := by linarith
  have hB1 : 1-C*theta^2 ≤ 1 := by linarith
  have he0 : 0 ≤ Real.exp (-Q) := (Real.exp_pos _).le
  have he1 : Real.exp (-Q) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have he2 : 1-Q ≤ Real.exp (-Q) := by linarith [Real.add_one_le_exp (-Q)]
  have hcos1 := Real.cos_le_one (S*theta)
  have hcos2 : 1-(S*theta)^2/2 ≤ Real.cos (S*theta) :=
    Real.one_sub_sq_div_two_le_cos
  let b := (1-C*theta^2)*Real.cos (S*theta)
  have hb0 : 0 ≤ b := mul_nonneg hB0 hcos
  have hb1 : b ≤ 1 := (mul_le_mul hB1 hcos1 hcos (by norm_num)).trans_eq (by ring)
  have hb2 : 1-C*theta^2-(S*theta)^2/2 ≤ b := by
    dsimp [b]
    nlinarith only [mul_nonneg hC (show 0 ≤ 1-Real.cos (S*theta) by linarith),hcos2]
  let F := Real.exp (-Q)*b
  have hF0 : 0 ≤ F := mul_nonneg he0 hb0
  have hF1 : F ≤ 1 := (mul_le_mul he1 hb1 hb0 (by norm_num)).trans_eq (by ring)
  have hF2 : 1-Q-C*theta^2-(S*theta)^2/2 ≤ F := by
    dsimp [F]
    nlinarith only [mul_nonneg (show 0 ≤ 1-Real.exp (-Q) by linarith)
        (show 0 ≤ 1-b by linarith),hb2,he2]
  have hLF : theta^2*(1-Q-C*theta^2-(S*theta)^2/2)-theta^4/12 ≤ L*F := by
    have h1 := mul_le_mul_of_nonneg_left hF2 (sq_nonneg theta)
    have h2 := mul_le_mul_of_nonneg_right (show theta^2-L ≤ theta^4/12 by linarith) hF0
    have h3 := mul_le_mul_of_nonneg_left hF1 (show 0 ≤ theta^4/12 by positivity)
    linarith only [h1,h2,h3,show theta^2*F-(theta^2-L)*F=L*F by ring]
  have hmain := mul_le_mul_of_nonneg_left hLF hG
  have hR' := mul_le_mul_of_nonneg_right hR hb0
  have hR'' := mul_le_mul_of_nonneg_left hR' hL0
  have herr := mul_le_mul_of_nonneg_right hL1 hE
  have hcalc : G*(theta^2*(1-Q-C*theta^2-(S*theta)^2/2)-theta^4/12) ≤
      L*(R*b) := by
    calc
      _ ≤ G*(L*F) := hmain
      _ = L*(G*Real.exp (-Q)*b) := by dsimp [F]; ring
      _ ≤ L*(R*b) := hR''
  have hP' : R*b-E ≤ P := by simpa only [b, mul_assoc] using hP
  have hLP := mul_le_mul_of_nonneg_left hP' hL0
  nlinarith only [hcalc,hLP,herr,show
    G*(theta^2-(S*theta)^2*theta^2/2-C*theta^4-Q*theta^2-theta^4/12) =
      G*(theta^2*(1-Q-C*theta^2-(S*theta)^2/2)-theta^4/12) by ring]

#print axioms cost_transport
#print axioms cubic_group_bound
#print axioms capacity_normalization
#print axioms pole_payment_le_half
#print axioms lattice_weighted_lower
end
end Swarm.BBFM7.ModerateRetainedPolar
