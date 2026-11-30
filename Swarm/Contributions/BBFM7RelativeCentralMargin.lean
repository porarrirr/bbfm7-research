import Swarm.Contributions.BBFM7FilledJump
import BBFM.Binary.Results

open Polynomial Finset BinaryResearch Swarm.BBFM7.FilledJump

namespace Swarm.BBFM7.RelativeCentralMargin
noncomputable section

lemma eval_one_nonneg (P : ℤ[X]) (h : ∀ i, 0 ≤ P.coeff i) :
    0 ≤ P.eval 1 := by
  rw [Polynomial.eval_eq_sum]
  unfold Polynomial.sum
  exact sum_nonneg (fun i _ => mul_nonneg (h i) (by positivity))

/-- The actual block advances double their mass at X=1.
This bound has no dependence on the size of the last dyadic carry. -/
theorem block_mass_double (m j : ℕ) (hj : j < m) :
    2 * (sourceBlock m j).eval 1 ≤ (sourceBlock m (j+1)).eval 1 := by
  have h := eval_one_nonneg
    (sourceBlock m (j+1)-sourceBlock m j-2*X*coreBlock m j)
    (fun i => increment_minus_nonneg m j i hj)
  have he := congrArg (fun P : ℤ[X] => P.eval 1) (coreBlock_factor m j hj)
  norm_num [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow] at h he
  linarith only [h,he]

theorem prefix_mass (m j : ℕ) (hj : j≤m) :
    (∑ i ∈ range (j+1), (sourceBlock m i).eval 1) ≤
      2 * (sourceBlock m j).eval 1 := by
  induction j with
  | zero =>
    have h := eval_one_nonneg (sourceBlock m 0) (sourceBlock_nonneg m 0)
    simpa using (show (sourceBlock m 0).eval 1 ≤
      2*(sourceBlock m 0).eval 1 by linarith)
  | succ j ih =>
    rw [sum_range_succ]
    have h₁ := ih (by omega)
    have h₂ := block_mass_double m j (by omega)
    linarith only [h₁,h₂]

def mass (m : ℕ) : ℤ := (numB (2*m)).eval 1

/-- The entire source has at most twice the top block's mass, not
m+1 times that mass. This is an unconditional source-level bound. -/
theorem source_mass_le_twice_top (m : ℕ) :
    mass m ≤ 2*(4:ℤ)^m*mass (m/2) := by
  have ht : (sourceBlock m m).eval 1=(4:ℤ)^m*mass (m/2) := by
    rw [sourceBlock, tailFactor_self, one_mul, eval_mul, eval_pow,
      eval_add, eval_one, eval_X, eval_comp, eval_pow, eval_X, one_pow,
      numB_even_part m]
    simp only [mass]
    rw [pow_mul]
    norm_num
  have h := prefix_mass m m le_rfl
  rw [ht] at h
  rw [mass,numB_unrolled,eval_finsetSum]
  simpa only [mul_assoc] using h

/-- The interval of lower curvature indices contributed by a centered
uniform layer contains at least a quarter of its length in the inner band.
The bounds include either parity of the target coefficient. -/
theorem layer_overlap (w r v : ℤ) (hw : 0≤w) (hr : 1≤r)
    (hrw : r≤2*w) (hv₁ : -2*w≤v) (hv₂ : v≤2*w) :
    let a := (v+1-r)/2
    let b := (v+r)/2
    -2*w≤a ∧ b≤2*w ∧
      2*r+1≤4*(min b w-max a (-w)+1) := by
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  by_cases h₁ : (v+r)/2≤w
  · rw [min_eq_left h₁]
    by_cases h₂ : -w≤(v+1-r)/2
    · rw [max_eq_left h₂]; omega
    · rw [max_eq_right (le_of_not_ge h₂)]; omega
  · rw [min_eq_right (le_of_not_ge h₁)]
    by_cases h₂ : -w≤(v+1-r)/2
    · rw [max_eq_left h₂]; omega
    · rw [max_eq_right (le_of_not_ge h₂)]; omega

/-- The bad layers and the singleton layer consume at most two fifths
of the mask's total mass. The moment bound supplies bad*m≤24*total. -/
theorem good_mass (m total good bad single : ℤ) (hm : 64≤m)
    (ht : 0≤total) (he : total=good+bad+single)
    (hb : m*bad≤24*total) (hs : m*single≤total) :
    3*total≤5*good := by
  have hm0 : 0<m := by omega
  apply (mul_le_mul_left₀ hm0).mp
  have h := mul_nonneg (show 0≤2*m-125 by omega) ht
  nlinarith only [h,hb,hs,congrArg (fun z : ℤ => m*z) he]

/-- The curvature retained by all good layers pays the signed prefix,
with enough surplus for a fixed sixth-power relative margin. -/
theorem relative_transfer (K maskMass amp top lower source : ℤ)
    (hK : 1024≤K) (hM : 0≤maskMass)
    (hA : amp≤4*maskMass)
    (hTop : 20*top≥3*K*maskMass)
    (hSource : source≥top-4*amp)
    (hLower : lower=4*maskMass) :
    32*source≥lower*K := by
  have h₁ := mul_nonneg (show 0≤K-1024 by omega) hM
  nlinarith only [h₁,hTop,hA,hSource,congrArg (fun x : ℤ => x*K) hLower]

/-- Scalar induction step. The two factors 32 and 2 match the sixth
power exactly when the index is doubled. -/
theorem sixth_power_step (m h : ℕ) (K K' M M' W : ℤ)
    (hh : 2*h≤m) (hM : 0≤M) (hK : 0≤K) (hW : 0≤W)
    (hprev : M'≤(h:ℤ)^6*K')
    (hcurv : W*K'≤32*K) (hmass : M≤2*W*M') :
    M≤(m:ℤ)^6*K := by
  have hhZ : (2:ℤ)*h≤m := by omega
  have hp := pow_le_pow_left₀ (show (0:ℤ)≤2*(h:ℤ) by positivity) hhZ 6
  have hp' : 64*(h:ℤ)^6≤(m:ℤ)^6 := by
    rw [mul_pow] at hp
    norm_num at hp
    exact hp
  calc
    M ≤ 2*W*M' := hmass
    _ ≤ 2*W*((h:ℤ)^6*K') :=
      mul_le_mul_of_nonneg_left hprev (by positivity)
    _ = 2*(h:ℤ)^6*(W*K') := by ring
    _ ≤ 2*(h:ℤ)^6*(32*K) :=
      mul_le_mul_of_nonneg_left hcurv (by positivity)
    _ = (64*(h:ℤ)^6)*K := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp' hK

end
end Swarm.BBFM7.RelativeCentralMargin

#print axioms Swarm.BBFM7.RelativeCentralMargin.block_mass_double
#print axioms Swarm.BBFM7.RelativeCentralMargin.source_mass_le_twice_top
#print axioms Swarm.BBFM7.RelativeCentralMargin.layer_overlap
#print axioms Swarm.BBFM7.RelativeCentralMargin.sixth_power_step
