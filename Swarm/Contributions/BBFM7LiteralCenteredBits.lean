import Swarm.Contributions.BBFM7CenteredPathRotation

namespace Swarm.BBFM7.SourcePathKernel.JointFourier
noncomputable section

def rawBits : ℕ → ℕ → ℝ → ℝ → (ℕ → ℕ) → List (ℝ × ℝ)
  | 0, _, _, _, _ => []
  | d+1, m, z, w, l =>
    List.replicate (2*(m-l 0)) (z/(1+z),w) ++
    List.replicate (m-(m-l 0)) (z^2/(1+z^2),2*w) ++
    rawBits d (m/2) (z^2) (2*w) (fun i => l (i+1))

def rawFactor (theta : ℝ) (a : ℝ × ℝ) : ℂ :=
  1-(a.1:ℂ)+(a.1:ℂ)*phaseExp (a.2*theta)

lemma rawFactor_ratio (z w theta : ℝ) (hz : 0 ≤ z) :
    rawFactor theta (z/(1+z),w) =
      (1+(z:ℂ)*phaseExp (w*theta))/(1+(z:ℂ)) := by
  have h : (1+(z:ℂ)) ≠ 0 := by
    exact_mod_cast (show (1+z:ℝ) ≠ 0 by positivity)
  unfold rawFactor
  push_cast
  field_simp [h]
  <;> ring

theorem rawBits_product (d m : ℕ) (z w theta : ℝ)
    (hz : 0 ≤ z) (l : ℕ → ℕ) :
    ((rawBits d m z w l).map (rawFactor theta)).prod =
      charProduct d m z ((z:ℂ)*phaseExp (w*theta)) l := by
  induction d generalizing m z w l with
  | zero => simp [rawBits, charProduct]
  | succ d ih =>
    simp only [rawBits, charProduct, List.map_append, List.prod_append,
      List.map_replicate, List.prod_replicate]
    rw [rawFactor_ratio z w theta hz,
      rawFactor_ratio (z^2) (2*w) theta (sq_nonneg z),
      ih (m/2) (z^2) (2*w) (sq_nonneg z)]
    have he : phaseExp ((2*w)*theta) = phaseExp (w*theta)^2 := by
      rw [show 2*w*theta = w*theta+w*theta by ring, phaseExp_add, pow_two]
    rw [he, localRatio_bit_product]
    push_cast
    ring

theorem literal_centered_product (d m : ℕ) (z w theta : ℝ)
    (hz : 0 ≤ z) (l : ℕ → ℕ) :
    charProduct d m z ((z:ℂ)*phaseExp (w*theta)) l =
      phaseExp (bitMean (rawBits d m z w l)*theta) *
      ((rawBits d m z w l).map
        (fun a => centeredBit a.1 (a.2*theta))).prod := by
  rw [← rawBits_product d m z w theta hz l]
  exact centered_list_rotate _ _

#print axioms literal_centered_product
end
end Swarm.BBFM7.SourcePathKernel.JointFourier
