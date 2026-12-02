import Swarm.Contributions.BBFM7BellmanSourceScoreCore

namespace Swarm.BBFM7.BellmanSourceCountCore
noncomputable section

private theorem row_refl (xs : List RRow) : List.Forall₂ rowLE xs xs := by
  induction xs with
  | nil => exact .nil
  | cons r rs ih => exact .cons ⟨le_rfl,le_rfl,le_rfl⟩ ih

/-- The purely scalar tail payment is separated from the recursive row lemmas. -/
private theorem scalar_tail (T : ℝ) :
    2*((40*T)*(T/10^12))+(T/10^12)*(3*(T/10^12)) ≤ T^2/10^9 := by
  have h : (80/(10:ℝ)^12+3/((10:ℝ)^12)^2) ≤ 1/(10:ℝ)^9 := by norm_num
  calc
    _ = (80/(10:ℝ)^12+3/((10:ℝ)^12)^2)*T^2 := by ring
    _ ≤ (1/(10:ℝ)^9)*T^2 := mul_le_mul_of_nonneg_right h (sq_nonneg T)
    _ = _ := by ring

/-- Uniform removal of all rows beyond the six explicit strides.
No probabilistic or additional deterministic hypothesis has been added. -/
theorem tail_payment (xs ys : List RRow) (S C T : ℝ)
    (hx : goodRows xs) (hy : goodRows ys)
    (hS : 1 ≤ S) (hC : S ≤ 1+C) (hT : 7 ≤ T)
    (hU : sumU xs ≤ 40*T) (htU : sumU ys ≤ T/10^12)
    (htV : sumV ys ≤ T/10^12) :
    S^2+score (xs++ys) S ≤
      (1+C)^2+score xs 1+T^2/10^9 := by
  have hs := score_mono (row_refl xs) hx S 1 hS
  have hS0 : 0 ≤ S := by linarith only [hS]
  have hs2 : S^2 ≤ (1+C)^2 := pow_le_pow_left₀ hS0 hC 2
  have ht := score_bound ys S hS0 hy
  have hu0 := sumU_nonneg ys hy
  have hv0 := sumV_nonneg ys hy
  have hT0 : 0 ≤ T := by linarith only [hT]
  have hcross := mul_le_mul hU htU hu0 (mul_nonneg (by norm_num) hT0)
  have hsum : sumV ys+2*sumU ys ≤ 3*(T/10^12) := by
    linarith only [htU,htV]
  have hsum0 : 0 ≤ sumV ys+2*sumU ys :=
    add_nonneg hv0 (mul_nonneg (by norm_num) hu0)
  have htail := mul_le_mul htU hsum hsum0
    (div_nonneg hT0 (by positivity : (0:ℝ)≤10^12))
  have hsplit := score_append_bound xs ys S hx hy
  have hcross2 := mul_le_mul_of_nonneg_left hcross (by norm_num : (0:ℝ)≤2)
  calc
    _ ≤ S^2+(score xs S+2*sumU xs*sumU ys+score ys S) :=
      add_le_add_right hsplit _
    _ = (S^2+score xs S)+(2*(sumU xs*sumU ys)+score ys S) := by ring
    _ ≤ ((1+C)^2+score xs 1)+
          (2*((40*T)*(T/10^12))+(T/10^12)*(3*(T/10^12))) :=
      add_le_add (add_le_add hs2 hs) (add_le_add hcross2 (ht.trans htail))
    _ ≤ _ := add_le_add_right (scalar_tail T) _

end
end Swarm.BBFM7.BellmanSourceCountCore
