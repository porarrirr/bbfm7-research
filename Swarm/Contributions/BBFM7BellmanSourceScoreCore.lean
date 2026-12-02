import Swarm.Contributions.BBFM7BellmanSourceRowCore

namespace Swarm.BBFM7.BellmanSourceCountCore
noncomputable section

/-- Only the signed cross cost with the omitted tail is charged. -/
theorem score_append_bound (xs ys : List RRow) (S : ℝ)
    (hx : goodRows xs) (hy : goodRows ys) :
    score (xs++ys) S ≤ score xs S + 2*sumU xs*sumU ys + score ys S := by
  induction xs with
  | nil => simp [score,sumU]
  | cons r rs ih =>
    have hm := max_shift (r.v+2*sumU rs-2*S) (2*sumU ys) (by
      linarith only [sumU_nonneg ys hy])
    have he : r.v+2*(sumU rs+sumU ys)-2*S =
        r.v+2*sumU rs-2*S+2*sumU ys := by ring
    have hp := mul_le_mul_of_nonneg_left hm (good_head r rs hx).1
    have hrest := ih (good_tail r rs hx)
    calc
      score ((r::rs)++ys) S =
          r.u * max 0 (r.v+2*sumU rs-2*S+2*sumU ys) + score (rs++ys) S := by
        simp only [List.cons_append,score,sumU_append,he]
      _ ≤ r.u*(max 0 (r.v+2*sumU rs-2*S)+2*sumU ys) +
          (score rs S+2*sumU rs*sumU ys+score ys S) := add_le_add hp hrest
      _ = score (r::rs) S+2*sumU (r::rs)*sumU ys+score ys S := by
        simp only [score,sumU]
        ring

/-- Bound the tiny omitted tail by its nonnegative row sums. -/
theorem score_bound (rs : List RRow) (S : ℝ) (hS : 0 ≤ S) (hg : goodRows rs) :
    score rs S ≤ sumU rs * (sumV rs+2*sumU rs) := by
  induction rs with
  | nil => simp [score,sumU,sumV]
  | cons r rs ih =>
    have hr := good_head r rs hg
    have ht := good_tail r rs hg
    have hu := sumU_nonneg rs ht
    have hv := sumV_nonneg rs ht
    let A := sumV (r::rs)+2*sumU (r::rs)
    have h1 : r.v+2*sumU rs ≤ A := by
      dsimp [A,sumV,sumU]
      linarith only [hr.1,hv]
    have h2 : sumV rs+2*sumU rs ≤ A := by
      dsimp [A,sumV,sumU]
      linarith only [hr.1,hr.2.1]
    have hm : max 0 (r.v+2*sumU rs-2*S) ≤ r.v+2*sumU rs := by
      apply max_le
      · linarith only [hr.2.1,hu]
      · linarith only [hS]
    calc
      score (r::rs) S ≤ r.u*A+sumU rs*A :=
        add_le_add (mul_le_mul_of_nonneg_left (hm.trans h1) hr.1)
          ((ih ht).trans (mul_le_mul_of_nonneg_left h2 hu))
      _ = sumU (r::rs)*(sumV (r::rs)+2*sumU (r::rs)) := by
        rw [← add_mul]
        rfl

end
end Swarm.BBFM7.BellmanSourceCountCore
