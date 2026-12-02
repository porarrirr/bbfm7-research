import Swarm.Contributions.BBFM7LargeTiltCountMonotone

namespace Swarm.BBFM7.BellmanSourceCountCore
open Finset
noncomputable section

lemma max_shift (x t : ℝ) (ht : 0 ≤ t) : max 0 (x+t) ≤ max 0 x+t := by
  apply max_le
  · linarith only [le_max_left 0 x,ht]
  · linarith only [le_max_right 0 x]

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
    calc
      score ((r::rs)++ys) S =
          r.u * max 0 (r.v+2*sumU rs-2*S+2*sumU ys) + score (rs++ys) S := by
            simp only [List.cons_append,score,sumU_append,he]
      _ ≤ r.u * (max 0 (r.v+2*sumU rs-2*S)+2*sumU ys) +
          (score rs S + 2*sumU rs*sumU ys + score ys S) :=
            add_le_add hp (ih (good_tail r rs hx))
      _ = _ := by simp only [score,sumU]; ring

/-- A deliberately coarse bound for the tiny dyadic tail. -/
theorem score_bound (rs : List RRow) (S : ℝ) (hS : 0 ≤ S) (hg : goodRows rs) :
    score rs S ≤ sumU rs * (sumV rs+2*sumU rs) := by
  induction rs with
  | nil => simp [score,sumU,sumV]
  | cons r rs ih =>
    have hr := good_head r rs hg
    have ht := good_tail r rs hg
    have hu := sumU_nonneg rs ht
    have hv := sumV_nonneg rs ht
    have hm : max 0 (r.v+2*sumU rs-2*S) ≤ r.v+2*sumU rs := by
      apply max_le
      · linarith only [hr.2.1,hu]
      · linarith only [hS]
    have hp := mul_le_mul_of_nonneg_left hm hr.1
    have hru := hr.1
    have hrv := hr.2.1
    have hd : 0 ≤ r.u*sumV rs + sumU rs*r.v + 2*r.u^2 + 2*r.u*sumU rs := by
      positivity
    calc
      score (r::rs) S = r.u*max 0 (r.v+2*sumU rs-2*S)+score rs S := rfl
      _ ≤ r.u*(r.v+2*sumU rs) + sumU rs*(sumV rs+2*sumU rs) :=
        add_le_add hp (ih ht)
      _ = sumU (r::rs)*(sumV (r::rs)+2*sumU (r::rs)) -
          (r.u*sumV rs + sumU rs*r.v + 2*r.u^2 + 2*r.u*sumU rs) := by
            simp only [sumU,sumV]
            ring
      _ ≤ _ := sub_le_self _ hd

end
end Swarm.BBFM7.BellmanSourceCountCore
