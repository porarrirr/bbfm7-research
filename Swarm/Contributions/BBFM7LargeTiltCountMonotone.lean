import Swarm.Contributions.BBFM7LargeTiltCountData

namespace Swarm.BBFM7.BellmanSourceCountCore
open Finset
noncomputable section

lemma sumU_mono {xs ys : List RRow} (h : List.Forall₂ rowLE xs ys) :
    sumU xs ≤ sumU ys := by
  induction h with
  | nil => simp [sumU]
  | cons h _ ih => exact add_le_add h.1 ih
lemma sumB_mono {xs ys : List RRow} (h : List.Forall₂ rowLE xs ys) :
    sumB xs ≤ sumB ys := by
  induction h with
  | nil => simp [sumB]
  | cons h _ ih => exact add_le_add h.2.2 ih

lemma score_mono {xs ys : List RRow} (h : List.Forall₂ rowLE xs ys)
    (hg : goodRows xs) (S T : ℝ) (hST : T ≤ S) :
    score xs S ≤ score ys T := by
  induction h with
  | nil => simp [score]
  | @cons r s rs ss hr hs ih =>
    have hu := sumU_mono hs
    have hm : max 0 (r.v+2*sumU rs-2*S) ≤ max 0 (s.v+2*sumU ss-2*T) :=
      max_le_max le_rfl (by linarith only [hr.2.1,hu,hST])
    have hprod := mul_le_mul hr.1 hm (le_max_left _ _) ((good_head r rs hg).1.trans hr.1)
    simpa only [score] using add_le_add hprod (ih (good_tail r rs hg))

end
end Swarm.BBFM7.BellmanSourceCountCore
