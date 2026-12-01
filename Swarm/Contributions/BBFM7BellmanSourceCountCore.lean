import Swarm.Contributions.BBFM7LargeTiltCountTailBounds

namespace Swarm.BBFM7.BellmanSourceCountCore
open Finset
noncomputable section

private theorem rowLE_refl (xs : List RRow) : List.Forall₂ rowLE xs xs := by
  induction xs with
  | nil => exact .nil
  | cons r rs ih => exact .cons ⟨le_rfl,le_rfl,le_rfl⟩ ih

/-- Uniform removal of all rows beyond the six explicit strides.
The hypotheses here are deterministic normalized row sums, not
probabilistic moment assumptions. -/
theorem tail_payment (xs ys : List RRow) (S C T : ℝ)
    (hx : goodRows xs) (hy : goodRows ys)
    (hS : 1 ≤ S) (hC : S ≤ 1+C) (hT : 7 ≤ T)
    (hU : sumU xs ≤ 40*T) (htU : sumU ys ≤ T/10^12)
    (htV : sumV ys ≤ T/10^12) :
    S^2+score (xs++ys) S ≤
      (1+C)^2+score xs 1+T^2/10^9 := by
  have hmono : List.Forall₂ rowLE xs xs := rowLE_refl xs
  have hs := score_mono hmono hx S 1 hS
  have hs2 : S^2 ≤ (1+C)^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hC) (show 0 ≤ 1+C+S by linarith)
    nlinarith only [hh]
  have ht := score_bound ys S (by linarith) hy
  have hu0 := sumU_nonneg ys hy
  have hv0 := sumV_nonneg ys hy
  have hcross := mul_le_mul hU htU hu0 (show 0 ≤ 40*T by linarith only [hT])
  have htail := mul_le_mul htU (show sumV ys+2*sumU ys ≤ 3*(T/10^12) by
    linarith only [htU,htV]) (by linarith only [hu0,hv0]) (show 0 ≤ T/10^12 by linarith only [hT])
  have hsplit := score_append_bound xs ys S hx hy
  have hc2 : 2*sumU xs*sumU ys ≤ 2*((40*T)*(T/10^12)) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcross (by norm_num : (0:ℝ) ≤ 2)
  have hsmall : 2*((40*T)*(T/10^12)) + (T/10^12)*(3*(T/10^12)) ≤ T^2/10^9 := by
    calc
      _ = (80 / 1000000000000 + 3 / 1000000000000000000000000 : ℝ)*T^2 := by ring
      _ ≤ (1 / 1000000000 : ℝ)*T^2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg T)
      _ = _ := by ring
  calc
    S^2+score (xs++ys) S ≤ S^2+(score xs S+2*sumU xs*sumU ys+score ys S) :=
      add_le_add_right hsplit (S^2)
    _ ≤ (1+C)^2+(score xs 1+2*((40*T)*(T/10^12))+(T/10^12)*(3*(T/10^12))) :=
      add_le_add hs2 (add_le_add (add_le_add hs hc2) (ht.trans htail))
    _ ≤ _ := by linarith only [hsmall]

end

structure QRow where
  s : ℚ
  v : ℚ
  c : ℚ
  b : ℚ

noncomputable def realRow (r : QRow) (N : ℝ) : RRow :=
  ⟨min (r.s:ℝ) (N*(r.c:ℝ))+(r.b:ℝ),
   min (r.v:ℝ) (N*(r.c:ℝ))+2*(r.b:ℝ), (r.b:ℝ)⟩
def strides : List ℕ := [1,2,4,8,16,32]
def capRow (Z : ℚ) (w : ℕ) : QRow :=
  let factor : ℚ := if w=1 then 32/31 else 1
  ⟨(w:ℚ)*factor*(1+Z^w),2*(w:ℚ)*factor*(1+Z^w),
    2*Z^(w-1),2*(w:ℚ)*Z^(2*w)⟩
def rows (Z : ℚ) : List QRow := strides.map (capRow Z)
def correctionCap (Z : ℚ) : ℚ :=
  ((rows Z).map QRow.b).sum+1/10^12

end Swarm.BBFM7.BellmanSourceCountCore
