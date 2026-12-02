import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Real Bellman row monotonicity and tail payment from #480.
This module intentionally omits the failed recursive rational mesh. -/
namespace Swarm.BBFM7.BellmanSourceCountCore
open Finset
noncomputable section

structure RRow where
  u : ℝ
  v : ℝ
  b : ℝ

def good (r : RRow) : Prop := 0 ≤ r.u ∧ 0 ≤ r.v ∧ 0 ≤ r.b
def rowLE (r s : RRow) : Prop := r.u ≤ s.u ∧ r.v ≤ s.v ∧ r.b ≤ s.b
def goodRows (rs : List RRow) : Prop := ∀ r ∈ rs, good r

def sumU : List RRow → ℝ
  | [] => 0
  | r::rs => r.u + sumU rs
def sumV : List RRow → ℝ
  | [] => 0
  | r::rs => r.v + sumV rs
def sumB : List RRow → ℝ
  | [] => 0
  | r::rs => r.b + sumB rs

def score : List RRow → ℝ → ℝ
  | [],_ => 0
  | r::rs,S => r.u * max 0 (r.v+2*sumU rs-2*S) + score rs S

lemma good_head (r : RRow) (rs : List RRow) (h : goodRows (r::rs)) : good r :=
  h r (by simp)
lemma good_tail (r : RRow) (rs : List RRow) (h : goodRows (r::rs)) : goodRows rs :=
  fun s hs => h s (List.mem_cons_of_mem r hs)

lemma sumU_nonneg (rs : List RRow) (h : goodRows rs) : 0 ≤ sumU rs := by
  induction rs with
  | nil => simp [sumU]
  | cons r rs ih =>
    exact add_nonneg (good_head r rs h).1 (ih (good_tail r rs h))
lemma sumV_nonneg (rs : List RRow) (h : goodRows rs) : 0 ≤ sumV rs := by
  induction rs with
  | nil => simp [sumV]
  | cons r rs ih =>
    exact add_nonneg (good_head r rs h).2.1 (ih (good_tail r rs h))
lemma sumB_nonneg (rs : List RRow) (h : goodRows rs) : 0 ≤ sumB rs := by
  induction rs with
  | nil => simp [sumB]
  | cons r rs ih =>
    exact add_nonneg (good_head r rs h).2.2 (ih (good_tail r rs h))
lemma score_nonneg (rs : List RRow) (S : ℝ) (h : goodRows rs) : 0 ≤ score rs S := by
  induction rs with
  | nil => simp [score]
  | cons r rs ih =>
    exact add_nonneg (mul_nonneg (good_head r rs h).1 (le_max_left _ _))
      (ih (good_tail r rs h))

lemma sumU_append (xs ys : List RRow) : sumU (xs++ys)=sumU xs+sumU ys := by
  induction xs with
  | nil => simp [sumU]
  | cons r rs ih => simp only [List.cons_append,sumU,ih]; ring
lemma sumB_append (xs ys : List RRow) : sumB (xs++ys)=sumB xs+sumB ys := by
  induction xs with
  | nil => simp [sumB]
  | cons r rs ih => simp only [List.cons_append,sumB,ih]; ring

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
    simp only [List.cons_append,score,sumU,sumU_append,he]
    calc
      _ ≤ r.u * (max 0 (r.v+2*sumU rs-2*S)+2*sumU ys) +
          (score rs S+2*sumU rs*sumU ys+score ys S) :=
        add_le_add hp (ih (good_tail r rs hx))
      _ = _ := by ring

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
    have hrow : r.v+2*sumU rs ≤ r.v+sumV rs+2*(r.u+sumU rs) := by
      linarith only [hr.1,hv]
    have hrest : sumV rs+2*sumU rs ≤ r.v+sumV rs+2*(r.u+sumU rs) := by
      linarith only [hr.1,hr.2.1]
    change r.u*max 0 (r.v+2*sumU rs-2*S)+score rs S ≤
      (r.u+sumU rs)*(r.v+sumV rs+2*(r.u+sumU rs))
    calc
      _ ≤ r.u*(r.v+sumV rs+2*(r.u+sumU rs)) +
          sumU rs*(r.v+sumV rs+2*(r.u+sumU rs)) :=
        add_le_add (hp.trans (mul_le_mul_of_nonneg_left hrow hr.1))
          ((ih ht).trans (mul_le_mul_of_nonneg_left hrest hu))
      _ = _ := by ring

private lemma self_rows (xs : List RRow) : List.Forall₂ rowLE xs xs := by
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
  have hs := score_mono (self_rows xs) hx S 1 hS
  have hs2 : S^2 ≤ (1+C)^2 :=
    pow_le_pow_left₀ (by linarith only [hS]) hC 2
  have ht := score_bound ys S (by linarith) hy
  have hu0 := sumU_nonneg ys hy
  have hv0 := sumV_nonneg ys hy
  have hcross := mul_le_mul hU htU hu0 (show 0 ≤ 40*T by linarith only [hT])
  have htail := mul_le_mul htU (show sumV ys+2*sumU ys ≤ 3*(T/10^12) by
    linarith only [htU,htV]) (by linarith only [hu0,hv0]) (show 0 ≤ T/10^12 by linarith only [hT])
  have hcross' : 2*sumU xs*sumU ys ≤ (80/10^12:ℝ)*T^2 := calc
    _ = 2*(sumU xs*sumU ys) := by ring
    _ ≤ 2*((40*T)*(T/10^12)) :=
      mul_le_mul_of_nonneg_left hcross (by norm_num)
    _ = _ := by ring
  have htail' : score ys S ≤ (3/10^24:ℝ)*T^2 := calc
    _ ≤ sumU ys*(sumV ys+2*sumU ys) := ht
    _ ≤ (T/10^12)*(3*(T/10^12)) := htail
    _ = _ := by ring
  have hsum : (80/10^12:ℝ)*T^2+(3/10^24:ℝ)*T^2 ≤ T^2/10^9 := calc
    _ = ((80/10^12+3/10^24:ℝ))*T^2 := by ring
    _ ≤ (1/10^9:ℝ)*T^2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg T)
    _ = _ := by ring
  calc
    _ ≤ (1+C)^2+(score xs S+2*sumU xs*sumU ys+score ys S) :=
      add_le_add hs2 (score_append_bound xs ys S hx hy)
    _ ≤ (1+C)^2+(score xs 1+(80/10^12:ℝ)*T^2+(3/10^24:ℝ)*T^2) :=
      add_le_add le_rfl (add_le_add (add_le_add hs hcross') htail')
    _ = (1+C)^2+score xs 1+((80/10^12:ℝ)*T^2+(3/10^24:ℝ)*T^2) := by ring
    _ ≤ _ := by linarith [hsum]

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
