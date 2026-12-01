import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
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

end
end Swarm.BBFM7.BellmanSourceCountCore
