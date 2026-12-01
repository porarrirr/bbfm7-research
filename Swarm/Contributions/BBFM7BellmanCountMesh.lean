import Mathlib.Tactic

/-! A finite monotone count mesh for the signed Bellman quadratic.
Unlike breakpoint sampling, the mesh covers every real count, and its
last interval is an analytic saturated half-line. -/
namespace Swarm.BBFM7.BellmanCount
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
    nlinarith only [hp,ih (good_tail r rs hx)]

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
    simp only [score,sumU,sumV]
    nlinarith only [hp,ih ht, mul_nonneg hr.1 hv,
      mul_nonneg hu hr.2.1, sq_nonneg r.u, mul_nonneg hr.1 hu]

lemma rowLE_refl (rs : List RRow) : List.Forall₂ rowLE rs rs := by
  induction rs with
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
  have hx0 := sumU_nonneg xs hx
  have hcross := mul_le_mul hU htU hu0 (show 0 ≤ 40*T by linarith)
  have htail := mul_le_mul htU (show sumV ys+2*sumU ys ≤ 3*(T/10^12) by
    linarith only [htU,htV]) (by linarith only [hu0,hv0]) (show 0 ≤ T/10^12 by linarith)
  have hsplit := score_append_bound xs ys S hx hy
  nlinarith only [hs,hs2,ht,hcross,htail,hsplit,sq_nonneg T]

end

structure QRow where
  s : ℚ
  v : ℚ
  c : ℚ
  b : ℚ

def qGood (r : QRow) : Prop := 0 ≤ r.s ∧ 0 ≤ r.v ∧ 0 ≤ r.c ∧ 0 ≤ r.b
def qGoodRows (rs : List QRow) : Prop := ∀ r ∈ rs, qGood r
def qU (r : QRow) (N : ℚ) : ℚ := min r.s (N*r.c)+r.b
def qV (r : QRow) (N : ℚ) : ℚ := min r.v (N*r.c)+2*r.b
def qSumU (rs : List QRow) (N : ℚ) : ℚ :=
  match rs with
  | [] => 0
  | r::rs => qU r N+qSumU rs N
def qScore (rs : List QRow) (N : ℚ) : ℚ :=
  match rs with
  | [] => 0
  | r::rs => qU r N*max 0 (qV r N+2*qSumU rs N-2)+qScore rs N

def satU : List QRow → ℚ
  | [] => 0
  | r::rs => r.s+r.b+satU rs
def satScore : List QRow → ℚ
  | [] => 0
  | r::rs => (r.s+r.b)*max 0 (r.v+2*r.b+2*satU rs-2)+satScore rs
def qNum (C N : ℚ) (rs : List QRow) : ℚ := (1+C)^2+qScore rs N
def qSat (C : ℚ) (rs : List QRow) : ℚ := (1+C)^2+satScore rs

noncomputable def realRow (r : QRow) (N : ℝ) : RRow :=
  ⟨min (r.s:ℝ) (N*(r.c:ℝ))+(r.b:ℝ),
   min (r.v:ℝ) (N*(r.c:ℝ))+2*(r.b:ℝ), (r.b:ℝ)⟩
noncomputable def satRow (r : QRow) : RRow :=
  ⟨(r.s:ℝ)+(r.b:ℝ),(r.v:ℝ)+2*(r.b:ℝ),(r.b:ℝ)⟩

noncomputable def realNum (C : ℚ) (N : ℝ) (rs : List QRow) : ℝ :=
  (1+(C:ℝ))^2+score (rs.map (fun r => realRow r N)) 1

private lemma min_cast (a b : ℚ) : ((min a b : ℚ):ℝ)=min (a:ℝ) (b:ℝ) := by
  by_cases h : a ≤ b
  · rw [min_eq_left h,min_eq_left (by exact_mod_cast h : (a:ℝ) ≤ b)]
  · have h' : b ≤ a := le_of_not_ge h
    rw [min_eq_right h',min_eq_right (by exact_mod_cast h' : (b:ℝ) ≤ a)]
private lemma max_cast (a b : ℚ) : ((max a b : ℚ):ℝ)=max (a:ℝ) (b:ℝ) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h,max_eq_right (by exact_mod_cast h : (a:ℝ) ≤ b)]
  · have h' : b ≤ a := le_of_not_ge h
    rw [max_eq_left h',max_eq_left (by exact_mod_cast h' : (b:ℝ) ≤ a)]

lemma realRow_good (r : QRow) (N : ℝ) (h : qGood r) (hN : 0 ≤ N) :
    good (realRow r N) := by
  obtain ⟨hs,hv,hc,hb⟩ := h
  have hs' : 0 ≤ (r.s:ℝ) := by exact_mod_cast hs
  have hv' : 0 ≤ (r.v:ℝ) := by exact_mod_cast hv
  have hc' : 0 ≤ (r.c:ℝ) := by exact_mod_cast hc
  have hb' : 0 ≤ (r.b:ℝ) := by exact_mod_cast hb
  exact ⟨add_nonneg (le_min hs' (mul_nonneg hN hc')) hb',
    add_nonneg (le_min hv' (mul_nonneg hN hc')) (by positivity),hb'⟩
lemma realRows_good (rs : List QRow) (N : ℝ) (h : qGoodRows rs) (hN : 0 ≤ N) :
    goodRows (rs.map (fun r => realRow r N)) := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  exact realRow_good t N (h t ht) hN

private lemma qU_cast (r : QRow) (N : ℚ) :
    ((qU r N:ℚ):ℝ) = (realRow r (N:ℝ)).u := by
  simp only [qU,realRow,Rat.cast_add,min_cast,Rat.cast_mul]
private lemma qV_cast (r : QRow) (N : ℚ) :
    ((qV r N:ℚ):ℝ) = (realRow r (N:ℝ)).v := by
  simp only [qV,realRow,Rat.cast_add,min_cast,Rat.cast_mul,Rat.cast_ofNat]
lemma qSumU_cast (rs : List QRow) (N : ℚ) :
    ((qSumU rs N:ℚ):ℝ) = sumU (rs.map (fun r => realRow r (N:ℝ))) := by
  induction rs with
  | nil => simp [qSumU,sumU]
  | cons r rs ih => simp only [qSumU,Rat.cast_add,qU_cast,ih,List.map_cons,sumU]
lemma qScore_cast (rs : List QRow) (N : ℚ) :
    ((qScore rs N:ℚ):ℝ) = score (rs.map (fun r => realRow r (N:ℝ))) 1 := by
  induction rs with
  | nil => simp [qScore,score]
  | cons r rs ih =>
    simp only [qScore,Rat.cast_add,Rat.cast_mul,max_cast,Rat.cast_zero,
      Rat.cast_sub,Rat.cast_ofNat,qU_cast,qV_cast,qSumU_cast,ih,List.map_cons,score,mul_one]
lemma qNum_cast (C N : ℚ) (rs : List QRow) :
    ((qNum C N rs:ℚ):ℝ)=realNum C N rs := by
  simp only [qNum,realNum,Rat.cast_add,Rat.cast_pow,Rat.cast_one,qScore_cast]
lemma satU_cast (rs : List QRow) :
    ((satU rs:ℚ):ℝ) = sumU (rs.map satRow) := by
  induction rs with
  | nil => simp [satU,sumU]
  | cons r rs ih => simp only [satU,Rat.cast_add,ih,List.map_cons,sumU,satRow]
lemma satScore_cast (rs : List QRow) :
    ((satScore rs:ℚ):ℝ)=score (rs.map satRow) 1 := by
  induction rs with
  | nil => simp [satScore,score]
  | cons r rs ih =>
    simp only [satScore,Rat.cast_add,Rat.cast_mul,max_cast,Rat.cast_zero,
      Rat.cast_sub,Rat.cast_ofNat,satU_cast,ih,List.map_cons,score,satRow,mul_one]

lemma realNum_nonneg (C : ℚ) (rs : List QRow) (N : ℝ) (h : qGoodRows rs)
    (hN : 0 ≤ N) : 0 ≤ realNum C N rs :=
  add_nonneg (sq_nonneg _) (score_nonneg _ _ (realRows_good rs N h hN))
lemma realNum_mono (C : ℚ) (rs : List QRow) (L U : ℝ) (h : qGoodRows rs)
    (hL : 0 ≤ L) (hLU : L ≤ U) : realNum C L rs ≤ realNum C U rs := by
  have hr : List.Forall₂ rowLE (rs.map (fun r => realRow r L)) (rs.map (fun r => realRow r U)) := by
    induction rs with
    | nil => exact .nil
    | cons r rs ih =>
      have hc : 0 ≤ (r.c:ℝ) := by exact_mod_cast (h r (by simp)).2.2.1
      have hmul := mul_le_mul_of_nonneg_right hLU hc
      exact .cons ⟨add_le_add_left (min_le_min le_rfl hmul) _,
        add_le_add_left (min_le_min le_rfl hmul) _,le_rfl⟩
        (ih (fun t ht => h t (List.mem_cons_of_mem r ht)))
  exact add_le_add_right (score_mono hr (realRows_good rs L h hL) 1 1 le_rfl) _
lemma realNum_le_sat (C : ℚ) (rs : List QRow) (N : ℝ) (h : qGoodRows rs)
    (hN : 0 ≤ N) : realNum C N rs ≤ (qSat C rs:ℝ) := by
  have hr : List.Forall₂ rowLE (rs.map (fun r => realRow r N)) (rs.map satRow) := by
    induction rs with
    | nil => exact .nil
    | cons r rs ih =>
      exact .cons ⟨add_le_add_left (min_le_left _ _) _,
        add_le_add_left (min_le_left _ _) _,le_rfl⟩ (ih (fun t ht => h t (List.mem_cons_of_mem r ht)))
  simp only [qSat,Rat.cast_add,Rat.cast_pow,Rat.cast_one,satScore_cast,realNum]
  exact add_le_add_right (score_mono hr (realRows_good rs N h hN) 1 1 le_rfl) _

/-- Twenty geometric intervals and the final saturated half-line.
There is no sampled upper count assumption. -/
def mesh (C : ℚ) (rs : List QRow) : ℕ → ℚ → ℚ
  | 0,n => qSat C rs/n
  | k+1,n => max (qNum C (3*n/2) rs/n) (mesh C rs k (3*n/2))

theorem mesh_sound (C : ℚ) (rs : List QRow) (k : ℕ) (n : ℚ) (N : ℝ)
    (hg : qGoodRows rs) (hn : 0 < n) (hN : (n:ℝ) ≤ N) :
    realNum C N rs/N ≤ (mesh C rs k n:ℝ) := by
  induction k generalizing n with
  | zero =>
    have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
    have hN0 : 0 < N := hnR.trans_le hN
    have hnum := realNum_nonneg C rs N hg hN0.le
    have hs := realNum_le_sat C rs N hg hN0.le
    have hs0 : 0 ≤ (qSat C rs:ℝ) := hnum.trans hs
    simp only [mesh,Rat.cast_div]
    exact (div_le_div_of_nonneg_right hs hN0.le).trans
      (div_le_div_of_nonneg_left hs0 hnR hN)
  | succ k ih =>
    have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
    have hN0 : 0 < N := hnR.trans_le hN
    have hnum := realNum_nonneg C rs N hg hN0.le
    let u := (3*n/2:ℚ)
    have hu : 0 < u := by dsimp [u]; positivity
    by_cases h : N ≤ (u:ℝ)
    · have hmono := realNum_mono C rs N u hg hN0.le h
      have hu0 := hnum.trans hmono
      have hh : realNum C N rs/N ≤ (qNum C u rs/n:ℚ) := by
        push_cast
        rw [qNum_cast]
        exact (div_le_div_of_nonneg_right hmono hN0.le).trans
          (div_le_div_of_nonneg_left hu0 hnR hN)
      exact hh.trans (by exact_mod_cast (le_max_left (qNum C u rs/n) (mesh C rs k u)))
    · have hh := ih u hu (le_of_not_ge h)
      exact hh.trans (by exact_mod_cast (le_max_right (qNum C u rs/n) (mesh C rs k u)))

def strides : List ℕ := [1,2,4,8,16,32]
def capRow (Z : ℚ) (w : ℕ) : QRow :=
  let factor : ℚ := if w=1 then 32/31 else 1
  ⟨(w:ℚ)*factor*(1+Z^w),2*(w:ℚ)*factor*(1+Z^w),
    2*Z^(w-1),2*(w:ℚ)*Z^(2*w)⟩
def rows (Z : ℚ) : List QRow := strides.map (capRow Z)
def correctionCap (Z : ℚ) : ℚ :=
  ((rows Z).map QRow.b).sum+1/10^12
def countBase (j : ℕ) : ℚ := max 49 (2048*((j:ℚ)/96))
def right (j : ℕ) : ℚ := ((j+1:ℕ):ℚ)/96
def squaredBudget (j : ℕ) : ℚ :=
  mesh (correctionCap (right j)) (rows (right j)) 20 (countBase j)+1/10^9

lemma capRow_good (Z : ℚ) (hZ : 0 ≤ Z) (w : ℕ) : qGood (capRow Z w) := by
  unfold qGood capRow
  dsimp only
  split <;> exact ⟨by positivity,by positivity,by positivity,by positivity⟩
lemma rows_good (Z : ℚ) (hZ : 0 ≤ Z) : qGoodRows (rows Z) := by
  intro r hr
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
  exact capRow_good Z hZ w
theorem physical_mesh (j : ℕ) (N : ℝ) (hN : (countBase j:ℝ) ≤ N) :
    realNum (correctionCap (right j)) N (rows (right j))/N + 1/10^9 ≤
      (squaredBudget j:ℝ) := by
  have h := mesh_sound (correctionCap (right j)) (rows (right j)) 20
    (countBase j) N (rows_good _ (by unfold right; positivity))
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hN
  unfold squaredBudget
  rw [Rat.cast_add]
  have h9 : (((1/10^9:ℚ)):ℝ) = (1/10^9:ℝ) := by norm_num
  rw [h9]
  exact add_le_add h le_rfl

end Swarm.BBFM7.BellmanCount
