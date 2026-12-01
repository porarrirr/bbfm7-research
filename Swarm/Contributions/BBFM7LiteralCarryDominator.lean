import Swarm.Contributions.BBFM7ExactWindowCarry

/-! Literal selected-table instantiation of the source carry telescope.
The row weights and term accessors are precisely those of the unchanged
DirectedScalarReplay and DirectedFiniteDominator. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.LiteralCarryDominator

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.JointFourier.CenteredBits
open ExcessDecoder ClippedGeometricLaw SourceDeficitWindow
open DirectedScalarReplay DirectedFiniteDominator
open FiniteMeanCompletion UnboundedSourceDeficit SourceDeficitPayment
open ExactWindowCarry

noncomputable section

def rows (a b : ℚ) (n : ℕ) : List Row := (List.range n).map (row a b)
def weights (a b : ℚ) (i : ℕ) : ℝ := ((row a b i).ac:ℝ)

lemma row_index (a b : ℚ) (i : ℕ) : (row a b i).j=i := rfl

lemma weights_nonneg (a b : ℚ) (i : ℕ) : 0≤weights a b i := by
  unfold weights
  exact_mod_cast (show (0:ℚ)≤(row a b i).ac from le_max_left _ _)

private lemma filter_range_lt (n k : ℕ) :
    (List.range n).filter (fun i => decide (i<k))=List.range (min n k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,ih]
    by_cases h : n<k
    · have h₁ : min n k=n := min_eq_left (by omega)
      have h₂ : min (n+1) k=n+1 := min_eq_left (by omega)
      simp [h,h₁,h₂,List.range_succ]
    · have h₁ : min n k=k := min_eq_right (by omega)
      have h₂ : min (n+1) k=k := min_eq_right (by omega)
      simp [h,h₁,h₂]

private lemma filter_rows (a b : ℚ) (cut : ℕ) (xs : List ℕ) :
    ((xs.map (row a b)).filter (fun r => decide (r.j≤cut+12))) =
      (xs.filter (fun i => decide (i<cut+13))).map (row a b) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    by_cases hi : i<cut+13
    · have hi' : i≤cut+12 := by omega
      simp [row_index,hi,hi',ih]
    · have hi' : ¬ i≤cut+12 := by omega
      simp [row_index,hi,hi',ih]

lemma selected_rows (a b : ℚ) (cut : ℕ) (hc : cut≤4) :
    selected (rows a b 19) cut=rows a b (cut+13) := by
  unfold selected rows
  rw [filter_rows,filter_range_lt,min_eq_right (by omega)]

private lemma foldAdd_eq_sum (xs : List ℚ) (x : ℚ) :
    xs.foldl (·+·) x=x+xs.sum := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons,List.sum_cons,ih,add_assoc]

private lemma sumQ_eq (xs : List ℚ) : sumQ xs=xs.sum := by
  unfold sumQ
  rw [foldAdd_eq_sum,zero_add]

private lemma sumQ_range (g : ℕ → ℚ) (n : ℕ) :
    (sumQ ((List.range n).map g):ℝ)=∑ i ∈ range n,(g i:ℝ) := by
  rw [sumQ_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Rat.cast_add,ih,
      Finset.sum_range_succ]
    simp

private lemma sumQ_filter_map (rs : List Row) (p : Row → Bool) (f : Row → ℚ) :
    sumQ ((rs.filter p).map f)=sumQ (rs.map (fun r => if p r then f r else 0)) := by
  simp only [sumQ_eq]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    cases h : p r <;> simp [h,ih]

lemma coeff_eq_adjoint (a b : ℚ) (n i : ℕ) :
    (coeff (rows a b n) (row a b i):ℝ)=adjoint n (weights a b) i := by
  unfold coeff
  rw [sumQ_filter_map]
  unfold rows
  simp only [List.map_map,Function.comp_apply,row_index]
  rw [sumQ_range]
  unfold adjoint
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i≤j
  · simp [h,weights]
  · simp [h]

private lemma getD_map_range {α : Type*} (f : ℕ → α) (n i : ℕ) (v : α)
    (hi : i<n) : ((List.range n).map f).getD i v=f i := by
  have he : i < ((List.range n).map f).length := by simpa using hi
  simp [List.getD,List.getElem?_eq_getElem he,hi]

lemma uterms_length (a b : ℚ) (cut m : ℕ) (hc : cut≤4) :
    (uterms (rows a b 19) cut m).length=cut+13 := by
  unfold uterms
  rw [selected_rows a b cut hc]
  simp [rows]

lemma terms_length (a b U : ℚ) (cut : ℕ) (hc : cut≤4) :
    (terms (rows a b 19) cut U).length=cut+13 := by
  unfold terms
  rw [selected_rows a b cut hc]
  simp [rows]

lemma uterms_C (a b : ℚ) (cut m i : ℕ) (hc : cut≤4) (hi : i<cut+13) :
    C (uterms (rows a b 19) cut m) i=adjoint (cut+13) (weights a b) i := by
  unfold C uterms
  rw [selected_rows a b cut hc]
  have hget : (((rows a b (cut+13)).map
      (fun r => (⟨coeff (rows a b (cut+13)) r,r.rho,m⟩ : Term))).getD i default) =
      ⟨coeff (rows a b (cut+13)) (row a b i),(row a b i).rho,m⟩ := by
    unfold rows
    rw [List.map_map]
    exact getD_map_range _ _ _ _ hi
  rw [hget]
  exact coeff_eq_adjoint a b _ i

lemma terms_C (a b U : ℚ) (cut i : ℕ) (hc : cut≤4) (hi : i<cut+13) :
    C (terms (rows a b 19) cut U) i=adjoint (cut+13) (weights a b) i := by
  unfold C terms
  rw [selected_rows a b cut hc]
  have hget : (((rows a b (cut+13)).map
      (fun r => (⟨coeff (rows a b (cut+13)) r,r.rho,(⌊U/r.tl⌋:ℤ).toNat⟩ : Term))).getD i default) =
      ⟨coeff (rows a b (cut+13)) (row a b i),(row a b i).rho,
        (⌊U/(row a b i).tl⌋:ℤ).toNat⟩ := by
    unfold rows
    rw [List.map_map]
    exact getD_map_range _ _ _ _ hi
  rw [hget]
  exact coeff_eq_adjoint a b _ i

lemma uinitial_eq (a b : ℚ) (cut : ℕ) (hc : cut≤4) :
    (uinitial (rows a b 19) cut:ℝ)=∑ j ∈ range (cut+13),weights a b j := by
  unfold uinitial
  rw [selected_rows a b cut hc]
  unfold rows
  rw [List.map_map,sumQ_range] <;> rfl

lemma score_congr_coeff (n : ℕ) (c c' : ℕ → ℝ) (x : ℝ) (e : ℕ → ℕ)
    (hc : ∀ i<n,c i=c' i) : score n c x e=score n c' x e := by
  unfold score
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [hc i (mem_range.mp hi)]

/-- Exact coefficient of the physical predecessor in the unchanged
#422 fine allowance. -/
lemma predecessor_coeff (a b : ℚ) (cut : ℕ) (hc : cut≤4) :
    adjoint (cut+13) (weights a b) 0/2 =
      (sumQ ((selected (rows a b 19) cut).map
        (fun r => r.ac/(2:ℚ)^(r.j+1))):ℝ) := by
  rw [selected_rows a b cut hc]
  unfold rows
  rw [List.map_map,sumQ_range]
  unfold adjoint
  simp only [zero_le,if_true,Nat.sub_zero]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply,row_index,weights,Rat.cast_div,Rat.cast_pow,
    Rat.cast_ofNat,pow_succ]
  rw [div_mul_eq_div_div]

/-- This is literally the hdom field of actual_unbounded_dominator_budget,
including its unchanged selected term coefficients and initial score.
It is a conclusion, not an extra hypothesis. -/
theorem actual_hdom_none (D m s p d : ℕ) (lam z : ℝ) (a b : ℚ) (cut : ℕ)
    (hc : cut≤4) (hsp : s=0 ∨ p=0) (hlen : p+d=cut+13)
    (hD : s+d≤D)
    (hrow : ∀ i<d,lossCoeff lam z (s+i)≤weights a b (p+i))
    (l : ℕ → ℕ) :
    scaledLoss D lam z l ≤
      score (p+d) (C (uterms (rows a b 19) cut m))
        (uinitial (rows a b 19) cut:ℝ) (windowExcess m s p d l)+
      fineResidual s (p+d) (weights a b) lam z l+
      coarseResidual D s d lam z l := by
  have h := literal_scaledLoss_window D m s p d lam z (weights a b)
    (weights_nonneg a b) hsp hD hrow l
  have hn := adjoint_nonneg (p+d) (weights a b) (weights_nonneg a b) 0
  have he := score_congr_coeff (p+d) (C (uterms (rows a b 19) cut m))
    (adjoint (p+d) (weights a b)) (uinitial (rows a b 19) cut:ℝ)
    (windowExcess m s p d l) (fun i hi => by
      rw [hlen]
      exact uterms_C a b cut m i hc (by omega))
  rw [he,uinitial_eq a b cut hc,← hlen]
  unfold score at h ⊢
  linarith only [h,hn]

/-- The exact finite branch hdom, using the explicit suffix bound.
The suffix payment belongs to the finite initial score rather than to
the same-law fine residual. -/
theorem actual_hdom_some (D m s p d : ℕ) (lam z : ℝ) (a b U : ℚ) (cut : ℕ)
    (hc : cut≤4) (hsp : s=0 ∨ p=0) (hlen : p+d=cut+13)
    (hD : s+d≤D)
    (hrow : ∀ i<d,lossCoeff lam z (s+i)≤weights a b (p+i))
    (l : ℕ → ℕ)
    (hcoarse : coarseResidual D s d lam z l ≤
      (1/10^8:ℝ)+(sumQ ((remainder (rows a b 19) cut).map
        (fun r => up (r.ac*U/r.tl))):ℝ)) :
    scaledLoss D lam z l ≤
      score (p+d) (C (terms (rows a b 19) cut U))
        (initial (rows a b 19) cut U:ℝ) (windowExcess m s p d l)+
      fineResidual s (p+d) (weights a b) lam z l := by
  have h := literal_scaledLoss_window D m s p d lam z (weights a b)
    (weights_nonneg a b) hsp hD hrow l
  have hn := adjoint_nonneg (p+d) (weights a b) (weights_nonneg a b) 0
  have he := score_congr_coeff (p+d) (C (terms (rows a b 19) cut U))
    (adjoint (p+d) (weights a b)) (initial (rows a b 19) cut U:ℝ)
    (windowExcess m s p d l) (fun i hi => by
      rw [hlen]
      exact terms_C a b U cut i hc (by omega))
  have hinit : (initial (rows a b 19) cut U:ℝ)=
      (∑ j ∈ range (p+d),weights a b j)+1/10^8+
      (sumQ ((remainder (rows a b 19) cut).map
        (fun r => up (r.ac*U/r.tl))):ℝ) := by
    unfold initial
    push_cast
    rw [hlen,← uinitial_eq a b cut hc] <;> rfl
  rw [he,hinit]
  unfold score at h ⊢
  linarith only [h,hn,hcoarse]

/-- The original unbounded source endpoint, but with hdom removed.
All remaining scalar premises are visible: row/ratio/capacity enclosures,
and the separate literal fine and coarse marginal norm payments. -/
theorem actual_unbounded_dominator_of_rows (D m s p d : ℕ)
    (lam z n : ℝ) (hl : 0≤lam) (hz : 0<z) (hz1 : z≤1)
    (a b N : ℚ) (cut : ℕ) (hc : cut≤4)
    (hsp : s=0 ∨ p=0) (hlen : p+d=cut+13) (hD : s+d≤D)
    (hrt : 0<(sqrtDown N:ℝ)) (hroot : (sqrtDown N:ℝ)≤Real.sqrt n)
    (hr : ∀ r∈selected (rows a b 19) cut,0≤r.rho ∧ r.rho<1)
    (hK : ∀ i<d,levelRow (s+i) m≤K (uterms (rows a b 19) cut m) (p+i))
    (hR : ∀ i<d,rho (levelTilt (s+i) z)≤R (uterms (rows a b 19) cut m) (p+i))
    (hrow : ∀ i<d,lossCoeff lam z (s+i)≤weights a b (p+i))
    (hF : actualNorm D m z (fineResidual s (p+d) (weights a b) lam z)≤
      (finePay (rows a b 19) cut:ℝ))
    (hH : actualNorm D m z (coarseResidual D s d lam z)≤
      Real.sqrt n*(highPay (rows a b 19) N cut false:ℝ))
    (hH1 : jointExpect D m m 0 z (coarseResidual D s d lam z)≤
      Real.sqrt n*(highPay (rows a b 19) N cut true:ℝ)) :
    let q := dominator (rows a b 19) N cut 4 none
    actualNorm D m z (fun l => lam*meanLoss D z l-4)/Real.sqrt n≤(q.1:ℝ) ∧
    jointExpect D m m 0 z (fun l => max 0 (lam*meanLoss D z l-4))/Real.sqrt n≤(q.2.1:ℝ) ∧
    actualNorm D m z (fun l => max 0 (lam*meanLoss D z l-4))/Real.sqrt n≤(q.2.2:ℝ) := by
  have ha : ∀ r∈rows a b 19,0≤r.ac := by
    intro r hr'
    rcases List.mem_map.mp hr' with ⟨j,hj,rfl⟩
    exact_mod_cast weights_nonneg a b j
  exact actual_unbounded_dominator_budget D m s p d lam z n hl hz hz1 hD
    (rows a b 19) N cut hrt hroot ha hr
    (hlen.trans (uterms_length a b cut m hc).symm) hK hR
    (fineResidual s (p+d) (weights a b) lam z) (coarseResidual D s d lam z)
    (fineResidual_nonneg s (p+d) (weights a b) lam z hl hz hz1 (weights_nonneg a b))
    (coarseResidual_nonneg D s d lam z hl hz hz1)
    (fun l _ => actual_hdom_none D m s p d lam z a b cut hc hsp hlen hD hrow l)
    hF hH hH1

#print axioms actual_hdom_none
#print axioms actual_hdom_some
#print axioms actual_unbounded_dominator_of_rows

end
end Swarm.BBFM7.LiteralCarryDominator
