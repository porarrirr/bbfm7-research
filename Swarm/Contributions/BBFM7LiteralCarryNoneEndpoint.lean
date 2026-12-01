import Swarm.Contributions.BBFM7LiteralCarryResidual
import Swarm.Contributions.BBFM7UnboundedCoarseTable

/-! The normalized U=none endpoint after instantiating its concrete
fine, carry and coarse functions. No moment, tail or path dominance
hypothesis is left at this interface; the remaining inputs are the
deterministic scalar table witnesses. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.LiteralCarryNoneEndpoint

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointMoments.TruncatedComparison
open SourcePathKernel.JointFourier.CenteredBits
open DirectedScalarReplay DirectedFiniteDominator FiniteMeanCompletion
open ClippedGeometricLaw SourceDeficitWindow ExcessDecoder
open FiniteCarryResidual SourceDeficitPayment UnboundedSourceDeficit
open LiteralCarryAdjoint LiteralCarryResidual UnboundedCoarseTable

noncomputable section
set_option maxHeartbeats 4000000

lemma real_list_range_sum (g : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map g).sum=∑ i ∈ range n,g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,ih]
    simp

def coarseIndex (s d cut : ℕ) (r : Row) : ℕ :=
  s+d+(r.j-(cut+13))

lemma coarseIndex_row (a b : ℚ) (s d cut j : ℕ) :
    coarseIndex s d cut (row a b (cut+13+j))=s+d+j := by
  simp [coarseIndex,row_index]

theorem coarseLoss_eq_table_tail (D s d : ℕ) (lam z : ℝ) (a b : ℚ)
    (cut : ℕ) (hcut1 : 1≤cut) (hcut4 : cut≤4)
    (hdepth : s+d+(19-(cut+13))≤D) (l : ℕ → ℕ) :
    coarseLoss D s d lam z l=
      ((remainder (table a b) cut).map (fun r =>
        lossCoeff lam z (coarseIndex s d cut r)*(l (coarseIndex s d cut r):ℝ))).sum+
      ∑ j ∈ range (D-(s+d+(19-(cut+13)))),
        lossCoeff lam z (s+d+(19-(cut+13))+j)*(l (s+d+(19-(cut+13))+j):ℝ) := by
  unfold coarseLoss
  rw [show D-(s+d)=(19-(cut+13))+(D-(s+d+(19-(cut+13)))) by omega,
    range_split,remainder_table a b cut hcut1 hcut4,List.map_map,real_list_range_sum]
  simp only [Function.comp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [coarseIndex_row]
  apply Finset.sum_congr rfl
  intro x hx
  rw [show s+d+(19-(cut+13)+x)=s+d+(19-(cut+13))+x by omega]

/-- Literal coarseLoss, not an externally selected coarse remainder,
is paid by the exact highPay output for both moment choices. -/
theorem actual_coarseLoss_payment (D m s d : ℕ) (lam : ℝ) (hl : 0<lam) (hm : 0<m)
    (a b N : ℚ) (cut : ℕ) (hcut1 : 1≤cut) (hcut4 : cut≤4) (first : Bool)
    (hrt : 0<(sqrtDown N:ℝ)) (hroot : (sqrtDown N:ℝ)≤Real.sqrt ((m:ℝ)*lam))
    (hdepth : s+d+(19-(cut+13))≤D)
    (htail : 64≤scaleAt lam (s+d+(19-(cut+13))))
    (hrow : ∀ j<19-(cut+13),
      0<(row a b (cut+13+j)).tl ∧
      ((row a b (cut+13+j)).tl:ℝ)≤scaleAt lam (s+d+j) ∧
      scaleAt lam (s+d+j)≤((row a b (cut+13+j)).tu:ℝ) ∧
      ((row a b (cut+13+j)).pl:ℝ)≤SmallTilt.prob
        (levelTilt (s+d+j) (Real.exp (-lam))) ∧
      lossCoeff lam (Real.exp (-lam)) (s+d+j)≤weight a b (cut+13+j)) :
    lossMoment D m (Real.exp (-lam)) first
        (coarseLoss D s d lam (Real.exp (-lam)))≤
      Real.sqrt ((m:ℝ)*lam)*(highPay (table a b) N cut first:ℝ) := by
  let i0 := s+d+(19-(cut+13))
  let h := D-i0
  let idx := coarseIndex s d cut
  have hrow' : ∀ r∈remainder (table a b) cut,idx r<D ∧ 0<r.tl ∧
      (r.tl:ℝ)≤lam*(2:ℝ)^(idx r) ∧ lam*(2:ℝ)^(idx r)≤(r.tu:ℝ) ∧
      (r.pl:ℝ)≤SmallTilt.prob (levelTilt (idx r) (Real.exp (-lam))) ∧
      lossCoeff lam (Real.exp (-lam)) (idx r)≤(r.ac:ℝ) := by
    intro r hr
    rw [remainder_table a b cut hcut1 hcut4] at hr
    rcases List.mem_map.mp hr with ⟨j,hj,rfl⟩
    have hj' := List.mem_range.mp hj
    have hidx : idx (row a b (cut+13+j))=s+d+j := coarseIndex_row a b s d cut j
    rw [hidx]
    exact ⟨by omega,hrow j hj'⟩
  have hh := actual_highPay_budget D m i0 h cut lam hl hm (table a b) idx N first
    hrt hroot (by dsimp [i0,h]; omega) htail hrow'
  have heq : coarseLoss D s d lam (Real.exp (-lam)) =
      (fun l => ((remainder (table a b) cut).map (fun r =>
        lossCoeff lam (Real.exp (-lam)) (idx r)*(l (idx r):ℝ))).sum+
      ∑ j ∈ range h,lossCoeff lam (Real.exp (-lam)) (i0+j)*(l (i0+j):ℝ)) := by
    funext l
    exact coarseLoss_eq_table_tail D s d lam _ a b cut hcut1 hcut4 hdepth l
  rw [←heq] at hh
  have hr : 0<Real.sqrt ((m:ℝ)*lam) :=
    Real.sqrt_pos.2 (mul_pos (by exact_mod_cast hm) hl)
  have hmul := (div_le_iff₀ hr).1 hh
  simpa only [mul_comm] using hmul

lemma coarseLoss_nonneg (D s d : ℕ) (lam : ℝ) (hl : 0<lam) (l : ℕ → ℕ) :
    0≤coarseLoss D s d lam (Real.exp (-lam)) l := by
  unfold coarseLoss
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg
    (lossCoeff_nonneg lam _ hl.le (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith)) _)
    (Nat.cast_nonneg _)

/-- The none branch after the complete literal carry decomposition.
No hdom, hF, hH or hH1 is a premise. The only remaining inputs are
row soundness, interval floors and the deterministic pivot/depth
alignment. The actual dependent joint law is unchanged. -/
theorem actual_unbounded_dominator_with_carry (D m s p d : ℕ) (lam : ℝ)
    (hl : 0<lam) (hm : 0<m) (a b N : ℚ) (cut : ℕ)
    (hcut1 : 1≤cut) (hcut4 : cut≤4)
    (hrt : 0<(sqrtDown N:ℝ)) (hroot : (sqrtDown N:ℝ)≤Real.sqrt ((m:ℝ)*lam))
    (hsp : s=0 ∨ p=0) (hlen : p+d=cut+13)
    (hdepth : s+d+(19-(cut+13))≤D)
    (hs : s=0 ∨ scaleAt lam s≤1/4096)
    (htail : 64≤scaleAt lam (s+d+(19-(cut+13))))
    (hr : ∀ r∈selected (table a b) cut,0≤r.rho ∧ r.rho<1)
    (hK : ∀ i<d,levelRow (s+i) m≤K (uterms (table a b) cut m) (p+i))
    (hR : ∀ i<d,rho (levelTilt (s+i) (Real.exp (-lam)))≤
      R (uterms (table a b) cut m) (p+i))
    (hrow : ∀ i<d,lossCoeff lam (Real.exp (-lam)) (s+i)≤weight a b (p+i))
    (hcoarseRow : ∀ j<19-(cut+13),
      0<(row a b (cut+13+j)).tl ∧
      ((row a b (cut+13+j)).tl:ℝ)≤scaleAt lam (s+d+j) ∧
      scaleAt lam (s+d+j)≤((row a b (cut+13+j)).tu:ℝ) ∧
      ((row a b (cut+13+j)).pl:ℝ)≤SmallTilt.prob
        (levelTilt (s+d+j) (Real.exp (-lam))) ∧
      lossCoeff lam (Real.exp (-lam)) (s+d+j)≤weight a b (cut+13+j)) :
    let z := Real.exp (-lam)
    let q := dominator (table a b) N cut 4 none
    let n := (m:ℝ)*lam
    actualNorm D m z (fun l => lam*meanLoss D z l-4)/Real.sqrt n≤(q.1:ℝ) ∧
    jointExpect D m m 0 z (fun l => max 0 (lam*meanLoss D z l-4))/Real.sqrt n≤(q.2.1:ℝ) ∧
    actualNorm D m z (fun l => max 0 (lam*meanLoss D z l-4))/Real.sqrt n≤(q.2.2:ℝ) := by
  let z := Real.exp (-lam)
  have hz : 0<z := Real.exp_pos _
  have hz1 : z≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have ha : ∀ r∈table a b,0≤r.ac := by
    intro r h
    rcases List.mem_map.mp h with ⟨j,_,rfl⟩
    exact le_max_left _ _
  have hlen' : p+d=(uterms (table a b) cut m).length := by
    unfold uterms
    rw [List.length_map,selected_table a b cut hcut1 hcut4,List.length_map,List.length_range,hlen]
  have h2 := actual_coarseLoss_payment D m s d lam hl hm a b N cut hcut1 hcut4 false
    hrt hroot hdepth htail hcoarseRow
  have h1 := actual_coarseLoss_payment D m s d lam hl hm a b N cut hcut1 hcut4 true
    hrt hroot hdepth htail hcoarseRow
  exact actual_unbounded_dominator_budget D m s p d lam z ((m:ℝ)*lam) hl.le hz hz1
    (by omega) (table a b) N cut hrt hroot ha hr hlen' hK hR
    (fineResidual a b cut s lam z) (coarseLoss D s d lam z)
    (fineResidual_nonneg a b cut s lam hl hcut1 hcut4)
    (coarseLoss_nonneg D s d lam hl)
    (fun l _ => actual_none_hdom D m s p d lam z a b cut hcut1 hcut4 hsp hlen
      (by omega) hrow l)
    (actual_fine_residual_payment D m s lam hl a b cut hcut1 hcut4 (by omega) hs)
    (by simpa [lossMoment] using h2) (by simpa [lossMoment] using h1)

#print axioms coarseLoss_eq_table_tail
#print axioms actual_coarseLoss_payment
#print axioms actual_unbounded_dominator_with_carry

end
end Swarm.BBFM7.LiteralCarryNoneEndpoint
