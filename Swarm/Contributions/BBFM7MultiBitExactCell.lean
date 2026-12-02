import Swarm.Contributions.BBFM7MultiBitCellTransport

/-! Exact physical endpoint choices remove the separate deterministic
ratio/probability/score guards from the stochastic theorem itself.
Rational interval arithmetic may enclose these exact expressions, but
no rounded comparison distribution is assumed in this endpoint. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.MultiBitMoments
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
noncomputable section

def exactRatio (lo : ℝ) (i : ℕ) : ℝ := rho (levelTilt i lo)
def exactProb (z : ℝ) (i : ℕ) : ℝ := probability (levelTilt i z)

/-- The real normalized bound has only the physical cell endpoints,
the row band's lower bound, and a chosen prefix length. -/
def exactUnboundedBudget (M h : ℕ) (lo hi : ℝ) : ℝ :=
  let r := exactRatio lo
  let C := scoreCell lo hi
  let F := varBound h C (rowVar r)+(max 0 (meanBound h C (rowMean r)-4/(1-lo)))^2
  Real.sqrt F/Real.sqrt (M:ℝ)+
    (∑ j ∈ range (9-h), rowNorm M (exactProb lo (h+j))
      (exactProb hi (h+j)) (C (h+j)) (h+j))+1/10^9

def exactCappedBudget (M U h : ℕ) (lo hi : ℝ) : ℝ :=
  let r := exactRatio lo
  let C := scoreCell lo hi
  let F := rewardVar h U (rowSurvival r) C+
    (max 0 (rewardMean h U (rowSurvival r) C-4/(1-lo)))^2
  Real.sqrt F/Real.sqrt (M:ℝ)+
    (∑ j ∈ range (9-h), rowNormCap M U (exactProb lo (h+j))
      (exactProb hi (h+j)) (C (h+j)) (h+j))+1/10^9

/-- Unconditional *moment* payment on any physical moderate cell.
There is no input about the original path law and no arithmetic
acceptance Boolean. The explicit scalar budget still needs to be
paid in the Fourier integral comparison. -/
theorem exact_cell_unbounded (m M h t : ℕ) (lo hi z : ℝ)
    (hm : M ≤ m) (hM : 0 < M) (hh : h ≤ 9)
    (hlo : 0 < lo) (hlz : lo ≤ z) (hzh : z ≤ hi) (hhi : hi ≤ 8/9) :
    let A := exactUnboundedBudget M h lo hi
    let S := 4/(1-z)
    jointExpect (9+t) m m 0 z (fun l => max 0 (meanLoss (9+t) z l-S)) ≤
      Real.sqrt (m:ℝ)*A ∧
    jointExpect (9+t) m m 0 z (fun l =>
      max 0 (meanLoss (9+t) z l*(meanLoss (9+t) z l-2*S))) ≤ (m:ℝ)*A^2 := by
  have hlo1 : lo ≤ 1 := by linarith
  have hz : 0 < z := hlo.trans_le hlz
  have hz1 : z ≤ 1 := by linarith
  have hhi1 : hi ≤ 1 := by linarith
  have hr : ∀ i, 0 ≤ exactRatio lo i ∧ exactRatio lo i ≤ 1 := by
    intro i
    exact ⟨rho_nonneg _, (rho_lt_one _ (levelTilt_range i lo hlo hlo1).1).le⟩
  have hstrict : ∀ i < h, exactRatio lo i < 1 := fun i _ =>
    rho_lt_one _ (levelTilt_range i lo hlo hlo1).1
  have hC : ∀ i, 0 ≤ scoreCell lo hi i := fun i =>
    (score_nonneg z hz hz1 i).trans (scoreCoeff_cell lo hi z i hlo hlz hzh hhi1)
  exact actual_cell_unbounded m M h t lo hi z (exactRatio lo) (scoreCell lo hi)
    (exactProb lo) (exactProb hi) hm hM hh hlo hlz hzh hhi hr (fun _ => le_rfl)
    hstrict hC (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

/-- The bounded-row endpoint has the same guard-free physical domain,
and exact finite capped moments instead of geometric completion. -/
theorem exact_cell_capped (m M U h t : ℕ) (lo hi z : ℝ)
    (hm : M ≤ m) (hM : 0 < M) (hmU : m ≤ U) (hh : h ≤ 9)
    (hlo : 0 < lo) (hlz : lo ≤ z) (hzh : z ≤ hi) (hhi : hi ≤ 8/9) :
    let A := exactCappedBudget M U h lo hi
    let S := 4/(1-z)
    jointExpect (9+t) m m 0 z (fun l => max 0 (meanLoss (9+t) z l-S)) ≤
      Real.sqrt (m:ℝ)*A ∧
    jointExpect (9+t) m m 0 z (fun l =>
      max 0 (meanLoss (9+t) z l*(meanLoss (9+t) z l-2*S))) ≤ (m:ℝ)*A^2 := by
  have hlo1 : lo ≤ 1 := by linarith
  have hz : 0 < z := hlo.trans_le hlz
  have hz1 : z ≤ 1 := by linarith
  have hhi1 : hi ≤ 1 := by linarith
  have hr : ∀ i, 0 ≤ exactRatio lo i ∧ exactRatio lo i ≤ 1 := by
    intro i
    exact ⟨rho_nonneg _, (rho_lt_one _ (levelTilt_range i lo hlo hlo1).1).le⟩
  have hC : ∀ i, 0 ≤ scoreCell lo hi i := fun i =>
    (score_nonneg z hz hz1 i).trans (scoreCoeff_cell lo hi z i hlo hlz hzh hhi1)
  exact actual_cell_capped m M U h t lo hi z (exactRatio lo) (scoreCell lo hi)
    (exactProb lo) (exactProb hi) hm hM hmU hh hlo hlz hzh hhi hr (fun _ => le_rfl)
    hC (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

end
#print axioms exact_cell_unbounded
#print axioms exact_cell_capped
end Swarm.BBFM7.MultiBitMoments
