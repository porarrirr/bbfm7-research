import Swarm.Contributions.BBFM7BellmanSourceEnvelope
import Swarm.Contributions.BBFM7BellmanPolarCells0
import Swarm.Contributions.BBFM7BellmanPolarCells1
import Swarm.Contributions.BBFM7BellmanPolarCells2
import Swarm.Contributions.BBFM7BellmanPolarCells3

/-! Actual source moment budgets for all accepted physical cells.
The signed first moment is paid from the same root-reweighted square,
not from an independent law or another stochastic premise. -/
namespace Swarm.BBFM7.BellmanPolarReplay
open BellmanCount BellmanSource SignedCarryBellman
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
noncomputable section

theorem allD : (List.range 32).all checkD=true := by
  simp [List.range_succ,d0_checked,d1_checked,d2_checked,d3_checked,d4_checked,d5_checked,d6_checked,d7_checked,d8_checked,d9_checked,d10_checked,d11_checked,d12_checked,d13_checked,d14_checked,d15_checked,d16_checked,d17_checked,d18_checked,d19_checked,d20_checked,d21_checked,d22_checked,d23_checked,d24_checked,d25_checked,d26_checked,d27_checked,d28_checked,d29_checked,d30_checked,d31_checked]
theorem allMargins : (List.range 32).all checkMargin=true := by
  simp [List.range_succ,margin0_checked,margin1_checked,margin2_checked,margin3_checked,margin4_checked,margin5_checked,margin6_checked,margin7_checked,margin8_checked,margin9_checked,margin10_checked,margin11_checked,margin12_checked,margin13_checked,margin14_checked,margin15_checked,margin16_checked,margin17_checked,margin18_checked,margin19_checked,margin20_checked,margin21_checked,margin22_checked,margin23_checked,margin24_checked,margin25_checked,margin26_checked,margin27_checked,margin28_checked,margin29_checked,margin30_checked,margin31_checked]
theorem D_cell (j : ℕ) (hj : j<32) :
    0<D j ∧ squaredBudget j≤(D j)^2 :=
  checkD_sound j (List.all_eq_true.mp allD j (List.mem_range.mpr hj))

theorem polarQ_eq (z : ℝ) (hz : 0<z) :
    polarQ z=1/(1-variance (probability z)/16) := by
  have h := rho_prob z hz
  change rho z=1-2*probability z*(1-probability z) at h
  unfold polarQ variance
  rw [h]
  ring

theorem literal_root_mass (d m : ℕ) (z : ℝ) (_hz : 0≤z) :
    jointExpect (d+1) m m 0 z (fun l => polarQ z^(l 0)) =
      rootMass m m 0 z (polarQ z) := by
  rw [jointExpect]
  have he : (fun l => jointExpect d (m/2) ((m-l)/2) 0 (z^2)
      (fun t => polarQ z^((consLag l t) 0)))=(fun l => polarQ z^l) := by
    funext l
    change jointExpect d (m/2) ((m-l)/2) 0 (z^2) (fun _ => polarQ z^l) = polarQ z^l
    exact joint_const d (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z) _
  rw [he]
  unfold conditional rootMass
  simp only [Nat.sub_self,Nat.zero_add,Nat.sub_zero]
  congr 1
  unfold weighted
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The three exact moments in #462 at shift one. Every hypothesis is
a physical domain bound. No externally supplied moment inequality or
acceptance Boolean appears in the statement. -/
theorem actual_cell_three_moments (d m j : ℕ) (z : ℝ)
    (hm : 2048≤m) (hj : j<32)
    (hz : 0<z) (hl : (j:ℝ)/96≤z) (hu : z≤((j+1:ℕ):ℝ)/96)
    (hN : 49≤(m:ℝ)*z) :
    let N := (m:ℝ)*z
    let E := jointExpect (d+6) m m 0 z
    let W := fun l : ℕ → ℕ => polarQ z^(l 0)
    let L := fun l : ℕ → ℕ => meanLoss (d+6) z l-1
    E W≤32/31 ∧
    E (fun l => W l*(L l)^2)≤(32/31:ℝ)*(D j:ℝ)^2*N ∧
    E (fun l => W l*max 0 (L l))≤(32/31:ℝ)*(D j:ℝ)*Real.sqrt N := by
  intro N E W L
  have hD := D_cell j hj
  have hD0 : 0<(D j:ℝ) := by exact_mod_cast hD.1
  have hD2 : (squaredBudget j:ℝ)≤(D j:ℝ)^2 := by exact_mod_cast hD.2
  have hN0 : 0<N := by dsimp [N]; linarith
  let a := (D j:ℝ)*Real.sqrt N
  have ha : 0<a := mul_pos hD0 (Real.sqrt_pos.2 hN0)
  have ha2 : a^2=(D j:ℝ)^2*N := by
    dsimp [a]
    rw [mul_pow,Real.sq_sqrt hN0.le]
  have hq := q_valid 1 z hz
  simp only [qAt,ite_true] at hq
  have hM : E W≤32/31 := by
    dsimp [E,W]
    change jointExpect ((d+5)+1) m m 0 z (fun l => polarQ z^(l 0))≤32/31
    rw [literal_root_mass (d+5) m z hz.le]
    exact (rootMass_le m m 0 z (polarQ z) le_rfl hz hq.1 hq.2).trans (root_mass_ratio z hz)
  let g := fun l => W l*(L l)^2
  let f := fun l => W l*max 0 (L l)
  have hA0 := actual_cell_square d m j z hm hj hz hl hu hN
  have hA : E g≤(32/31:ℝ)*a^2 := by
    rw [ha2]
    have h := mul_le_mul_of_nonneg_right hD2 hN0.le
    dsimp [E,g,W,L,N] at *
    nlinarith only [hA0,h]
  have hpoint (l : ℕ → ℕ) : (2*a)*f l≤g l+a^2*W l := by
    have hW : 0≤W l := by dsimp [W]; exact pow_nonneg (by linarith [hq.1]) _
    have hh : 2*a*max 0 (L l)≤(L l)^2+a^2 := by
      by_cases h : 0≤L l
      · rw [max_eq_right h]
        nlinarith only [sq_nonneg (L l-a)]
      · rw [max_eq_left (le_of_not_ge h),mul_zero]
        positivity
    dsimp [f,g]
    nlinarith only [mul_le_mul_of_nonneg_left hh hW]
  have hE := joint_mono (d+6) m m 0 le_rfl z hz.le
    (fun l => (2*a)*f l) (fun l => g l+a^2*W l) hpoint
  rw [joint_scale (d+6) m m 0 le_rfl z hz.le,
    joint_add (d+6) m m 0 le_rfl z hz.le,
    joint_scale (d+6) m m 0 le_rfl z hz.le] at hE
  change (2*a)*E f≤E g+a^2*E W at hE
  have hB : E f≤(32/31:ℝ)*a := by
    have h := mul_le_mul_of_nonneg_left hM (sq_nonneg a)
    have hh : (2*a)*E f≤(2*a)*((32/31:ℝ)*a) := by nlinarith only [hA,hE,h]
    exact le_of_mul_le_mul_left hh (show 0<2*a by positivity)
  rw [ha2] at hA
  exact ⟨hM,by simpa only [g,mul_assoc] using hA,
    by simpa only [f,a,mul_assoc] using hB⟩

end
end Swarm.BBFM7.BellmanPolarReplay
