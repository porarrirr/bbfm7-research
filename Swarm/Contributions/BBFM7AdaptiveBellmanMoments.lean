import Swarm.Contributions.BBFM7BellmanSourceCore
import Swarm.Contributions.BBFM7AdaptiveBellmanRounding
import Swarm.Contributions.BBFM7OuterDependentMoments

/-! Literal-source moments for the ten adaptive physical cells of #507.
The count checker is applied to the scaled upper rows of the actual
signed carry Bellman recursion, not to an independent lag model. -/
namespace Swarm.BBFM7.AdaptiveBellmanMoments
open BellmanSourceCountCore BellmanSourceCore AdaptiveBellmanRounding
open SignedCarryBellman
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open OuterDependentMoments
noncomputable section

local notation "G" => (BellmanExactBreakpoints.scale:ℝ)

private lemma cell_base (m j : ℕ) (z : ℝ)
    (hm : 2048≤m) (hz : 0≤z)
    (hl : (BellmanExactBreakpoints.left j:ℝ)/288≤z)
    (hN : 49≤(m:ℝ)*z) :
    (BellmanExactBreakpoints.baseNum j:ℝ)/288≤(m:ℝ)*z := by
  have hmR : (2048:ℝ)≤m := by exact_mod_cast hm
  have hh := mul_le_mul_of_nonneg_right hmR hz
  have hL := (div_le_iff₀ (by norm_num : (0:ℝ)<288)).mp hl
  have hL' := mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ)≤2048)
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<288)).2
  unfold BellmanExactBreakpoints.baseNum
  rw [Nat.cast_max]
  push_cast
  apply max_le
  · linarith only [hN]
  · nlinarith only [hh,hL']

/-- The actual root-weighted centered square on a continuous physical cell.
There is no acceptance Boolean, assumed tail budget, independent-lag
condition, or upper bound on the row size in this statement. -/
theorem actual_adaptive_square (d m j : ℕ) (z : ℝ)
    (hm : 2048≤m) (hj : j<10)
    (hz : 0<z)
    (hl : (BellmanExactBreakpoints.left j:ℝ)/288≤z)
    (hu : z≤(BellmanExactBreakpoints.right j:ℝ)/288)
    (hN : 49≤(m:ℝ)*z) :
    jointExpect (d+6) m m 0 z
      (fun l => polarQ z^(l 0)*(meanLoss (d+6) z l-1)^2)≤
      (32/31:ℝ)*(D j)^2*((m:ℝ)*z) := by
  let Z : ℚ := (BellmanExactBreakpoints.right j:ℚ)/288
  let N := (m:ℝ)*z
  let T := Real.sqrt N
  let xs := prefixRows 6 d m z 1
  let ys := literalRows d (m/64) z 64
  let cap := (rows Z).map (fun r => realRow r N)
  let rounded := (BellmanExactBreakpoints.rows j).map (fun r => roundedRow r N)
  let S := 1+correction (d+6) m z
  let C := (BellmanExactBreakpoints.baseScaled (BellmanExactBreakpoints.rows j):ℝ)/G-1
  have hZ : z≤(Z:ℝ) := by
    dsimp only [Z]
    push_cast
    exact hu
  have hZ1 : (Z:ℝ)≤1/3 := by
    have hh : (BellmanExactBreakpoints.right j:ℝ)≤96 := by exact_mod_cast right_le j hj
    dsimp only [Z]
    push_cast
    linarith only [hh]
  have hz1 : z≤1/3 := hZ.trans hZ1
  have hZ0 : 0≤(Z:ℝ) := hz.le.trans hZ
  have hN0 : 0<N := by dsimp [N]; linarith only [hN]
  have hTsq : T^2=N := Real.sq_sqrt hN0.le
  have hT : 7≤T := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0<7+T by dsimp [T]; positivity)
    dsimp [N] at hTsq
    nlinarith only [hh,hTsq,hN]
  have hs := literal_split 6 d m 1 z
  change literalRows (d+6) m z 1=xs++ys at hs
  have hdom := prefix_dom 6 d m m 1 z Z (by decide) (by simp) hz hZ hZ1
  change List.Forall₂ rowLE xs cap at hdom
  have hround := rounded_rows j hj N hN0.le
  change List.Forall₂ rowLE cap rounded at hround
  have hdom' := list_rowLE_trans hdom hround
  have hx : goodRows xs := prefix_good 6 d m 1 z hz (by linarith only [hz1])
  have hy : goodRows ys := literal_good d (m/64) 64 z hz (by linarith only [hz1])
  have htail := six_tail d m z T hz hz1 hT hTsq.symm
  have hU : sumU xs≤40*T := by
    have hh := (sumU_mono hdom).trans (sixU Z N hZ0 hZ1)
    linarith only [hh,hT]
  have hC := correction_le_rows (d+6) m 1 z hz (by linarith only [hz1])
  simp only [Nat.cast_one,pow_one,one_mul,hs,sumB_append] at hC
  have hB := sumB_mono hdom'
  have hBase := base_scaled_eq (BellmanExactBreakpoints.rows j) N
  change _=1+sumB rounded+1/G at hBase
  have hpad : (1:ℝ)/10^12≤1/G := by norm_num [BellmanExactBreakpoints.scale]
  have hS : 1≤S := by
    dsimp [S]
    linarith only [correction_nonneg (d+6) m z hz (by linarith only [hz1])]
  have hSC : S≤1+C := by
    dsimp only [S,C]
    linarith only [hC,hB,htail.2.2,hBase,hpad]
  have hpay := tail_payment xs ys S C T hx hy hS hSC hT hU htail.1 htail.2.1
  have hscore := literal_score (d+6) m 1 z S (by decide)
  simp only [Nat.cast_one,pow_one,one_mul,one_pow,hs,qAt,ite_true] at hscore
  have hsm := score_mono hdom' hx 1 1 le_rfl
  have hbase : (BellmanExactBreakpoints.baseNum j:ℝ)/288≤N :=
    cell_base m j z hm hz.le hl hN
  have hphysical := BellmanExactBreakpoints.physical_count j hj N hbase
  have hscaled := scaled_total (BellmanExactBreakpoints.rows j) N
  change ((BellmanExactBreakpoints.baseScaled (BellmanExactBreakpoints.rows j):ℝ)/G)^2+
    score rounded 1=BellmanExactBreakpoints.total (BellmanExactBreakpoints.rows j) N/G^2 at hscaled
  have hnormalized := div_le_div_of_nonneg_right hphysical (sq_nonneg G)
  have hSlope := slope_eq j hj
  have hbudget : (BellmanExactBreakpoints.slope j:ℝ)*N/G^2+N/10^9=(D j)^2*N := by
    calc
      _=((BellmanExactBreakpoints.slope j:ℝ)/G^2+1/10^9)*N := by ring
      _=_ := by rw [hSlope]
  have hCe : (1+C)^2=((BellmanExactBreakpoints.baseScaled (BellmanExactBreakpoints.rows j):ℝ)/G)^2 := by
    dsimp only [C]
    ring
  have htotal : S^2+extra (d+6) m z (polarQ z) S≤(D j)^2*N := by
    rw [←hscore]
    rw [hCe] at hpay
    nlinarith only [hpay,hsm,hscaled,hnormalized,hbudget,hTsq]
  have hq := q_valid 1 z hz
  simp only [qAt,ite_true] at hq
  have h := actual_root_weighted_square (d+5) m z (polarQ z) 1 hz (by linarith only [hz1])
    (by linarith only [hq.1]) hq.2
  change _≤rootMass m m 0 z (polarQ z)*(S^2+extra (d+6) m z (polarQ z) S) at h
  have hmass := (rootMass_le m m 0 z (polarQ z) le_rfl hz hq.1 hq.2).trans (root_mass_ratio z hz)
  have hsq0 : 0≤S^2+extra (d+6) m z (polarQ z) S := by
    rw [←hscore]
    have hg := literal_good (d+6) m 1 z hz (by linarith only [hz1])
    rw [hs] at hg
    exact add_nonneg (sq_nonneg _) (score_nonneg _ _ hg)
  exact (h.trans (mul_le_mul hmass htotal hsq0 (by norm_num))).trans_eq (by ring)

/-- The root weight is precisely the one used in the polar comparison. -/
theorem polarQ_eq (z : ℝ) (hz : 0<z) :
    polarQ z=1/(1-variance (probability z)/16) := by
  have h := rho_prob z hz
  change rho z=1-2*probability z*(1-probability z) at h
  unfold polarQ variance
  rw [h]
  ring

theorem literal_root_mass (d m : ℕ) (z : ℝ) (hz : 0≤z) :
    jointExpect (d+1) m m 0 z (fun l => polarQ z^(l 0)) =
      rootMass m m 0 z (polarQ z) := by
  rw [joint_marginal (d+1) 0 m m 0 (by omega) le_rfl z hz]
  change conditional m m 0 z (fun i => polarQ z^i)=_
  unfold conditional rootMass
  simp only [Nat.sub_self,Nat.zero_add,Nat.sub_zero]
  congr 1
  unfold weighted
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- All three moments on the original finite dependent distribution,
with the same positive root weight for each payoff. -/
theorem actual_adaptive_three_moments (d m j : ℕ) (z : ℝ)
    (hm : 2048≤m) (hj : j<10)
    (hz : 0<z)
    (hl : (BellmanExactBreakpoints.left j:ℝ)/288≤z)
    (hu : z≤(BellmanExactBreakpoints.right j:ℝ)/288)
    (hN : 49≤(m:ℝ)*z) :
    let N := (m:ℝ)*z
    let E := jointExpect (d+6) m m 0 z
    let W := fun l : ℕ → ℕ => polarQ z^(l 0)
    let L := fun l : ℕ → ℕ => meanLoss (d+6) z l-1
    E W≤32/31 ∧
    E (fun l => W l*(L l)^2)≤(32/31:ℝ)*(D j)^2*N ∧
    E (fun l => W l*max 0 (L l))≤(32/31:ℝ)*(D j)*Real.sqrt N := by
  intro N E W L
  have hN0 : 0<N := by dsimp [N]; linarith only [hN]
  let a := (D j)*Real.sqrt N
  have ha : 0<a := mul_pos (D_pos j hj) (Real.sqrt_pos.2 hN0)
  have ha2 : a^2=(D j)^2*N := by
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
  have hA : E g≤(32/31:ℝ)*a^2 := by
    rw [ha2, ← mul_assoc]
    exact actual_adaptive_square d m j z hm hj hz hl hu hN
  have hpoint (l : ℕ → ℕ) : (2*a)*f l≤g l+a^2*W l := by
    have hW : 0≤W l := by
      dsimp [W]
      exact pow_nonneg (by linarith only [hq.1]) _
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
  have hL : E (fun l => (2*a)*f l) = (2*a)*E f := joint_scale (d+6) m m 0 le_rfl z hz.le _ _
  have hR : E (fun l => g l + a^2*W l) = E g + a^2*E W := by
    have hlin := joint_linear (d+6) m m 0 le_rfl z hz.le g W 1 (a^2) 0
    simpa [one_mul, add_zero] using hlin
  change E (fun l => (2*a)*f l) ≤ E (fun l => g l + a^2*W l) at hE
  rw [hL, hR] at hE
  change (2*a)*E f≤E g+a^2*E W at hE
  have hB : E f≤(32/31:ℝ)*a := by
    have h := mul_le_mul_of_nonneg_left hM (sq_nonneg a)
    have hh : (2*a)*E f≤(2*a)*((32/31:ℝ)*a) := by nlinarith only [hA,hE,h]
    exact le_of_mul_le_mul_left hh (show 0<2*a by positivity)
  rw [ha2, ← mul_assoc] at hA
  exact ⟨hM,hA,by simpa only [f,a,mul_assoc] using hB⟩

/-- The exact shift-one reference coordinates used by the original
source Fourier curvature problem, with the adverse sign retained. -/
theorem actual_shift_one_moments (d m j k : ℕ) (z : ℝ)
    (hm : 2048≤m) (hj : j<10) (hz : 0<z)
    (hl : (BellmanExactBreakpoints.left j:ℝ)/288≤z)
    (hu : z≤(BellmanExactBreakpoints.right j:ℝ)/288)
    (hN : 49≤(m:ℝ)*z)
    (hk : (k:ℝ)=refMean (d+6) m z-1) :
    let N := (m:ℝ)*z
    let E := jointExpect (d+6) m m 0 z
    let W := fun l : ℕ → ℕ => (1/(1-variance (probability z)/16))^(l 0)
    E W≤32/31 ∧
    E (fun l => W l*(refMean (d+6) m z-meanLoss (d+6) z l-(k:ℝ))^2)≤
      (32/31:ℝ)*(D j)^2*N ∧
    E (fun l => W l*max 0 ((k:ℝ)+meanLoss (d+6) z l-refMean (d+6) m z))≤
      (32/31:ℝ)*D j*Real.sqrt N := by
  have h := actual_adaptive_three_moments d m j z hm hj hz hl hu hN
  simp only [polarQ_eq z hz] at h
  intro N E W
  have hs (l : ℕ → ℕ) :
      (refMean (d+6) m z-meanLoss (d+6) z l-(k:ℝ))^2=
        (meanLoss (d+6) z l-1)^2 := by rw [hk]; ring
  have ha (l : ℕ → ℕ) :
      (k:ℝ)+meanLoss (d+6) z l-refMean (d+6) m z=meanLoss (d+6) z l-1 := by rw [hk]; ring
  simp only [hs,ha]
  exact h

/-- The finite physical partition is a cover of the full continuous
tilt domain, including all cell boundaries. -/
theorem adaptive_cover (z : ℝ) (hz : 0<z) (hz1 : z≤1/3) :
    ∃ j : ℕ, j<10 ∧ (BellmanExactBreakpoints.left j:ℝ)/288≤z ∧
      z≤(BellmanExactBreakpoints.right j:ℝ)/288 := by
  by_cases h0 : z≤(4:ℝ)/288
  · exact ⟨0,by decide,by simpa [BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries] using hz.le,
      by simpa [BellmanExactBreakpoints.right,BellmanExactBreakpoints.boundaries] using h0⟩
  by_cases h1 : z≤(9:ℝ)/288
  · exact ⟨1,by decide,by simpa [BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries] using (le_of_not_ge h0),
      by simpa [BellmanExactBreakpoints.right,BellmanExactBreakpoints.boundaries] using h1⟩
  by_cases h2 : z≤(19:ℝ)/288
  · exact ⟨2,by decide,by simpa [BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries] using (le_of_not_ge h1),
      by simpa [BellmanExactBreakpoints.right,BellmanExactBreakpoints.boundaries] using h2⟩
  by_cases h3 : z≤(41:ℝ)/288
  · exact ⟨3,by decide,by simpa [BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries] using (le_of_not_ge h2),
      by simpa [BellmanExactBreakpoints.right,BellmanExactBreakpoints.boundaries] using h3⟩
  by_cases h4 : z≤(56:ℝ)/288
  · exact ⟨4,by decide,by simpa [BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries] using (le_of_not_ge h3),
      by simpa [BellmanExactBreakpoints.right,BellmanExactBreakpoints.boundaries] using h4⟩
  by_cases h5 : z≤(66:ℝ)/288
  · exact ⟨5,by decide,by simpa [BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries] using (le_of_not_ge h4),
      by simpa [BellmanExactBreakpoints.right,BellmanExactBreakpoints.boundaries] using h5⟩
  by_cases h6 : z≤(75:ℝ)/288
  · exact ⟨6,by decide,by simpa [BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries] using (le_of_not_ge h5),
      by simpa [BellmanExactBreakpoints.right,BellmanExactBreakpoints.boundaries] using h6⟩
  by_cases h7 : z≤(83:ℝ)/288
  · exact ⟨7,by decide,by simpa [BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries] using (le_of_not_ge h6),
      by simpa [BellmanExactBreakpoints.right,BellmanExactBreakpoints.boundaries] using h7⟩
  by_cases h8 : z≤(90:ℝ)/288
  · exact ⟨8,by decide,by simpa [BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries] using (le_of_not_ge h7),
      by simpa [BellmanExactBreakpoints.right,BellmanExactBreakpoints.boundaries] using h8⟩
  refine ⟨9,by decide,?_,?_⟩
  · simpa [BellmanExactBreakpoints.left,BellmanExactBreakpoints.boundaries] using (le_of_not_ge h8)
  · have hh : (96:ℝ)/288=1/3 := by norm_num
    rw [show BellmanExactBreakpoints.right 9=96 by decide]
    push_cast
    simpa only [hh] using hz1

end
end Swarm.BBFM7.AdaptiveBellmanMoments

#print axioms Swarm.BBFM7.AdaptiveBellmanMoments.actual_adaptive_square
#print axioms Swarm.BBFM7.AdaptiveBellmanMoments.actual_adaptive_three_moments
#print axioms Swarm.BBFM7.AdaptiveBellmanMoments.actual_shift_one_moments
