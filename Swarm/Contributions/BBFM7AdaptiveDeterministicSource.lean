import Swarm.Contributions.BBFM7AdaptiveDeterministicCell
import Swarm.Contributions.BBFM7ExactPolarBudget

/-!
Put the actual floor capacities back into the normalized budgets.
The identities use the same variance, probability and dyadic level
definitions as the verified source path construction in #410.
-/
namespace Swarm.BBFM7.AdaptiveDeterministicBudget
open Finset
open SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open scoped BigOperators

noncomputable section

theorem floor_upper (m i : ℕ) :
    (levelRow i m:ℝ)*(W i:ℝ) ≤ (m:ℝ) := by
  rw [levelRow_div]
  unfold W
  exact_mod_cast Nat.div_mul_le_self m (2^i)

theorem floor_lower (m i : ℕ) (hm : 2048≤m) :
    (m:ℝ)*(1-(W i:ℝ)/2048) ≤ (levelRow i m:ℝ)*(W i:ℝ) := by
  have hw : 0<W i := by unfold W; positivity
  have hmod := Nat.mod_lt m hw
  have hdiv := Nat.mod_add_div m (W i)
  have hmod' : ((m%W i:ℕ):ℝ) < (W i:ℝ) := by exact_mod_cast hmod
  have hdiv' : ((m%W i:ℕ):ℝ)+(W i:ℝ)*((m/W i:ℕ):ℝ)=(m:ℝ) := by
    exact_mod_cast hdiv
  have hm' : (2048:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hmul := mul_le_mul_of_nonneg_right hm' (show 0 ≤ (W i:ℝ)/2048 by positivity)
  rw [levelRow_div]
  change _ ≤ ((m/W i:ℕ):ℝ)*(W i:ℝ)
  nlinarith only [hmod',hdiv',hmul]

def sourceCost (f : ℝ → ℕ → ℝ) (d m : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range d, (levelRow i m:ℝ)*(W i:ℝ)*z*f z (W i)

theorem sourceCost_upper (f : ℝ → ℕ → ℝ) (d m : ℕ) (z : ℝ)
    (hz : 0 ≤ z) (hf : ∀ i, 0 ≤ f z (W i)) :
    sourceCost f d m z ≤ ((m:ℝ)*z)*(∑ i ∈ range d, f z (W i)) := by
  unfold sourceCost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_right (floor_upper m i)
    (mul_nonneg hz (hf i))
  nlinarith only [h]

theorem actual_variance_eq (d m : ℕ) (z : ℝ) (hz : 0≤z) :
    refVariance d m z = sourceCost vRow d m z := by
  unfold refVariance sourceCost
  apply Finset.sum_congr rfl
  intro i _
  have hc : (2:ℝ)^i = (W i:ℝ) := by simp [W]
  have hw : 0<W i := by unfold W; positivity
  rw [hc,levelTilt_pow]
  change 2*(levelRow i m:ℝ)*(W i:ℝ)^2*variance (probability (z^W i)) = _
  rw [variance_ratio z hz _ hw]
  unfold vRow
  ring

/-- The lower bound uses the actual floor error at the six retained
strides; dropping every remaining positive variance term is sound. -/
theorem rounded_variance_lower (j : Fin 10) (d m : ℕ) (z : ℝ)
    (hd : 6≤d) (hm : 2048≤m)
    (hlz : (cellLo j.val:ℝ)≤z) (hzu : z≤(cellHi j.val:ℝ)) :
    ((m:ℝ)*z)*
      (∑ i ∈ range 6, 2*(W i:ℝ)*(rlo j.val (W i):ℝ)*(1-(W i:ℝ)/2048))
      ≤ refVariance d m z := by
  have hz : 0≤z := (show 0≤(cellLo j.val:ℝ) by unfold cellLo; positivity).trans hlz
  rw [actual_variance_eq d m z hz]
  have hsum : ((m:ℝ)*z)*
      (∑ i ∈ range 6, 2*(W i:ℝ)*(rlo j.val (W i):ℝ)*(1-(W i:ℝ)/2048))
      ≤ sourceCost vRow 6 m z := by
    rw [Finset.mul_sum]
    unfold sourceCost
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hW : (W i:ℝ) ≤ 2048 := by
      interval_cases i <;> norm_num [W]
    have hc : 0≤(1-(W i:ℝ)/2048) := by linarith
    have hf := floor_lower m i hm
    have hR := (cell_ratio_cast j z hlz hzu (W i)).1
    have hR0 : 0≤ratio z (W i) := by unfold ratio; positivity
    have ha := mul_le_mul_of_nonneg_left hR
      (show 0≤(m:ℝ)*(1-(W i:ℝ)/2048) by positivity)
    have hb := mul_le_mul_of_nonneg_right hf hR0
    have hh := mul_le_mul_of_nonneg_right (ha.trans hb)
      (show 0≤2*z*(W i:ℝ) by positivity)
    unfold vRow
    nlinarith only [hh]
  apply hsum.trans
  unfold sourceCost
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd)
  intro i _ _
  unfold vRow ratio
  positivity

theorem rounded_variance_upper (j : Fin 10) (d m : ℕ) (z : ℝ)
    (hd : 6≤d)
    (hlz : (cellLo j.val:ℝ)≤z) (hzu : z≤(cellHi j.val:ℝ)) :
    refVariance d m z ≤ ((m:ℝ)*z)*
      ((∑ i ∈ range 6, 2*(W i:ℝ)*(rhi j.val (W i):ℝ))+1/10^12) := by
  have hz : 0≤z := (show 0≤(cellLo j.val:ℝ) by unfold cellLo; positivity).trans hlz
  have hu : (cellHi j.val:ℝ)≤1/3 := cellHi_real_le j
  rw [actual_variance_eq d m z hz]
  apply (sourceCost_upper vRow d m z hz (fun i => by unfold vRow ratio; positivity)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Finset.sum_range_add]
  apply add_le_add _ (deterministic_tail z hz (hzu.trans hu) n).1
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (cell_ratio_cast j z hlz hzu _).2 (by positivity)

/-- Independent copies of #462's actual deterministic costs, expressed
with the verified levelRow and levelTilt.  No failed #462 import. -/
def polarDen (p t : ℝ) : ℝ := 1-variance p*min 4 (t^2)
def polarCubic (p w : ℝ) : ℝ :=
  variance p*(1-2*p)*w^3/polarDen p (w*(1/4))
def polarQuartic (p w : ℝ) : ℝ :=
  variance p^2*w^4/(2*polarDen p (w*(1/4)))
def actualJ (d m : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range d, (levelRow i m:ℝ)*
    max (2*polarCubic (probability (levelTilt i z)) ((2:ℝ)^i))
      (polarCubic (probability ((levelTilt i z)^2)) (2*(2:ℝ)^i))
def actualQ (d m : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range d, 2*(levelRow i m:ℝ)*
    polarQuartic (probability (levelTilt i z)) ((2:ℝ)^i)

private lemma phase_id (z : ℝ) (hz : 0≤z) (w : ℕ) :
    1-2*probability (z^w)=phaseRatio z w := by
  unfold probability phaseRatio
  field_simp [show (1+z^w)≠0 by positivity]
  ring_nf

private lemma den_id (z : ℝ) (hz : 0≤z) (w : ℕ) (hw : 0<w) :
    polarDen (probability (z^w)) ((w:ℝ)*(1/4))=den z w := by
  unfold polarDen den
  rw [variance_ratio z hz w hw]
  congr 2
  ring

private lemma cubic_id (z : ℝ) (hz : 0≤z) (w : ℕ) (hw : 0<w) :
    polarCubic (probability (z^w)) (w:ℝ) =
      z*(w:ℝ)^3*(ratio z w*phaseRatio z w/den z w) := by
  unfold polarCubic
  rw [phase_id z hz w,den_id z hz w hw,variance_ratio z hz w hw]
  ring

private lemma quartic_id (z : ℝ) (hz : 0≤z) (w : ℕ) (hw : 0<w) :
    polarQuartic (probability (z^w)) (w:ℝ) =
      z*(w:ℝ)^4*(ratio z w*(z*ratio z w)/den z w)/2 := by
  unfold polarQuartic
  rw [den_id z hz w hw,variance_ratio z hz w hw]
  ring

theorem actual_cubic_eq (d m : ℕ) (z : ℝ) (hz : 0≤z) :
    actualJ d m z=sourceCost jRow d m z := by
  unfold actualJ sourceCost
  apply Finset.sum_congr rfl
  intro i _
  let w := W i
  have hc : (2:ℝ)^i = (w:ℝ) := by simp [w,W]
  have hw : 0<w := by unfold w W; positivity
  have hs : (z^w)^2=z^(2*w) := by rw [← pow_mul,mul_comm w 2]
  rw [hc,levelTilt_pow]
  change (levelRow i m:ℝ)*
    max (2*polarCubic (probability (z^w)) (w:ℝ))
      (polarCubic (probability ((z^w)^2)) (2*(w:ℝ))) = _
  rw [hs,cubic_id z hz w hw]
  have hc2 : (2:ℝ)*(w:ℝ)=((2*w:ℕ):ℝ) := by push_cast; rfl
  rw [hc2,cubic_id z hz (2*w) (by omega)]
  push_cast
  unfold jRow
  have hA : 2*(z*(w:ℝ)^3*(ratio z w*phaseRatio z w/den z w)) =
      (z*(w:ℝ)^3)*(2*ratio z w*phaseRatio z w/den z w) := by ring
  have hB : z*(2*(w:ℝ))^3*(ratio z (2*w)*phaseRatio z (2*w)/den z (2*w)) =
      (z*(w:ℝ)^3)*(8*ratio z (2*w)*phaseRatio z (2*w)/den z (2*w)) := by ring
  rw [hA,hB,← mul_max_of_nonneg _ _ (show 0≤z*(w:ℝ)^3 by positivity)]
  ring

theorem actual_quartic_eq (d m : ℕ) (z : ℝ) (hz : 0≤z) :
    actualQ d m z=sourceCost qRow d m z := by
  unfold actualQ sourceCost
  apply Finset.sum_congr rfl
  intro i _
  have hc : (2:ℝ)^i = (W i:ℝ) := by simp [W]
  rw [hc,levelTilt_pow]
  change 2*(levelRow i m:ℝ)*
    polarQuartic (probability (z^W i)) (W i:ℝ) = _
  rw [quartic_id z hz _ (by unfold W; positivity)]
  unfold qRow
  ring

theorem literal_angular_budgets (j : Fin 10) (d m : ℕ) (z : ℝ) (hd : 6≤d)
    (hlz : (cellLo j.val:ℝ)≤z) (hzu : z≤(cellHi j.val:ℝ)) :
    actualJ d m z ≤ ((m:ℝ)*z)*
      ((∑ i ∈ range 6, (Jhi j.val (W i):ℝ))+1/10^12) ∧
    actualQ d m z ≤ ((m:ℝ)*z)*
      ((∑ i ∈ range 6, (Qhi j.val (W i):ℝ))+1/10^12) := by
  have hz : 0≤z := (show 0≤(cellLo j.val:ℝ) by unfold cellLo; positivity).trans hlz
  have hu : (cellHi j.val:ℝ)≤1/3 := cellHi_real_le j
  have hz1 := hzu.trans hu
  have H := continuous_angular_costs j d z hd hlz hzu
  have hp (w : ℕ) : 0≤phaseRatio z w := by
    have h : z^w≤1 := by
      simpa using pow_le_pow_left₀ hz (show z≤1 by linarith) w
    unfold phaseRatio
    exact div_nonneg (by linarith) (by positivity)
  have hd0 (w : ℕ) (hw : 0<w) : 0≤den z w := by
    linarith only [den_ge z hz hz1 w hw]
  have hr (w : ℕ) : 0≤ratio z w := by unfold ratio; positivity
  have hJ (i : ℕ) : 0≤jRow z (W i) := by
    have hw : 0<W i := by unfold W; positivity
    unfold jRow
    apply mul_nonneg (sq_nonneg _)
    exact (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hr _)) (hp _))
      (hd0 _ hw)).trans (le_max_left _ _)
  have hQ (i : ℕ) : 0≤qRow z (W i) := by
    unfold qRow
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (hr _))
      (mul_nonneg hz (hr _))) (hd0 _ (by unfold W; positivity))
  rw [actual_cubic_eq d m z hz,actual_quartic_eq d m z hz]
  exact ⟨(sourceCost_upper jRow d m z hz hJ).trans
      (mul_le_mul_of_nonneg_left H.1 (by positivity)),
    (sourceCost_upper qRow d m z hz hQ).trans
      (mul_le_mul_of_nonneg_left H.2 (by positivity))⟩

/-- Exact #507 rational aggregates, on the physical #511 cells.
The quartic aggregate is twice the C4 ledger, including its tail pad. -/
def varianceLo (j : ℕ) : ℚ :=
  downQ (∑ i ∈ range 6, 2*(W i:ℚ)*rlo j (W i)*(1-(W i:ℚ)/2048))
def varianceHi (j : ℕ) : ℚ :=
  upQ ((∑ i ∈ range 6, 2*(W i:ℚ)*rhi j (W i))+1/10^12)
def cubicHi (j : ℕ) : ℚ :=
  (∑ i ∈ range 6, Jhi j (W i))+1/10^12
def quarticHi (j : ℕ) : ℚ :=
  (∑ i ∈ range 6, Qhi j (W i))+2/10^12

/-- The independent expressions from #476 are definitionally the
actual budgets of #512, at the very same cutoff. -/
theorem cubic_budget_identification (d m : ℕ) (z : ℝ) :
    actualJ d m z = ExactPolar.cubicBudget d m z (1/4) := rfl
theorem quartic_budget_identification (d m : ℕ) (z : ℝ) :
    actualQ d m z = ExactPolar.quarticBudget d m z (1/4) := rfl

/-- Source-to-rational bridge: all four deterministic costs at the
same real tilt and the same cell as the Bellman moments. No scalar
margin, separate cell index, or unverified guard is an input. -/
theorem actual_same_cell_budgets (j : Fin 10) (d m : ℕ) (z : ℝ)
    (hd : 6≤d) (hm : 2048≤m)
    (hl : (BellmanExactBreakpoints.left j.val:ℝ)/288≤z)
    (hu : z≤(BellmanExactBreakpoints.right j.val:ℝ)/288) :
    ((m:ℝ)*z)*(varianceLo j.val:ℝ)≤refVariance d m z ∧
    refVariance d m z≤((m:ℝ)*z)*(varianceHi j.val:ℝ) ∧
    ExactPolar.cubicBudget d m z (1/4)≤((m:ℝ)*z)*(cubicHi j.val:ℝ) ∧
    ExactPolar.quarticBudget d m z (1/4)≤((m:ℝ)*z)*(quarticHi j.val:ℝ) := by
  have hlz : (cellLo j.val:ℝ)≤z := by simpa [cellLo] using hl
  have hzu : z≤(cellHi j.val:ℝ) := by simpa [cellHi] using hu
  have hz : 0≤z := (show 0≤(cellLo j.val:ℝ) by unfold cellLo; positivity).trans hlz
  have hN : 0≤(m:ℝ)*z := mul_nonneg (Nat.cast_nonneg m) hz
  have hL := rounded_variance_lower j d m z hd hm hlz hzu
  have hU := rounded_variance_upper j d m z hd hlz hzu
  have hA := literal_angular_budgets j d m z hd hlz hzu
  have hvL := downQ_le (∑ i ∈ range 6, 2*(W i:ℚ)*rlo j.val (W i)*(1-(W i:ℚ)/2048))
  have hvU := le_upQ ((∑ i ∈ range 6, 2*(W i:ℚ)*rhi j.val (W i))+1/10^12)
  have hvl : (varianceLo j.val:ℝ) ≤
      ∑ i ∈ range 6, 2*(W i:ℝ)*(rlo j.val (W i):ℝ)*(1-(W i:ℝ)/2048) := by
    unfold varianceLo
    have hsum_eq : (∑ i ∈ range 6, 2*(W i:ℝ)*(rlo j.val (W i):ℝ)*(1-(W i:ℝ)/2048)) =
        (((∑ i ∈ range 6, 2*(W i:ℚ)*rlo j.val (W i)*(1-(W i:ℚ)/2048)):ℚ):ℝ) := by
      push_cast
      ring
    rw [hsum_eq]
    exact_mod_cast hvL
  have hvu : (∑ i ∈ range 6, 2*(W i:ℝ)*(rhi j.val (W i):ℝ))+1/10^12 ≤
      (varianceHi j.val:ℝ) := by
    unfold varianceHi
    have hsum_eq : (∑ i ∈ range 6, 2*(W i:ℝ)*(rhi j.val (W i):ℝ))+1/10^12 =
        ((((∑ i ∈ range 6, 2*(W i:ℚ)*rhi j.val (W i))+1/10^12):ℚ):ℝ) := by
      push_cast
      ring
    rw [hsum_eq]
    exact_mod_cast hvU
  have hj : (∑ i ∈ range 6, (Jhi j.val (W i):ℝ))+1/10^12 = (cubicHi j.val:ℝ) := by
    unfold cubicHi
    push_cast
    ring
  have hq : (∑ i ∈ range 6, (Qhi j.val (W i):ℝ))+1/10^12 ≤ (quarticHi j.val:ℝ) := by
    unfold quarticHi
    push_cast
    linarith
  rw [← cubic_budget_identification, ← quartic_budget_identification]
  exact ⟨(mul_le_mul_of_nonneg_left hvl hN).trans hL,
    hU.trans (mul_le_mul_of_nonneg_left hvu hN),
    hA.1.trans (mul_le_mul_of_nonneg_left hj.le hN),
    hA.2.trans (mul_le_mul_of_nonneg_left hq hN)⟩

end
end Swarm.BBFM7.AdaptiveDeterministicBudget

#print axioms Swarm.BBFM7.AdaptiveDeterministicBudget.rounded_variance_lower
#print axioms Swarm.BBFM7.AdaptiveDeterministicBudget.rounded_variance_upper
#print axioms Swarm.BBFM7.AdaptiveDeterministicBudget.literal_angular_budgets

#print axioms Swarm.BBFM7.AdaptiveDeterministicBudget.actual_same_cell_budgets
