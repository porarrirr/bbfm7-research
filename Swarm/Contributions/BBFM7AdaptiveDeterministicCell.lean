import Swarm.Contributions.BBFM7AdaptiveDeterministicBudget
import Swarm.Contributions.BBFM7BellmanExactIntegerReplay

/-!
Real-to-rational transport of the exact polar deterministic costs.
The row intervals are outward-rounded exactly as in #462.  The closed
guard is only denominator positivity, not the desired curvature sign.
-/
namespace Swarm.BBFM7.AdaptiveDeterministicBudget
open Finset
open scoped BigOperators
open SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath

noncomputable section

def grid : ℕ := 10^6
def downQ (x : ℚ) : ℚ := ((⌊x*(grid:ℚ)⌋:ℤ):ℚ)/(grid:ℚ)
def upQ (x : ℚ) : ℚ := -downQ (-x)

theorem downQ_le (x : ℚ) : downQ x ≤ x := by
  unfold downQ
  apply (div_le_iff₀ (by norm_num [grid] : (0:ℚ)<grid)).2
  exact Int.floor_le _
theorem le_upQ (x : ℚ) : x ≤ upQ x := by
  unfold upQ
  linarith only [downQ_le (-x)]

def cellLo (j : ℕ) : ℚ := (BellmanExactBreakpoints.left j:ℚ)/288
def cellHi (j : ℕ) : ℚ := (BellmanExactBreakpoints.right j:ℚ)/288
def rlo (j w : ℕ) : ℚ :=
  downQ ((cellLo j)^(w-1)/(1+(cellHi j)^w)^2)
def rhi (j w : ℕ) : ℚ :=
  upQ ((cellHi j)^(w-1)/(1+(cellLo j)^w)^2)
def dlow (j w : ℕ) : ℚ :=
  1-cellHi j*rhi j w*min 4 (((w:ℚ)/4)^2)
def prhi (j w : ℕ) : ℚ :=
  (1-(cellLo j)^w)/(1+(cellLo j)^w)
def Jhi (j w : ℕ) : ℚ := upQ ((w:ℚ)^2*max
  (2*rhi j w*prhi j w/dlow j w)
  (8*rhi j (2*w)*prhi j (2*w)/dlow j (2*w)))
def Qhi (j w : ℕ) : ℚ := 2*upQ
  ((w:ℚ)^3*2*rhi j w*(cellHi j*rhi j w)/(4*dlow j w))

/-- Monotonicity of outward rounding, so the denominator guard can
be proved uniformly without reducing large rational powers. -/
theorem downQ_mono {x y : ℚ} (h : x≤y) : downQ x≤downQ y := by
  unfold downQ
  apply div_le_div_of_nonneg_right _ (by norm_num [grid])
  exact_mod_cast Int.floor_mono (mul_le_mul_of_nonneg_right h (by positivity : (0:ℚ)≤(grid:ℚ)))

theorem upQ_mono {x y : ℚ} (h : x≤y) : upQ x≤upQ y := by
  unfold upQ
  exact neg_le_neg (downQ_mono (neg_le_neg h))

theorem cellHi_le (j : Fin 10) : cellHi j.val ≤ 1/3 := by
  fin_cases j <;> decide +kernel

private lemma raw_hi_le (j : Fin 10) (w : ℕ) :
    (cellHi j.val)^(w-1)/(1+(cellLo j.val)^w)^2 ≤ (cellHi j.val)^(w-1) := by
  have hl : 0≤cellLo j.val := by unfold cellLo; positivity
  have hu : 0≤cellHi j.val := by unfold cellHi; positivity
  have hp := pow_nonneg hl w
  exact div_le_self (pow_nonneg hu _) (by nlinarith only [hp,sq_nonneg ((cellLo j.val)^w)])

private lemma rhi_nonneg (j : Fin 10) (w : ℕ) : 0≤rhi j.val w := by
  unfold rhi
  apply le_trans _ (le_upQ _)
  have hl : 0≤cellLo j.val := by unfold cellLo; positivity
  have hu : 0≤cellHi j.val := by unfold cellHi; positivity
  positivity

private lemma rhi_le_one (j : Fin 10) (w : ℕ) : rhi j.val w≤1 := by
  have hu : 0≤cellHi j.val := by unfold cellHi; positivity
  have hp : (cellHi j.val)^(w-1)≤1 := by
    simpa using pow_le_pow_left₀ hu (show cellHi j.val≤1 by linarith only [cellHi_le j]) (w-1)
  unfold rhi
  calc
    _ ≤ upQ 1 := upQ_mono ((raw_hi_le j w).trans hp)
    _ = 1 := by decide +kernel

private lemma rhi_le_half (j : Fin 10) (w : ℕ) (hw : 2≤w) : rhi j.val w≤1/2 := by
  have hu : 0≤cellHi j.val := by unfold cellHi; positivity
  have hu1 : cellHi j.val≤1 := by linarith only [cellHi_le j]
  obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le (show 1≤w-1 by omega)
  have hp : (cellHi j.val)^n≤1 := by
    simpa using pow_le_pow_left₀ hu hu1 n
  have hpow : (cellHi j.val)^(w-1)≤cellHi j.val := by
    rw [he,pow_add,pow_one]
    simpa using mul_le_mul_of_nonneg_left hp hu
  unfold rhi
  calc
    _ ≤ upQ (1/2) := upQ_mono ((raw_hi_le j w).trans
      (hpow.trans (by linarith only [cellHi_le j])))
    _ = 1/2 := by decide +kernel

/-- Positive lower denominator at every stride, including the coarsest
retained dyadic level. No closed high-power comparison is required. -/
theorem positive_guards : ∀ j : Fin 10, ∀ i : Fin 7,
    0 < dlow j.val (W i.val) := by
  intro j i
  let w := W i.val
  have hw : 0<w := by unfold w W; positivity
  have hhi := cellHi_le j
  have hhi0 : 0≤cellHi j.val := by unfold cellHi; positivity
  have hr := rhi_nonneg j w
  change 0 < 1-cellHi j.val*rhi j.val w*min 4 (((w:ℚ)/4)^2)
  by_cases he : w=1
  · rw [he] at hr ⊢
    have h := mul_le_mul hhi (rhi_le_one j 1) hr (by norm_num : (0:ℚ)≤1/3)
    norm_num at h ⊢
    linarith only [h]
  · have h := mul_le_mul hhi (rhi_le_half j w (by omega)) hr (by norm_num : (0:ℚ)≤1/3)
    have h' := mul_le_mul_of_nonneg_left (min_le_left (4:ℚ) (((w:ℚ)/4)^2)) (mul_nonneg hhi0 hr)
    linarith only [h,h']


/-- Cast an abstract rational comparison before exposing its arithmetic.
This prevents the cast tactic from normalizing the directed floor itself. -/
lemma cast_le_real {a b : ℚ} (h : a≤b) : (a:ℝ)≤(b:ℝ) := by
  exact_mod_cast h

set_option maxHeartbeats 2000000 in
theorem cell_ratio_cast (j : Fin 10) (z : ℝ)
    (hlz : (cellLo j.val:ℝ) ≤ z) (hzu : z ≤ (cellHi j.val:ℝ)) (w : ℕ) :
    (rlo j.val w:ℝ) ≤ ratio z w ∧ ratio z w ≤ (rhi j.val w:ℝ) := by
  have hl : 0 ≤ (cellLo j.val:ℝ) := by
    unfold cellLo
    positivity
  have h := ratio_cell _ z _ hl hlz hzu w
  have hL := cast_le_real (downQ_le ((cellLo j.val)^(w-1)/(1+(cellHi j.val)^w)^2))
  change (rlo j.val w:ℝ) ≤
    ((((cellLo j.val)^(w-1)/(1+(cellHi j.val)^w)^2):ℚ):ℝ) at hL
  push_cast at hL
  change (rlo j.val w:ℝ) ≤ lowRatio (cellLo j.val:ℝ) (cellHi j.val:ℝ) w at hL
  have hU := cast_le_real (le_upQ ((cellHi j.val)^(w-1)/(1+(cellLo j.val)^w)^2))
  change ((((cellHi j.val)^(w-1)/(1+(cellLo j.val)^w)^2):ℚ):ℝ) ≤
    (rhi j.val w:ℝ) at hU
  push_cast at hU
  change highRatio (cellLo j.val:ℝ) (cellHi j.val:ℝ) w ≤ (rhi j.val w:ℝ) at hU
  exact ⟨hL.trans h.1,h.2.trans hU⟩

lemma cellHi_real_le (j : Fin 10) : (cellHi j.val:ℝ)≤1/3 := by
  have h := cast_le_real (cellHi_le j)
  norm_num at h
  exact h

private lemma cell_range (j : Fin 10) (z : ℝ)
    (hlz : (cellLo j.val:ℝ) ≤ z) (hzu : z ≤ (cellHi j.val:ℝ)) :
    0 ≤ (cellLo j.val:ℝ) ∧ 0 ≤ z ∧ z ≤ 1/3 ∧
    (cellHi j.val:ℝ) ≤ 1/3 := by
  have hl : 0 ≤ (cellLo j.val:ℝ) := by unfold cellLo; positivity
  have hu : (cellHi j.val:ℝ) ≤ 1/3 := cellHi_real_le j
  exact ⟨hl,hl.trans hlz,hzu.trans hu,hu⟩

private lemma phase_cell (j : Fin 10) (z : ℝ)
    (hlz : (cellLo j.val:ℝ) ≤ z) (hzu : z ≤ (cellHi j.val:ℝ)) (w : ℕ) :
    0 ≤ phaseRatio z w ∧ phaseRatio z w ≤ (prhi j.val w:ℝ) := by
  obtain ⟨hl,hz,h1,_⟩ := cell_range j z hlz hzu
  have hp := pow_le_pow_left₀ hl hlz w
  have hp1 : z^w ≤ 1 := by
    simpa using pow_le_pow_left₀ hz (show z≤1 by linarith) w
  constructor
  · unfold phaseRatio
    exact div_nonneg (by linarith) (by positivity)
  · unfold phaseRatio prhi
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [hp]

private lemma denominator_cell (j : Fin 10) (z : ℝ)
    (hlz : (cellLo j.val:ℝ) ≤ z) (hzu : z ≤ (cellHi j.val:ℝ)) (i : Fin 7) :
    0 < (dlow j.val (W i.val):ℝ) ∧
    (dlow j.val (W i.val):ℝ) ≤ den z (W i.val) := by
  obtain ⟨_,hz,_,_⟩ := cell_range j z hlz hzu
  let w := W i.val
  have hR := (cell_ratio_cast j z hlz hzu w).2
  have hr : 0 ≤ ratio z w := by unfold ratio; positivity
  have hu : 0 ≤ (cellHi j.val:ℝ) := hz.trans hzu
  have h := mul_le_mul hzu hR hr hu
  have hm := mul_le_mul_of_nonneg_right h
    (show 0 ≤ min 4 (((w:ℝ)/4)^2) from le_min (by norm_num) (sq_nonneg _))
  constructor
  · exact_mod_cast positive_guards j i
  · unfold dlow den
    push_cast
    change 1-(cellHi j.val:ℝ)*(rhi j.val w:ℝ)*min 4 (((w:ℝ)/4)^2) ≤ _
    linarith only [hm]

private lemma cubic_part (z l u D r p : ℝ) (c : ℝ)
    (_hz : 0≤z) (hc : 0≤c) (hl : 0≤l) (hu : 0≤u)
    (hr : l≤r) (hp : u≤p) (hd : 0<D) (hden : D≤z) :
    c*l*u/z ≤ c*r*p/D := by
  have hh := mul_le_mul hr hp hu (hl.trans hr)
  have hn : 0 ≤ c*r*p := by
    exact mul_nonneg (mul_nonneg hc (hl.trans hr)) (hu.trans hp)
  calc
    _ ≤ c*r*p/z := by
      apply div_le_div_of_nonneg_right _ (le_of_lt (hd.trans_le hden))
      nlinarith only [mul_le_mul_of_nonneg_left hh hc]
    _ ≤ _ := div_le_div_of_nonneg_left hn hd hden

/-- Both angular costs use the same physical tilt and integer stride.
No independent choice of a coarse tilt or a denominator is admitted. -/
theorem row_cost_cell (j : Fin 10) (z : ℝ)
    (hlz : (cellLo j.val:ℝ) ≤ z) (hzu : z ≤ (cellHi j.val:ℝ)) (i : Fin 6) :
    jRow z (W i.val) ≤ (Jhi j.val (W i.val):ℝ) ∧
    qRow z (W i.val) ≤ (Qhi j.val (W i.val):ℝ) := by
  let k : Fin 7 := ⟨i.val,by omega⟩
  let k' : Fin 7 := ⟨i.val+1,by omega⟩
  let w := W i.val
  have hw : W k'.val = 2*w := by
    change W (i.val+1) = 2*W i.val
    unfold W
    rw [pow_succ,mul_comm]
  have hD := denominator_cell j z hlz hzu k
  have hD' := denominator_cell j z hlz hzu k'
  change 0 < (dlow j.val w:ℝ) ∧ _ at hD
  rw [hw] at hD'
  obtain ⟨_,hz,_,_⟩ := cell_range j z hlz hzu
  have hR := (cell_ratio_cast j z hlz hzu w).2
  have hR' := (cell_ratio_cast j z hlz hzu (2*w)).2
  have hP := phase_cell j z hlz hzu w
  have hP' := phase_cell j z hlz hzu (2*w)
  have hr : 0 ≤ ratio z w := by unfold ratio; positivity
  have hr' : 0 ≤ ratio z (2*w) := by unfold ratio; positivity
  have h1 := cubic_part (den z w) _ _ _ _ _ 2
    (le_of_lt (hD.1.trans_le hD.2)) (by norm_num) hr hP.1 hR hP.2 hD.1 hD.2
  have h2 := cubic_part (den z (2*w)) _ _ _ _ _ 8
    (le_of_lt (hD'.1.trans_le hD'.2)) (by norm_num) hr' hP'.1 hR' hP'.2 hD'.1 hD'.2
  have hj := mul_le_mul_of_nonneg_left (max_le_max h1 h2) (sq_nonneg (w:ℝ))
  have hq1 : z*ratio z w ≤ (cellHi j.val:ℝ)*(rhi j.val w:ℝ) :=
    mul_le_mul hzu hR hr (hz.trans hzu)
  have hq := cubic_part (den z w) _ _ _ _ _ 1
    (le_of_lt (hD.1.trans_le hD.2)) (by norm_num) hr (mul_nonneg hz hr)
    hR hq1 hD.1 hD.2
  constructor
  · unfold jRow Jhi
    have hup := le_upQ ((w:ℚ)^2*max
      (2*rhi j.val w*prhi j.val w/dlow j.val w)
      (8*rhi j.val (2*w)*prhi j.val (2*w)/dlow j.val (2*w)))
    have hc : ((w:ℚ)^2*max
      (2*rhi j.val w*prhi j.val w/dlow j.val w)
      (8*rhi j.val (2*w)*prhi j.val (2*w)/dlow j.val (2*w)):ℝ) ≤
      (upQ ((w:ℚ)^2*max
      (2*rhi j.val w*prhi j.val w/dlow j.val w)
      (8*rhi j.val (2*w)*prhi j.val (2*w)/dlow j.val (2*w))):ℝ) := by exact_mod_cast hup
    push_cast at hc
    exact hj.trans hc
  · unfold qRow Qhi
    let x : ℚ := (w:ℚ)^3*2*rhi j.val w*(cellHi j.val*rhi j.val w)/(4*dlow j.val w)
    have hc : (x:ℝ) ≤ (upQ x:ℝ) := by exact_mod_cast le_upQ x
    have hc' := mul_le_mul_of_nonneg_left hc (show (0:ℝ)≤2 by norm_num)
    have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ (w:ℝ)^3 by positivity)
    change _ ≤ ((2*upQ x:ℚ):ℝ)
    push_cast
    dsimp [x] at hc'
    push_cast at hc'
    have he : 2*((w:ℝ)^3*2*(rhi j.val w:ℝ)*
        ((cellHi j.val:ℝ)*(rhi j.val w:ℝ))/(4*(dlow j.val w:ℝ))) =
        (w:ℝ)^3*((rhi j.val w:ℝ)*((cellHi j.val:ℝ)*(rhi j.val w:ℝ))/(dlow j.val w:ℝ)) := by ring
    rw [he] at hc'
    change (w:ℝ)^3*((rhi j.val w:ℝ)*((cellHi j.val:ℝ)*(rhi j.val w:ℝ))/(dlow j.val w:ℝ)) ≤
      2*(upQ x:ℝ) at hc'
    calc
      _ = (w:ℝ)^3*(ratio z w*(z*ratio z w)/den z w) := by ring
      _ ≤ (w:ℝ)^3*((rhi j.val w:ℝ)*((cellHi j.val:ℝ)*(rhi j.val w:ℝ))/(dlow j.val w:ℝ)) := by
        simpa only [one_mul] using hq'
      _ ≤ _ := hc'

/-- On the full real tilt cell, the omitted levels are paid analytically
at every depth. The finite sums use the literal rounded evaluator rows. -/
theorem continuous_angular_costs (j : Fin 10) (d : ℕ) (z : ℝ) (hd : 6≤d)
    (hlz : (cellLo j.val:ℝ) ≤ z) (hzu : z ≤ (cellHi j.val:ℝ)) :
    (∑ i ∈ range d, jRow z (W i)) ≤
      (∑ i ∈ range 6, (Jhi j.val (W i):ℝ))+1/10^12 ∧
    (∑ i ∈ range d, qRow z (W i)) ≤
      (∑ i ∈ range 6, (Qhi j.val (W i):ℝ))+1/10^12 := by
  obtain ⟨_,hz,h1,_⟩ := cell_range j z hlz hzu
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Finset.sum_range_add,Finset.sum_range_add]
  have ht := deterministic_tail z hz h1 n
  constructor
  · apply add_le_add _ ht.2.1
    apply Finset.sum_le_sum
    intro i hi
    exact (row_cost_cell j z hlz hzu ⟨i,Finset.mem_range.mp hi⟩).1
  · apply add_le_add _ ht.2.2
    apply Finset.sum_le_sum
    intro i hi
    exact (row_cost_cell j z hlz hzu ⟨i,Finset.mem_range.mp hi⟩).2

end
end Swarm.BBFM7.AdaptiveDeterministicBudget

#print axioms Swarm.BBFM7.AdaptiveDeterministicBudget.positive_guards
#print axioms Swarm.BBFM7.AdaptiveDeterministicBudget.continuous_angular_costs
