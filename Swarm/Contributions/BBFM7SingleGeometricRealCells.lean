import Swarm.Contributions.BBFM7SingleGeometricReplay
import Swarm.Contributions.BBFM7SingleGeometricTransport
import Swarm.Contributions.BBFM7ActualMixtureError

/-! Real meaning of the existing directed row fields: the literal
conditional excess ratio and the actual mean-loss coefficient. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.SingleGeometricReplay
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open MultiBitMoments SingleGeometricMoments
noncomputable section

private lemma down_real (x : ℚ) : ((down x:ℚ):ℝ) ≤ (x:ℝ) := by
  exact_mod_cast down_le x

private lemma up_real (x : ℚ) : (x:ℝ) ≤ ((up x:ℚ):ℝ) := by
  exact_mod_cast le_up x

private lemma prob_mono_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    prob x ≤ prob y := by
  unfold prob
  apply (div_le_div_iff₀ (show 0 < 1+x by linarith)
    (show 0 < 1+y by linarith)).2
  nlinarith only [hxy]

private lemma prob_sub_square {x : ℝ} (hx : 0 ≤ x) :
    prob x-prob (x^2) = x*(1-x)/((1+x)*(1+x^2)) := by
  unfold prob
  field_simp [show 1+x ≠ 0 by positivity, show 1+x^2 ≠ 0 by positivity]
  ring

/-- The two probability boxes enclose all real z in the cell. -/
theorem row_prob_real (lo hi : ℚ) (z : ℝ) (i : ℕ)
    (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ)) :
    ((row lo hi i).p:ℝ) ≤ prob (levelTilt i z) ∧
    prob (levelTilt i z) ≤ ((row lo hi i).P:ℝ) ∧
    ((row lo hi i).q:ℝ) ≤ prob ((levelTilt i z)^2) ∧
    prob ((levelTilt i z)^2) ≤ ((row lo hi i).R:ℝ) := by
  let x : ℚ := lo^(2^i:ℕ)
  let y : ℚ := hi^(2^i:ℕ)
  have hz : 0 ≤ z := hl.trans hzl
  have hX : 0 ≤ (x:ℝ) := by dsimp [x]; push_cast; positivity
  have hxl : (x:ℝ) ≤ levelTilt i z := by
    rw [levelTilt_pow]
    push_cast [x]
    exact pow_le_pow_left₀ hl hzl _
  have hzy : levelTilt i z ≤ (y:ℝ) := by
    rw [levelTilt_pow]
    push_cast [y]
    exact pow_le_pow_left₀ hz hzh _
  have ht : 0 ≤ levelTilt i z := hX.trans hxl
  have hp := down_real (x/(1+x))
  have hP := up_real (y/(1+y))
  have hq := down_real (x*x/(1+x*x))
  have hQ := up_real (y*y/(1+y*y))
  have hp' : ((row lo hi i).p:ℝ) ≤ prob (x:ℝ) := by
    change ((down (x/(1+x)):ℚ):ℝ) ≤ prob (x:ℝ)
    unfold prob
    push_cast at hp
    exact hp
  have hP' : prob (y:ℝ) ≤ ((row lo hi i).P:ℝ) := by
    change prob (y:ℝ) ≤ ((up (y/(1+y)):ℚ):ℝ)
    unfold prob
    push_cast at hP
    exact hP
  have hq' : ((row lo hi i).q:ℝ) ≤ prob ((x:ℝ)^2) := by
    change ((down (x*x/(1+x*x)):ℚ):ℝ) ≤ prob ((x:ℝ)^2)
    unfold prob
    push_cast at hq
    simpa only [pow_two] using hq
  have hQ' : prob ((y:ℝ)^2) ≤ ((row lo hi i).R:ℝ) := by
    change prob ((y:ℝ)^2) ≤ ((up (y*y/(1+y*y)):ℚ):ℝ)
    unfold prob
    push_cast at hQ
    simpa only [pow_two] using hQ
  exact ⟨hp'.trans (prob_mono_nonneg hX hxl),
    (prob_mono_nonneg ht hzy).trans hP',
    hq'.trans (prob_mono_nonneg (sq_nonneg _) (pow_le_pow_left₀ hX hxl 2)),
    (prob_mono_nonneg (sq_nonneg _) (pow_le_pow_left₀ ht hzy 2)).trans hQ'⟩

/-- The cell's actual root-survival bound is proved from the literal
rho, not assumed for the dependent path law. -/
theorem row_rho_real (lo hi : ℚ) (z : ℝ) (i : ℕ)
    (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (hz : 0 < z) (hz1 : z ≤ 1) (_hg : rowGood (row lo hi i) = true) :
    rho (levelTilt i z) ≤ ((row lo hi i).rho:ℝ) := by
  let r := row lo hi i
  have hp := (row_prob_real lo hi z i hl hzl hzh).1
  have hT := levelTilt_range i z hz hz1
  have hhalf := prob_half (levelTilt i z) hT.1 hT.2
  have ht : 0 ≤ prob (levelTilt i z) := (prob_pos _ hT.1).le
  have hv0 : (r.v:ℝ) ≤ (r.p:ℝ)*(1-(r.p:ℝ)) := by
    change (down (r.p*(1-r.p)):ℝ) ≤ _
    have h := down_real (r.p*(1-r.p))
    push_cast at h
    exact h
  have hv1 : (r.p:ℝ)*(1-(r.p:ℝ)) ≤
      prob (levelTilt i z)*(1-prob (levelTilt i z)) := by
    have hp1 : (r.p:ℝ) ≤ 1/2 := hp.trans hhalf
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp)
      (show 0 ≤ 1-(r.p:ℝ)-prob (levelTilt i z) by linarith)]
  have hR : 1-2*(r.v:ℝ) ≤ (r.rho:ℝ) := by
    change _ ≤ (up (1-2*r.v):ℝ)
    have h := up_real (1-2*r.v)
    push_cast at h
    exact h
  rw [rho_prob _ hT.1]
  linarith only [hv0, hv1, hR]

/-- The existing B field bounds the actual coefficient of the lag in
meanLoss, including the smaller of its two directed upper bounds. -/
theorem row_weight_real (lo hi : ℚ) (z : ℝ) (i : ℕ)
    (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (hz : 0 < z) (hz1 : z ≤ 1) :
    2*(2:ℝ)^i*(probability (levelTilt i z)-
      probability ((levelTilt i z)^2)) ≤ ((row lo hi i).B:ℝ) := by
  let r := row lo hi i
  let w : ℕ := 2^i
  let x : ℚ := lo^w
  let y : ℚ := hi^w
  let s : ℚ := y*(1-x)/((1+x)*(1+x*x))
  let t := levelTilt i z
  have hT := levelTilt_range i z hz hz1
  have ht0 : 0 < t := hT.1
  have hx0 : 0 ≤ (x:ℝ) := by dsimp [x]; push_cast; positivity
  have hx : (x:ℝ) ≤ t := by
    dsimp [t]
    rw [levelTilt_pow]
    push_cast [x, w]
    exact pow_le_pow_left₀ hl hzl _
  have hy : t ≤ (y:ℝ) := by
    dsimp [t]
    rw [levelTilt_pow]
    push_cast [y, w]
    exact pow_le_pow_left₀ hz.le hzh _
  have hp := row_prob_real lo hi z i hl hzl hzh
  have hb1 : prob t-prob (t^2) ≤ ((r.P-r.q:ℚ):ℝ) := by
    push_cast
    exact sub_le_sub hp.2.1 hp.2.2.1
  have hn : t*(1-t) ≤ (y:ℝ)*(1-(x:ℝ)) :=
    mul_le_mul hy (sub_le_sub_left hx 1) (sub_nonneg.mpr hT.2)
      (hT.1.le.trans hy)
  have hdn : (1+(x:ℝ))*(1+(x:ℝ)^2) ≤ (1+t)*(1+t^2) :=
    mul_le_mul (by linarith only [hx])
      (by linarith only [pow_le_pow_left₀ hx0 hx 2])
      (by positivity) (by positivity)
  have hnum : 0 ≤ (y:ℝ)*(1-(x:ℝ)) :=
    mul_nonneg (hT.1.le.trans hy) (sub_nonneg.mpr (hx.trans hT.2))
  have hs : (s:ℝ) = (y:ℝ)*(1-(x:ℝ))/((1+(x:ℝ))*(1+(x:ℝ)^2)) := by
    dsimp [s]
    push_cast
    rw [pow_two]
  have hb2 : prob t-prob (t^2) ≤ (s:ℝ) := by
    rw [prob_sub_square hT.1.le, hs]
    calc
      _ ≤ (y:ℝ)*(1-(x:ℝ))/((1+t)*(1+t^2)) :=
        div_le_div_of_nonneg_right hn (by positivity)
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity : 0 < (1+t)*(1+t^2))
          (by positivity : 0 < (1+(x:ℝ))*(1+(x:ℝ)^2))).2
        exact mul_le_mul_of_nonneg_left hdn hnum
  have hmin : prob t-prob (t^2) ≤ ((min (r.P-r.q) s:ℚ):ℝ) := by
    rcases le_total (r.P-r.q) s with h | h
    · rw [min_eq_left h]
      exact hb1
    · rw [min_eq_right h]
      exact hb2
  have hB : ((2*(w:ℚ)*min (r.P-r.q) s:ℚ):ℝ) ≤ (r.B:ℝ) := by
    change _ ≤ (up (2*(w:ℚ)*min (r.P-r.q) s):ℝ)
    exact up_real _
  have hB' : 2*(2:ℝ)^i*((min (r.P-r.q) s:ℚ):ℝ) ≤ (r.B:ℝ) := by
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] at hB
    simpa [w] using hB
  change 2*(2:ℝ)^i*(prob t-prob (t^2)) ≤ (r.B:ℝ)
  exact (mul_le_mul_of_nonneg_left hmin (by positivity)).trans hB'

/-- Extend the finite cell fields outside the nine-layer prefix without
any extra ratio or weight premise. -/
def cellRatio (lo hi : ℚ) (i : ℕ) : ℝ :=
  if i < 9 then ((row lo hi i).rho:ℝ) else 1
def cellWeight (lo hi : ℚ) (i : ℕ) : ℝ :=
  if i < 9 then ((row lo hi i).B:ℝ) else 0

private lemma lagPay_sum (d : ℕ) (C : ℕ → ℝ) (l : ℕ → ℕ) :
    lagPay d C l = ∑ i ∈ range d, C i*(l i:ℝ) := by
  induction d generalizing C l with
  | zero => simp [lagPay]
  | succ d ih =>
    rw [lagPay, ih, Finset.sum_range_succ']
    ring

/-- Literal mean-loss prefix is dominated pointwise by the very weights
used by the accepted scalar ledger. -/
theorem meanLoss_prefix_cell (lo hi : ℚ) (z : ℝ) (d : ℕ) (l : ℕ → ℕ)
    (hd : d ≤ 9) (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z)
    (hzh : z ≤ (hi:ℝ)) (hz : 0 < z) (hz1 : z ≤ 1) :
    meanLoss d z l ≤ lagPay d (cellWeight lo hi) l := by
  rw [lagPay_sum]
  unfold meanLoss
  apply sum_le_sum
  intro i hi'
  have hi9 : i < 9 := lt_of_lt_of_le (mem_range.mp hi') hd
  simp only [cellWeight, hi9, ↓reduceIte]
  exact mul_le_mul_of_nonneg_right (row_weight_real lo hi z i hl hzl hzh hz hz1)
    (Nat.cast_nonneg _)

private lemma row_good_fields (r : Row) (hg : rowGood r = true) :
    0 ≤ r.B ∧ 0 ≤ r.rho ∧ r.rho ≤ 1 := by
  have h : 0≤r.p ∧ r.p≤r.P ∧ r.P≤1/2 ∧
    0≤r.q ∧ r.q≤r.R ∧ r.R≤1/2 ∧ 0≤r.B ∧
    0≤r.v ∧ 0≤r.u ∧ 0≤r.V ∧ 0≤r.U ∧ 0≤r.rho ∧ r.rho≤1 := by
    simpa [rowGood] using hg
  tauto

/-- Actual dependent prefix, with deterministic row-box conditions only.
For the last band choose U=m, and the strict ratio guard is needed
only on the selected finite prefix. -/
theorem actual_cell_prefix_square (finite : Bool) (d m U : ℕ) (lo hi : ℚ) (z S : ℝ)
    (hd : d ≤ 9) (hm : m ≤ U) (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z)
    (hzh : z ≤ (hi:ℝ)) (hz : 0 < z) (hz1 : z ≤ 1)
    (hg : ∀ i < 9, rowGood (row lo hi i) = true)
    (hstrict : ∀ i < d, finite = false → cellRatio lo hi i < 1) :
    jointExpect d m m 0 z (fun l => (max 0 (meanLoss d z l-S))^2) ≤
      varUpper finite d U (cellRatio lo hi) (cellWeight lo hi) +
      (max 0 (meanUpper finite d U (cellRatio lo hi) (cellWeight lo hi)-S))^2 := by
  have hRng : ∀ i, 0 ≤ cellRatio lo hi i ∧ cellRatio lo hi i ≤ 1 := by
    intro i
    by_cases hi' : i < 9
    · simp only [cellRatio, hi', ↓reduceIte]
      have h := (row_good_fields _ (hg i hi')).2
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    · simp [cellRatio, hi']
  have hC : ∀ i, 0 ≤ cellWeight lo hi i := by
    intro i
    by_cases hi' : i < 9
    · simp only [cellWeight, hi', ↓reduceIte]
      exact_mod_cast (row_good_fields _ (hg i hi')).1
    · simp [cellWeight, hi']
  have hR : ∀ i, rho (levelTilt i z) ≤ cellRatio lo hi i := by
    intro i
    by_cases hi' : i < 9
    · simp only [cellRatio, hi', ↓reduceIte]
      exact row_rho_real lo hi z i hl hzl hzh hz hz1 (hg i hi')
    · simp only [cellRatio, hi', ↓reduceIte]
      exact (rho_lt_one _ (levelTilt_range i z hz hz1).1).le
  have h := actual_geom_positive_sq_budget finite d m U z S
    (cellRatio lo hi) (cellWeight lo hi) hm hz hRng hstrict hR hC
  apply le_trans _ h
  apply joint_mono d m m 0 le_rfl z hz.le
  intro l
  exact positive_sq_monotone S (meanLoss_prefix_cell lo hi z d l hd hl hzl hzh hz hz1)

end
#print axioms row_rho_real
#print axioms row_weight_real
#print axioms meanLoss_prefix_cell
#print axioms actual_cell_prefix_square
end Swarm.BBFM7.SingleGeometricReplay
