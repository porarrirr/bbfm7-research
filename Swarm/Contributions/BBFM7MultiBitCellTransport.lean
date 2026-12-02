import Swarm.Contributions.BBFM7MultiBitTail

/-! Cell-to-literal-source transport of the single signed norm budget.
All residual guards are deterministic endpoint arithmetic, not moment,
variance, conditional independence, or depth assumptions. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.MultiBitMoments
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open OuterDependentMoments
noncomputable section
set_option maxHeartbeats 2000000

lemma levelTilt_mono_cell (i : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    levelTilt i x ≤ levelTilt i y := by
  rw [levelTilt_pow, levelTilt_pow]
  exact pow_le_pow_left₀ hx hxy _

lemma levelTilt_comp_cell (i j : ℕ) (z : ℝ) :
    levelTilt j (levelTilt i z) = levelTilt (i+j) z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [levelTilt_step, ih, show i+(j+1)=i+j+1 by omega, levelTilt_step]

lemma rho_antitone_cell (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    rho y ≤ rho x := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hp : AggregateLoss.prob x ≤ AggregateLoss.prob y :=
    ActualSignedArc128.prob_mono' _ _ hx.le hxy
  have hpx := AggregateLoss.prob_half x hx (hxy.trans hy)
  have hpy := AggregateLoss.prob_half y hy0 hy
  rw [rho_prob x hx, rho_prob y hy0]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp)
    (show 0 ≤ 1-AggregateLoss.prob x-AggregateLoss.prob y by linarith)]

def scoreCell (lo hi : ℝ) (i : ℕ) : ℝ :=
  let x := levelTilt i lo
  let y := levelTilt i hi
  2*(2:ℝ)^i*min
    (probability y-probability (x^2))
    (y*(1-x)/((1+x)*(1+x^2)))

/-- The sharper of the two exact continuous coefficient bounds. -/
theorem scoreCoeff_cell (lo hi z : ℝ) (i : ℕ)
    (hlo : 0 < lo) (hlz : lo ≤ z) (hzh : z ≤ hi) (hhi : hi ≤ 1) :
    scoreCoeff z i ≤ scoreCell lo hi i := by
  let x := levelTilt i lo
  let y := levelTilt i hi
  let a := levelTilt i z
  have hz : 0 < z := hlo.trans_le hlz
  have hx : 0 < x := (levelTilt_range i lo hlo (hlz.trans (hzh.trans hhi))).1
  have ha : 0 < a := (levelTilt_range i z hz (hzh.trans hhi)).1
  have hay : a ≤ y := levelTilt_mono_cell i z hi hz.le hzh
  have hxa : x ≤ a := levelTilt_mono_cell i lo z hlo.le hlz
  have ha1 : a ≤ 1 := (levelTilt_range i z hz (hzh.trans hhi)).2
  have hpy : probability a ≤ probability y :=
    ActualSignedArc128.prob_mono' _ _ ha.le hay
  have hp2 : probability (x^2) ≤ probability (a^2) :=
    ActualSignedArc128.prob_mono' _ _ (sq_nonneg x) (pow_le_pow_left₀ hx.le hxa 2)
  have h1 : probability a-probability (a^2) ≤ probability y-probability (x^2) :=
    sub_le_sub hpy hp2
  have h2 : probability a-probability (a^2) ≤ y*(1-x)/((1+x)*(1+x^2)) := by
    have he : probability a-probability (a^2) = a*(1-a)/((1+a)*(1+a^2)) := by
      unfold probability
      have hn1 : 1+a ≠ 0 := by positivity
      have hn2 : 1+a^2 ≠ 0 := by positivity
      field_simp [hn1,hn2]
      ring
    rw [he]
    have hnum : a*(1-a) ≤ y*(1-x) :=
      mul_le_mul hay (sub_le_sub_left hxa 1) (by linarith) (ha.le.trans hay)
    have hden : (1+x)*(1+x^2) ≤ (1+a)*(1+a^2) :=
      mul_le_mul (by linarith) (by
        have h := pow_le_pow_left₀ hx.le hxa 2
        linarith only [h]) (by positivity) (by positivity)
    have hden0 : 0 < (1+x)*(1+x^2) := by positivity
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (mul_nonneg (ha.le.trans hay) (by linarith))
        hden0 hden)
  change 2*(2:ℝ)^i*(probability a-probability (a^2)) ≤ 2*(2:ℝ)^i*min _ _
  exact mul_le_mul_of_nonneg_left (le_min h1 h2) (by positivity)

lemma surv_le_one_cell (d : ℕ) (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (h : ℕ) : surv d r h ≤ 1 := by
  induction d generalizing r h with
  | zero => simp [surv]
  | succ d ih =>
    simp only [surv]
    have hp : r 0^h ≤ 1 := by
      simpa only [pow_zero] using pow_antitone_unit _ (hr 0).1 (hr 0).2 0 h (Nat.zero_le _)
    exact (mul_le_mul hp (ih _ (fun i => hr (i+1)) _)
      (surv_nonneg _ _ (fun i => (hr (i+1)).1) _) (by norm_num)).trans_eq (by ring)

lemma surv_block_guard (k : ℕ) (r : ℕ → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (h0 : r 0 < 1) :
    surv (k+1) r (2^k) < 1 := by
  have hp : 1 ≤ (2:ℕ)^k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hpow : r 0^(2^k) ≤ r 0 := by
    simpa only [pow_one] using pow_antitone_unit _ (hr 0).1 (hr 0).2 1 (2^k) hp
  change r 0^(2^k)*surv k (fun j => r (j+1)) (2^k/2) < 1
  exact (mul_le_of_le_one_right (pow_nonneg (hr 0).1 _)
    (surv_le_one_cell _ _ (fun i => hr (i+1)) _)).trans_lt (hpow.trans_lt h0)

def cellDepth (i : ℕ) : ℕ := 8-i

def rowRatios (r : ℕ → ℝ) (i j : ℕ) : ℝ := r (i+j)

def rowSurvival (r : ℕ → ℝ) (i : ℕ) : ℕ → ℝ :=
  surv (cellDepth i+1) (rowRatios r i)

def rowMean (r : ℕ → ℝ) (i : ℕ) : ℝ :=
  completedMean (cellDepth i) (cellDepth i+1) (rowRatios r i)

def rowVar (r : ℕ → ℝ) (i : ℕ) : ℝ :=
  completedVar (cellDepth i) (cellDepth i+1) (rowRatios r i)

def rowNorm (M : ℕ) (pl pu B : ℝ) (i : ℕ) : ℝ :=
  ratioBudget i pl B*min (Real.sqrt (3/(M:ℝ)))
    (Real.sqrt ((3/2)*pu/(2:ℝ)^i))

def rowNormCap (M U : ℕ) (pl pu B : ℝ) (i : ℕ) : ℝ :=
  min (rowNorm M pl pu B i) (B*Real.sqrt (U:ℝ)/(2:ℝ)^i)

lemma normTail_split (m h t : ℕ) (z : ℝ) (hh : h ≤ 9) :
    tailNorm m h (9-h+t) z = tailNorm m h (9-h) z+tailNorm m 9 t z := by
  unfold tailNorm
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show h+(9-h+j)=9+j by omega]

/-- Pay all higher strides in a single normalized budget. -/
theorem normalized_tail (m h t : ℕ) (z : ℝ) (B : ℕ → ℝ)
    (hh : h ≤ 9) (hz : 0 < z) (hz9 : z ≤ 8/9)
    (hB : ∀ i, h ≤ i → i < 9 → layerNorm m z i ≤ Real.sqrt (m:ℝ)*B i) :
    tailNorm m h (9-h+t) z ≤ Real.sqrt (m:ℝ)*
      ((∑ j ∈ range (9-h), B (h+j))+1/10^9) := by
  have hf : tailNorm m h (9-h) z ≤ Real.sqrt (m:ℝ)*(∑ j ∈ range (9-h), B (h+j)) := by
    unfold tailNorm
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := mem_range.mp hj
    exact hB (h+j) (by omega) (by omega)
  rw [normTail_split m h t z hh, mul_add]
  exact add_le_add hf (moderate_tail512 m t z hz hz9)

private lemma normalize_fine (m M : ℕ) (F : ℝ) (hm : M ≤ m) (hM : 0 < M) :
    Real.sqrt F ≤ Real.sqrt (m:ℝ)*(Real.sqrt F/Real.sqrt (M:ℝ)) := by
  have hMp : 0 < Real.sqrt (M:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
  have h := Real.sqrt_le_sqrt (show (M:ℝ) ≤ (m:ℝ) by exact_mod_cast hm)
  calc
    _ = Real.sqrt (M:ℝ)*(Real.sqrt F/Real.sqrt (M:ℝ)) := by field_simp [hMp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right h (div_nonneg (Real.sqrt_nonneg _) hMp.le)

/-- A single fine square and deterministic normalized tail yield both
source quantities at the actual shift 4/(1-z). -/
theorem normalized_signed (m M h t : ℕ) (lo z F : ℝ) (B : ℕ → ℝ)
    (hm : M ≤ m) (hM : 0 < M) (hh : h ≤ 9) (hlo : 0 < lo)
    (hlz : lo ≤ z) (hz9 : z ≤ 8/9)
    (hf : jointExpect (h+(9-h+t)) m m 0 z
      (fun l => (max 0 (meanLoss h z l-4/(1-lo)))^2) ≤ F)
    (hB : ∀ i, h ≤ i → i < 9 → layerNorm m z i ≤ Real.sqrt (m:ℝ)*B i) :
    let A := Real.sqrt F/Real.sqrt (M:ℝ)+(∑ j ∈ range (9-h), B (h+j))+1/10^9
    let S := 4/(1-z)
    jointExpect (9+t) m m 0 z (fun l => max 0 (meanLoss (9+t) z l-S)) ≤
      Real.sqrt (m:ℝ)*A ∧
    jointExpect (9+t) m m 0 z (fun l =>
      max 0 (meanLoss (9+t) z l*(meanLoss (9+t) z l-2*S))) ≤ (m:ℝ)*A^2 := by
  let S0 := 4/(1-lo)
  let S := 4/(1-z)
  let A := Real.sqrt F/Real.sqrt (M:ℝ)+(∑ j ∈ range (9-h), B (h+j))+1/10^9
  let L := Real.sqrt F+tailNorm m h (9-h+t) z
  have hz := hlo.trans_le hlz
  have hz1 : z ≤ 1 := by linarith
  have hS0 : 0 ≤ S0 := by dsimp [S0]; exact div_nonneg (by norm_num) (by linarith)
  have hS : S0 ≤ S := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  obtain ⟨hp,hq⟩ := full_signed_of_fine m h (9-h+t) z S0 F hz hz1 hS0 hf
  have hd : h+(9-h+t)=9+t := by omega
  rw [hd] at hp hq
  have hL : L ≤ Real.sqrt (m:ℝ)*A := by
    have hh1 := normalize_fine m M F hm hM
    have hh2 := normalized_tail m h t z B hh hz hz9 hB
    dsimp [L,A]
    calc
      _ ≤ Real.sqrt (m:ℝ)*(Real.sqrt F/Real.sqrt (M:ℝ))+
          Real.sqrt (m:ℝ)*((∑ j ∈ range (9-h), B (h+j))+1/10^9) :=
        add_le_add hh1 hh2
      _ = _ := by ring
  have hL0 : 0 ≤ L := add_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg (fun j _ => layerNorm_nonneg m z hz hz1 (h+j)))
  have hsq := pow_le_pow_left₀ hL0 hL 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at hsq
  constructor
  · exact (joint_mono (9+t) m m 0 le_rfl z hz.le _ _
      (fun l => max_le_max le_rfl (sub_le_sub_left hS _))).trans (hp.trans hL)
  · exact (joint_mono (9+t) m m 0 le_rfl z hz.le _ _ (fun l =>
      max_le_max le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hS])
        (ActualSignedArc128.meanLoss_nonneg (9+t) z hz hz1 l)))).trans (hq.trans hsq)

/-- Full physical interval transport on the unbounded row band.
All numeric inputs are deterministic rational-enclosure candidates:
r is the outward ratio, C the outward score, pl/pu probability bounds.
No stochastic moment, independent law, or separate positive-part
payment appears in the endpoint. -/
theorem actual_cell_unbounded (m M h t : ℕ) (lo hi z : ℝ)
    (r C pl pu : ℕ → ℝ)
    (hm : M ≤ m) (hM : 0 < M) (hh : h ≤ 9)
    (hlo : 0 < lo) (hlz : lo ≤ z) (hzh : z ≤ hi) (hhi : hi ≤ 8/9)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hrho : ∀ i, rho (levelTilt i lo) ≤ r i)
    (hstrict : ∀ i < h, r i < 1)
    (hC : ∀ i, 0 ≤ C i)
    (hscore : ∀ i < 9, scoreCell lo hi i ≤ C i)
    (hpl : ∀ i < 9, pl i ≤ probability (levelTilt i lo))
    (hpu : ∀ i < 9, probability (levelTilt i hi) ≤ pu i) :
    let F := varBound h C (rowVar r)+(max 0 (meanBound h C (rowMean r)-4/(1-lo)))^2
    let A := Real.sqrt F/Real.sqrt (M:ℝ)+
      (∑ j ∈ range (9-h), rowNorm M (pl (h+j)) (pu (h+j)) (C (h+j)) (h+j))+1/10^9
    let S := 4/(1-z)
    jointExpect (9+t) m m 0 z (fun l => max 0 (meanLoss (9+t) z l-S)) ≤
      Real.sqrt (m:ℝ)*A ∧
    jointExpect (9+t) m m 0 z (fun l =>
      max 0 (meanLoss (9+t) z l*(meanLoss (9+t) z l-2*S))) ≤ (m:ℝ)*A^2 := by
  have hz := hlo.trans_le hlz
  have hz1 : z ≤ 1 := by linarith
  have hhi1 : hi ≤ 1 := by linarith
  have hCoeff : ∀ i < 9, scoreCoeff z i ≤ C i := fun i hi' =>
    (scoreCoeff_cell lo hi z i hlo hlz hzh hhi1).trans (hscore i hi')
  have hratio : ∀ i j, rho (levelTilt j (levelTilt i z)) ≤ rowRatios r i j := by
    intro i j
    rw [levelTilt_comp_cell]
    exact (rho_antitone_cell _ _ (levelTilt_range (i+j) lo hlo (hlz.trans hz1)).1
      (levelTilt_mono_cell _ lo z hlo.le hlz) (levelTilt_range (i+j) z hz hz1).2).trans (hrho (i+j))
  let T := rowSurvival r
  have hMu : ∀ i < h, ∀ K, capMean (T i) K ≤ rowMean r i := by
    intro i hi' K
    exact (cap_le_completed (cellDepth i) (cellDepth i+1) K (rowRatios r i) le_rfl
      (fun j => hr (i+j)) (surv_block_guard _ _ (fun j => hr (i+j))
        (by simpa only [rowRatios,Nat.add_zero] using hstrict i hi'))).1
  have hVa : ∀ i < h, ∀ K, capVar (T i) K ≤ rowVar r i := by
    intro i hi' K
    exact (cap_le_completed (cellDepth i) (cellDepth i+1) K (rowRatios r i) le_rfl
      (fun j => hr (i+j)) (surv_block_guard _ _ (fun j => hr (i+j))
        (by simpa only [rowRatios,Nat.add_zero] using hstrict i hi'))).2
  obtain ⟨hmu,hva⟩ := reward_le_bounds h m T C (rowMean r) (rowVar r) hC hMu hVa
  have hF := literal_fine_square h (9-h+t) m m z (4/(1-lo)) cellDepth (rowRatios r) C
    le_rfl hz hz1 (fun i j => hr (i+j)) hratio hC
    (fun i hi' => hCoeff i (by omega))
  have hF' := hF.trans (add_le_add hva (positive_sq_monotone (4/(1-lo)) hmu))
  exact normalized_signed m M h t lo z _
    (fun i => rowNorm M (pl i) (pu i) (C i) i) hm hM hh hlo hlz (hzh.trans hhi) hF'
    (fun i _ hi' => layerNorm_cell m M i z (pl i) (pu i) (C i) hm hM hz hz1
      ((hpl i hi').trans (ActualSignedArc128.prob_mono' _ _
        (levelTilt_range i lo hlo (hlz.trans hz1)).1.le (levelTilt_mono_cell i lo z hlo.le hlz)))
      ((ActualSignedArc128.prob_mono' _ _ (levelTilt_range i z hz hz1).1.le
        (levelTilt_mono_cell i z hi hz.le hzh)).trans (hpu i hi'))
      (hCoeff i hi'))

/-- The same physical transport with a finite capacity U. It uses the
exact capped moments and the extra deterministic coarse capacity option. -/
theorem actual_cell_capped (m M U h t : ℕ) (lo hi z : ℝ)
    (r C pl pu : ℕ → ℝ)
    (hm : M ≤ m) (hM : 0 < M) (hmU : m ≤ U) (hh : h ≤ 9)
    (hlo : 0 < lo) (hlz : lo ≤ z) (hzh : z ≤ hi) (hhi : hi ≤ 8/9)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hrho : ∀ i, rho (levelTilt i lo) ≤ r i)
    (hC : ∀ i, 0 ≤ C i)
    (hscore : ∀ i < 9, scoreCell lo hi i ≤ C i)
    (hpl : ∀ i < 9, pl i ≤ probability (levelTilt i lo))
    (hpu : ∀ i < 9, probability (levelTilt i hi) ≤ pu i) :
    let F := rewardVar h U (rowSurvival r) C+
      (max 0 (rewardMean h U (rowSurvival r) C-4/(1-lo)))^2
    let A := Real.sqrt F/Real.sqrt (M:ℝ)+
      (∑ j ∈ range (9-h), rowNormCap M U (pl (h+j)) (pu (h+j)) (C (h+j)) (h+j))+1/10^9
    let S := 4/(1-z)
    jointExpect (9+t) m m 0 z (fun l => max 0 (meanLoss (9+t) z l-S)) ≤
      Real.sqrt (m:ℝ)*A ∧
    jointExpect (9+t) m m 0 z (fun l =>
      max 0 (meanLoss (9+t) z l*(meanLoss (9+t) z l-2*S))) ≤ (m:ℝ)*A^2 := by
  have hz := hlo.trans_le hlz
  have hz1 : z ≤ 1 := by linarith
  have hhi1 : hi ≤ 1 := by linarith
  have hCoeff : ∀ i < 9, scoreCoeff z i ≤ C i := fun i hi' =>
    (scoreCoeff_cell lo hi z i hlo hlz hzh hhi1).trans (hscore i hi')
  have hratio : ∀ i j, rho (levelTilt j (levelTilt i z)) ≤ rowRatios r i j := by
    intro i j
    rw [levelTilt_comp_cell]
    exact (rho_antitone_cell _ _ (levelTilt_range (i+j) lo hlo (hlz.trans hz1)).1
      (levelTilt_mono_cell _ lo z hlo.le hlz) (levelTilt_range (i+j) z hz hz1).2).trans (hrho (i+j))
  have hF := literal_fine_square h (9-h+t) m U z (4/(1-lo)) cellDepth (rowRatios r) C
    hmU hz hz1 (fun i j => hr (i+j)) hratio hC
    (fun i hi' => hCoeff i (by omega))
  apply normalized_signed m M h t lo z _
    (fun i => rowNormCap M U (pl i) (pu i) (C i) i) hm hM hh hlo hlz (hzh.trans hhi) hF
  intro i _ hi'
  have h1 := layerNorm_cell m M i z (pl i) (pu i) (C i) hm hM hz hz1
    ((hpl i hi').trans (ActualSignedArc128.prob_mono' _ _
      (levelTilt_range i lo hlo (hlz.trans hz1)).1.le (levelTilt_mono_cell i lo z hlo.le hlz)))
    ((ActualSignedArc128.prob_mono' _ _ (levelTilt_range i z hz hz1).1.le
      (levelTilt_mono_cell i z hi hz.le hzh)).trans (hpu i hi'))
    (hCoeff i hi')
  have h2 := layerNorm_cell_capacity m U i z (C i) hmU hz hz1 (hCoeff i hi')
  change layerNorm m z i ≤ Real.sqrt (m:ℝ)*min
    (rowNorm M (pl i) (pu i) (C i) i) (C i*Real.sqrt (U:ℝ)/(2:ℝ)^i)
  by_cases ht : rowNorm M (pl i) (pu i) (C i) i ≤ C i*Real.sqrt (U:ℝ)/(2:ℝ)^i
  · rw [min_eq_left ht]; exact h1
  · rw [min_eq_right (le_of_not_ge ht)]; exact h2

end
#print axioms scoreCoeff_cell
#print axioms actual_cell_unbounded
#print axioms actual_cell_capped
end Swarm.BBFM7.MultiBitMoments
