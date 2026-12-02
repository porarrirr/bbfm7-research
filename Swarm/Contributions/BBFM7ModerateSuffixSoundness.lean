import Swarm.Contributions.BBFM7OuterDependentMoments

/-! Source semantics for the normalized suffix in the existing single-geometric
moderate ledger. The law is exactly the audited jointExpect, including at all
omitted dyadic levels. No mesh, new distribution, or independence premise. -/

open Finset
open scoped BigOperators
namespace Swarm.BBFM7.ModerateSuffixSoundness
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.SmallTilt SourcePathKernel.AllTiltDisplacement
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open OuterDependentMoments
noncomputable section
set_option maxHeartbeats 2000000

def scaledLag (i : ℕ) (z : ℝ) (l : ℕ → ℕ) : ℝ :=
  SmallTilt.prob (levelTilt i z)*(l i:ℝ)

def lossWeight (i : ℕ) (z : ℝ) : ℝ :=
  2*(2:ℝ)^i*(SmallTilt.prob (levelTilt i z)-SmallTilt.prob ((levelTilt i z)^2))

def layerLoss (i : ℕ) (z : ℝ) (l : ℕ → ℕ) : ℝ :=
  lossWeight i z*(l i:ℝ)

def deepLoss (d : ℕ) (z : ℝ) (l : ℕ → ℕ) : ℝ :=
  ∑ j ∈ range (d-9), layerLoss (9+j) z l

lemma lossWeight_bounds (i : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ lossWeight i z ∧
    lossWeight i z ≤ 2*(2:ℝ)^i*SmallTilt.prob (levelTilt i z) := by
  have ht := tilt_all i z hz hz1
  have hp := prob_child_le (levelTilt i z) ht.1 ht.2
  have hp0 := prob_nonneg ((levelTilt i z)^2) (sq_nonneg _)
  unfold lossWeight
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hp),
    mul_le_mul_of_nonneg_left (by linarith only [hp0]) (by positivity)⟩

lemma scaledLag_nonneg (i : ℕ) (z : ℝ) (l : ℕ → ℕ)
    (hz : 0 < z) (hz1 : z ≤ 1) : 0 ≤ scaledLag i z l :=
  mul_nonneg (prob_nonneg _ (tilt_all i z hz hz1).1.le) (Nat.cast_nonneg _)

lemma cap_real (d m i : ℕ) (l : ℕ → ℕ) (hi : i < d) (hl : CapOK d m l) :
    (l i:ℝ) ≤ (m:ℝ)/(2:ℝ)^i := by
  apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^i)).2
  have hc : l i*2^i ≤ m :=
    (Nat.mul_le_mul_right (2^i) (hl i hi)).trans (Nat.div_mul_le_self m (2^i))
  exact_mod_cast hc

private lemma le_of_square (x y : ℝ) (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (show 0 < x+y by linarith only [hn,hy])
  nlinarith only [hp,h]

private lemma normalized_sqrt (A m R : ℝ) (hA : 0 ≤ A) (hm : 0 < m)
    (hR : 0 ≤ R) (h : A ≤ m*R) :
    Real.sqrt A / Real.sqrt m ≤ Real.sqrt R := by
  apply (div_le_iff₀ (Real.sqrt_pos.2 hm)).2
  apply le_of_square
  · positivity
  · rw [Real.sq_sqrt hA, mul_pow, Real.sq_sqrt hR, Real.sq_sqrt hm.le]
    simpa only [mul_comm] using h

private lemma first_le_L2 (d m : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (f : (ℕ → ℕ) → ℝ) :
    jointExpect d m m 0 z f ≤
      Real.sqrt (jointExpect d m m 0 z (fun l => (f l)^2)) := by
  have h := joint_cauchy_schwarz d m m 0 le_rfl z hz f (fun _ => 1)
  simp only [mul_one, one_pow] at h
  rw [joint_const d m m 0 le_rfl z hz 1, mul_one] at h
  apply le_of_square
  · exact Real.sqrt_nonneg _
  · rw [Real.sq_sqrt (joint_nonneg_all d m m 0 le_rfl z hz _ (fun l => sq_nonneg (f l)))]
    exact h

/-- Both marginal payments refer to the same law. In particular the mixed
capacity-moment bound uses X² ≤ (p*m/w) X, not two independent lags. -/
theorem scaled_joint_moments (d m i : ℕ) (z : ℝ)
    (hi : i < d) (hz : 0 < z) (hz1 : z ≤ 1) :
    let E1 := jointExpect d m m 0 z (scaledLag i z)
    let E2 := jointExpect d m m 0 z (fun l => (scaledLag i z l)^2)
    0 ≤ E1 ∧ E1 ≤ 3/2 ∧ 0 ≤ E2 ∧ E2 ≤ 3 ∧
      E2 ≤ (3/2)*SmallTilt.prob (levelTilt i z)*(m:ℝ)/(2:ℝ)^i := by
  dsimp
  let X := scaledLag i z
  let E1 := jointExpect d m m 0 z X
  let E2 := jointExpect d m m 0 z (fun l => (X l)^2)
  let C := SmallTilt.prob (levelTilt i z)*((m:ℝ)/(2:ℝ)^i)
  change 0 ≤ E1 ∧ E1 ≤ 3/2 ∧ 0 ≤ E2 ∧ E2 ≤ 3 ∧
    E2 ≤ (3/2)*SmallTilt.prob (levelTilt i z)*(m:ℝ)/(2:ℝ)^i
  have hM := actual_scaled_lag_moments i m 0 z hz hz1
  have h1 : E1 ≤ 3/2 := by
    unfold E1 X scaledLag
    rw [joint_marginal d i m m 0 hi le_rfl z hz.le
      (fun l => SmallTilt.prob (levelTilt i z)*(l:ℝ))]
    exact hM.1
  have h2 : E2 ≤ 3 := by
    unfold E2 X scaledLag
    rw [joint_marginal d i m m 0 hi le_rfl z hz.le
      (fun l => (SmallTilt.prob (levelTilt i z)*(l:ℝ))^2)]
    exact hM.2
  have hC : 0 ≤ C := mul_nonneg
    (prob_nonneg _ (tilt_all i z hz hz1).1.le) (by positivity)
  have hmix : E2 ≤ C*E1 := by
    unfold E2 E1
    rw [← AggregateLoss.joint_scale d m m 0 le_rfl z hz.le C X]
    apply joint_mono_cap d m m 0 le_rfl z hz.le
    intro l hl
    have hx : 0 ≤ X l := scaledLag_nonneg i z l hz hz1
    have hcap : X l ≤ C := mul_le_mul_of_nonneg_left
      (cap_real d m i l hi hl) (prob_nonneg _ (tilt_all i z hz hz1).1.le)
    simpa only [pow_two, mul_comm] using mul_le_mul_of_nonneg_right hcap hx
  refine ⟨joint_nonneg_all d m m 0 le_rfl z hz.le X
      (fun l => scaledLag_nonneg i z l hz hz1),h1,
    joint_nonneg_all d m m 0 le_rfl z hz.le _ (fun l => sq_nonneg (X l)),h2,?_⟩
  calc
    E2 ≤ C*E1 := hmix
    _ ≤ C*(3/2) := mul_le_mul_of_nonneg_left h1 hC
    _ = _ := by unfold C; ring

/-- Exact real counterparts of the two normalized tail caps in #541. -/
theorem normalized_scaled_caps (d m M i : ℕ) (z : ℝ)
    (hi : i < d) (hM : 0 < M) (hm : M ≤ m) (hz : 0 < z) (hz1 : z ≤ 1) :
    let E1 := jointExpect d m m 0 z (scaledLag i z)
    let E2 := jointExpect d m m 0 z (fun l => (scaledLag i z l)^2)
    let root := Real.sqrt ((3/2:ℝ)*SmallTilt.prob (levelTilt i z)/(2:ℝ)^i)
    E1/Real.sqrt m ≤ min ((3/2:ℝ)/Real.sqrt M) root ∧
    Real.sqrt E2/Real.sqrt m ≤ min (Real.sqrt (3/(M:ℝ))) root := by
  dsimp
  let X := scaledLag i z
  let E1 := jointExpect d m m 0 z X
  let E2 := jointExpect d m m 0 z (fun l => (X l)^2)
  let R := (3/2:ℝ)*SmallTilt.prob (levelTilt i z)/(2:ℝ)^i
  change E1/Real.sqrt m ≤ min ((3/2:ℝ)/Real.sqrt M) (Real.sqrt R) ∧
    Real.sqrt E2/Real.sqrt m ≤ min (Real.sqrt (3/(M:ℝ))) (Real.sqrt R)
  obtain ⟨_,h1,h20,h2,hmix⟩ := scaled_joint_moments d m i z hi hz hz1
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hm' : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := hM'.trans_le hm'
  have hR : 0 ≤ R := by
    unfold R
    exact div_nonneg (mul_nonneg (by norm_num) (prob_nonneg _ (tilt_all i z hz hz1).1.le)) (by positivity)
  have hr : Real.sqrt E2/Real.sqrt m ≤ Real.sqrt R :=
    normalized_sqrt E2 m R h20 hm0 hR (by
      calc
        E2 ≤ (3/2)*SmallTilt.prob (levelTilt i z)*(m:ℝ)/(2:ℝ)^i := hmix
        _ = (m:ℝ)*R := by unfold R; ring)
  have hs : Real.sqrt E2/Real.sqrt m ≤ Real.sqrt (3/(M:ℝ)) := by
    apply normalized_sqrt E2 m _ h20 hm0 (by positivity)
    calc
      E2 ≤ 3 := h2
      _ = (M:ℝ)*(3/(M:ℝ)) := by field_simp [hM'.ne']
      _ ≤ (m:ℝ)*(3/(M:ℝ)) := mul_le_mul_of_nonneg_right hm' (by positivity)
  constructor
  · apply le_min
    · calc
        E1/Real.sqrt m ≤ (3/2:ℝ)/Real.sqrt m :=
          div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ ≤ (3/2:ℝ)/Real.sqrt M := by
          exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 hM')
            (Real.sqrt_le_sqrt hm')
    · exact (div_le_div_of_nonneg_right (first_le_L2 d m z hz.le X)
        (Real.sqrt_nonneg _)).trans hr
  · exact le_min hs hr

/-- Turn a deterministic bound on the ratio of the loss weight to the
actual probability into the normalized moment payment. This also works
when the outward-rounded lower probability is zero. -/
theorem normalized_loss_ratio (d m i : ℕ) (z c R : ℝ)
    (hi : i < d) (hz : 0 < z) (hz1 : z ≤ 1)
    (hc : 0 ≤ c) (hw : lossWeight i z ≤ c*SmallTilt.prob (levelTilt i z))
    (hR : 0 ≤ R) (hcap : (3/2:ℝ)*SmallTilt.prob (levelTilt i z)/(2:ℝ)^i ≤ R)
    (hm : 0 < m) :
    Real.sqrt (jointExpect d m m 0 z (fun l => (layerLoss i z l)^2)) /
      Real.sqrt m ≤ c*Real.sqrt R := by
  let X := scaledLag i z
  let Y := layerLoss i z
  let E2 := jointExpect d m m 0 z (fun l => (X l)^2)
  let F2 := jointExpect d m m 0 z (fun l => (Y l)^2)
  change Real.sqrt F2 / Real.sqrt m ≤ c*Real.sqrt R
  have hM := scaled_joint_moments d m i z hi hz hz1
  have hF : F2 ≤ c^2*E2 := by
    unfold F2 E2
    rw [← AggregateLoss.joint_scale d m m 0 le_rfl z hz.le (c^2)]
    apply joint_mono_cap d m m 0 le_rfl z hz.le
    intro l _
    have h0 : 0 ≤ Y l := mul_nonneg (lossWeight_bounds i z hz hz1).1 (Nat.cast_nonneg _)
    have hle : Y l ≤ c*X l := by
      unfold Y X layerLoss scaledLag
      calc
        _ ≤ (c*SmallTilt.prob (levelTilt i z))*(l i:ℝ) :=
          mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)
        _ = _ := by ring
    calc
      (Y l)^2 ≤ (c*X l)^2 := pow_le_pow_left₀ h0 hle 2
      _ = c^2*(X l)^2 := by ring
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hE : E2 ≤ (m:ℝ)*R := by
    calc
      _ ≤ (3/2)*SmallTilt.prob (levelTilt i z)*(m:ℝ)/(2:ℝ)^i := hM.2.2.2.2
      _ = (m:ℝ)*((3/2)*SmallTilt.prob (levelTilt i z)/(2:ℝ)^i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcap hm0.le
  have hF0 : 0 ≤ F2 := joint_nonneg_all d m m 0 le_rfl z hz.le _ (fun l => sq_nonneg (Y l))
  have hn := normalized_sqrt F2 m (c^2*R) hF0 hm0
    (mul_nonneg (sq_nonneg c) hR) (by
      calc
        F2 ≤ c^2*E2 := hF
        _ ≤ c^2*((m:ℝ)*R) := mul_le_mul_of_nonneg_left hE (sq_nonneg c)
        _ = _ := by ring)
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] at hn
  exact hn

/-- All omitted levels after the nine stored rows are paid for uniformly.
The square of the rational root envelope decreases by 1/16 per level. -/
theorem deep_tilt_box (j : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 8/9) :
    levelTilt (9+j) z ≤ (1/10^26:ℝ)*(1/16)^j := by
  induction j with
  | zero =>
    rw [Nat.add_zero, pow_zero, mul_one, levelTilt_pow]
    calc
      z^(2^9:ℕ) ≤ (8/9:ℝ)^(2^9:ℕ) := pow_le_pow_left₀ hz.le hz1 _
      _ = ((8/9:ℝ)^64)^8 := by rw [show (2^9:ℕ) = 64 * 8 by norm_num, pow_mul]
      _ ≤ (1/1800:ℝ)^8 := pow_le_pow_left₀ (by positivity) (by norm_num) 8
      _ ≤ _ := by norm_num
  | succ j ih =>
    have hpow : (1/16:ℝ)^j ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hx0 := (tilt_all (9+j) z hz (hz1.trans (by norm_num))).1.le
    have hx : levelTilt (9+j) z ≤ 1/16 := by
      calc
        _ ≤ _ := ih
        _ ≤ (1/10^26:ℝ)*1 := mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ ≤ _ := by norm_num
    rw [show 9+(j+1) = (9+j)+1 by omega, SmallTilt.tilt_succ]
    calc
      _ ≤ levelTilt (9+j) z*(1/16) := by nlinarith only [hx, hx0]
      _ ≤ ((1/10^26:ℝ)*(1/16)^j)*(1/16) :=
        mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = _ := by ring

theorem deep_layer_L2 (d m j : ℕ) (z : ℝ)
    (hi : 9+j < d) (hm : 0 < m) (hz : 0 < z) (hz1 : z ≤ 8/9) :
    Real.sqrt (jointExpect d m m 0 z (fun l => (layerLoss (9+j) z l)^2)) /
      Real.sqrt m ≤ (1536/10^13:ℝ)*(1/2)^j := by
  let i := 9+j
  let w : ℝ := (2:ℝ)^i
  let q : ℝ := (1/10^13:ℝ)*(1/4)^j
  have hz' : z ≤ 1 := hz1.trans (by norm_num)
  have hq : 0 ≤ q := by unfold q; positivity
  have hw : 1 ≤ w := by
    unfold w i
    exact one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hq2 : q^2 = (1/10^26:ℝ)*(1/16)^j := by
    unfold q
    rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul]
    norm_num
  have hp : SmallTilt.prob (levelTilt i z) ≤ q^2 := by
    rw [hq2]
    exact (prob_le_tilt _ (tilt_all i z hz hz').1.le).trans (deep_tilt_box j z hz hz1)
  have hcap : (3/2:ℝ)*SmallTilt.prob (levelTilt i z)/(2:ℝ)^i ≤ ((3/2)*q)^2 := by
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^i)).2
    change (3/2:ℝ)*SmallTilt.prob (levelTilt i z) ≤ ((3/2)*q)^2*w
    calc
      _ ≤ (3/2:ℝ)*q^2 := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ ((3/2)*q)^2 := by nlinarith only [sq_nonneg q]
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hw (sq_nonneg ((3/2)*q))
  have h := normalized_loss_ratio d m i z (2*w) (((3/2)*q)^2)
    hi hz hz' (by positivity) (lossWeight_bounds i z hz hz').2
    (sq_nonneg _) hcap hm
  rw [Real.sqrt_sq (mul_nonneg (by norm_num) hq)] at h
  calc
    _ ≤ (2*w)*((3/2)*q) := h
    _ = (1536/10^13:ℝ)*(1/2)^j := by
      unfold w i q
      calc
        _ = (1536/10^13:ℝ)*((2:ℝ)^j*(1/4:ℝ)^j) := by
          rw [pow_add, show (2:ℝ)^9 = 512 by norm_num]
          ring
        _ = _ := by rw [← mul_pow]; norm_num

private lemma half_sum_le (n : ℕ) : ∑ j ∈ range n, (1/2:ℝ)^j ≤ 2 := by
  have he : ∑ j ∈ range n, (1/2:ℝ)^j = 2*(1-(1/2:ℝ)^n) := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [he]
  nlinarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]

/-- The fixed 10^-9 in BOTH suffix columns of the #541 ledger is safe
for every m>0 and every exhausting depth (indeed every depth), without
a finite upper row endpoint. This concerns the actual dependent law. -/
theorem omitted_levels_pad (d m : ℕ) (z : ℝ) (hm : 0 < m)
    (hz : 0 < z) (hz1 : z ≤ 8/9) :
    jointExpect d m m 0 z (deepLoss d z)/Real.sqrt m ≤ (1/10^9:ℝ) ∧
    Real.sqrt (jointExpect d m m 0 z (fun l => (deepLoss d z l)^2)) /
      Real.sqrt m ≤ (1/10^9:ℝ) := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hmroot := Real.sqrt_pos.2 hmr
  have hL := joint_minkowski_finset (range (d-9)) d m m 0 le_rfl z hz.le
    (fun j l => layerLoss (9+j) z l)
  have hsum :
      (∑ j ∈ range (d-9),
        Real.sqrt (jointExpect d m m 0 z (fun l => (layerLoss (9+j) z l)^2))) /
        Real.sqrt m ≤ (1/10^9:ℝ) := by
    rw [Finset.sum_div]
    calc
      _ ≤ ∑ j ∈ range (d-9), (1536/10^13:ℝ)*(1/2)^j :=
        sum_le_sum (fun j hj => deep_layer_L2 d m j z
          (by have := mem_range.mp hj; omega) hm hz hz1)
      _ = (1536/10^13:ℝ)*(∑ j ∈ range (d-9), (1/2:ℝ)^j) := by rw [Finset.mul_sum]
      _ ≤ (1536/10^13:ℝ)*2 :=
        mul_le_mul_of_nonneg_left (half_sum_le (d-9)) (by norm_num)
      _ ≤ _ := by norm_num
  have h2 : Real.sqrt (jointExpect d m m 0 z (fun l => (deepLoss d z l)^2)) /
      Real.sqrt m ≤ (1/10^9:ℝ) :=
    (div_le_div_of_nonneg_right hL hmroot.le).trans hsum
  exact ⟨(div_le_div_of_nonneg_right (first_le_L2 d m z hz.le (deepLoss d z))
    hmroot.le).trans h2,h2⟩

/-- Exact identity with the omitted part of the actual meanLoss. -/
theorem meanLoss_split_nine (d : ℕ) (z : ℝ) (l : ℕ → ℕ) (hd : 9 ≤ d) :
    meanLoss d z l = meanLoss 9 z l + deepLoss d z l := by
  have he : 9+(d-9) = d := by omega
  calc
    meanLoss d z l = ∑ i ∈ range (9+(d-9)), layerLoss i z l := by
      change (∑ i ∈ range d, layerLoss i z l) = _
      rw [he]
    _ = meanLoss 9 z l+deepLoss d z l := by
      change _ = (∑ i ∈ range 9, layerLoss i z l) +
        ∑ j ∈ range (d-9), layerLoss (9+j) z l
      rw [Finset.sum_range_add]

/-- Exact semantics of the ledger's branch on a possibly rounded-zero p.
No division by a zero lower endpoint is made. -/
theorem cell_loss_ratio (i : ℕ) (z pLo B : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1) (hp0 : 0 ≤ pLo)
    (hp : pLo ≤ SmallTilt.prob (levelTilt i z)) (hB : lossWeight i z ≤ B) :
    let c := if pLo=0 then 2*(2:ℝ)^i else min (2*(2:ℝ)^i) (B/pLo)
    0 ≤ c ∧ lossWeight i z ≤ c*SmallTilt.prob (levelTilt i z) := by
  dsimp
  have hw := lossWeight_bounds i z hz hz1
  by_cases hpz : pLo=0
  · simp only [hpz, ↓reduceIte]
    exact ⟨by positivity,hw.2⟩
  · simp only [hpz, ↓reduceIte]
    have hp' : 0 < pLo := lt_of_le_of_ne hp0 (Ne.symm hpz)
    have hB0 : 0 ≤ B := hw.1.trans hB
    have hr : 0 ≤ B/pLo := div_nonneg hB0 hp0
    refine ⟨le_min (by positivity) hr,?_⟩
    have hquot : lossWeight i z ≤ (B/pLo)*SmallTilt.prob (levelTilt i z) := by
      calc
        _ ≤ B := hB
        _ = (B/pLo)*pLo := by field_simp [hpz]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp hr
    by_cases h : 2*(2:ℝ)^i ≤ B/pLo
    · rw [min_eq_left h]
      exact hw.2
    · rw [min_eq_right (le_of_not_ge h)]
      exact hquot

/-- The real ratio comparison transports BOTH columns of the ledger, not
only the second moment. The real cell endpoint P bounds the mixed cap. -/
theorem cell_normalized_loss (d m M i : ℕ) (z pLo P B : ℝ)
    (hi : i < d) (hM : 0 < M) (hm : M ≤ m)
    (hz : 0 < z) (hz1 : z ≤ 1)
    (hp0 : 0 ≤ pLo) (hp : pLo ≤ SmallTilt.prob (levelTilt i z))
    (hP : SmallTilt.prob (levelTilt i z) ≤ P) (hB : lossWeight i z ≤ B) :
    let c := if pLo=0 then 2*(2:ℝ)^i else min (2*(2:ℝ)^i) (B/pLo)
    let root := Real.sqrt ((3/2:ℝ)*P/(2:ℝ)^i)
    jointExpect d m m 0 z (layerLoss i z)/Real.sqrt m ≤
      c*min ((3/2:ℝ)/Real.sqrt M) root ∧
    Real.sqrt (jointExpect d m m 0 z (fun l => (layerLoss i z l)^2))/Real.sqrt m ≤
      c*min (Real.sqrt (3/(M:ℝ))) root := by
  dsimp
  let c := if pLo=0 then 2*(2:ℝ)^i else min (2*(2:ℝ)^i) (B/pLo)
  let root := Real.sqrt ((3/2:ℝ)*P/(2:ℝ)^i)
  change _ ≤ c*min ((3/2:ℝ)/Real.sqrt M) root ∧
    _ ≤ c*min (Real.sqrt (3/(M:ℝ))) root
  obtain ⟨hc,hw⟩ := cell_loss_ratio i z pLo B hz hz1 hp0 hp hB
  have hmp : 0 < m := hM.trans_le hm
  have hP0 : 0 ≤ P := (prob_nonneg _ (tilt_all i z hz hz1).1.le).trans hP
  have hR : 0 ≤ (3/2:ℝ)*P/(2:ℝ)^i := by positivity
  have hroot := normalized_loss_ratio d m i z c ((3/2:ℝ)*P/(2:ℝ)^i)
    hi hz hz1 hc hw hR
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by norm_num)) (by positivity)) hmp
  let X := scaledLag i z
  let Y := layerLoss i z
  have hpoint (l : ℕ → ℕ) : Y l ≤ c*X l := by
    unfold Y X layerLoss scaledLag
    calc
      _ ≤ (c*SmallTilt.prob (levelTilt i z))*(l i:ℝ) :=
        mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)
      _ = _ := by ring
  have hEY : jointExpect d m m 0 z Y ≤ c*jointExpect d m m 0 z X := by
    rw [← AggregateLoss.joint_scale d m m 0 le_rfl z hz.le c X]
    exact joint_mono_cap d m m 0 le_rfl z hz.le _ _ (fun l _ => hpoint l)
  have hEY2 : jointExpect d m m 0 z (fun l => (Y l)^2) ≤
      c^2*jointExpect d m m 0 z (fun l => (X l)^2) := by
    rw [← AggregateLoss.joint_scale d m m 0 le_rfl z hz.le (c^2)]
    apply joint_mono_cap d m m 0 le_rfl z hz.le
    intro l _
    have hY0 : 0 ≤ Y l := mul_nonneg (lossWeight_bounds i z hz hz1).1 (Nat.cast_nonneg _)
    calc
      _ ≤ (c*X l)^2 := pow_le_pow_left₀ hY0 (hpoint l) 2
      _ = _ := by ring
  have hsqrt := Real.sqrt_le_sqrt hEY2
  rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc] at hsqrt
  have hcaps := normalized_scaled_caps d m M i z hi hM hm hz hz1
  have hfirst : jointExpect d m m 0 z Y/Real.sqrt m ≤ c*((3/2:ℝ)/Real.sqrt M) := by
    calc
      _ ≤ (c*jointExpect d m m 0 z X)/Real.sqrt m :=
        div_le_div_of_nonneg_right hEY (Real.sqrt_nonneg _)
      _ = c*(jointExpect d m m 0 z X/Real.sqrt m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcaps.1.trans (min_le_left _ _)) hc
  have hsecond : Real.sqrt (jointExpect d m m 0 z (fun l => (Y l)^2))/Real.sqrt m ≤
      c*Real.sqrt (3/(M:ℝ)) := by
    calc
      _ ≤ (c*Real.sqrt (jointExpect d m m 0 z (fun l => (X l)^2)))/Real.sqrt m :=
        div_le_div_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
      _ = c*(Real.sqrt (jointExpect d m m 0 z (fun l => (X l)^2))/Real.sqrt m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcaps.2.trans (min_le_left _ _)) hc
  have hfirstRoot : jointExpect d m m 0 z Y/Real.sqrt m ≤ c*root :=
    (div_le_div_of_nonneg_right (first_le_L2 d m z hz.le Y) (Real.sqrt_nonneg _)).trans hroot
  constructor
  · by_cases h : (3/2:ℝ)/Real.sqrt M ≤ root
    · rw [min_eq_left h]
      exact hfirst
    · rw [min_eq_right (le_of_not_ge h)]
      exact hfirstRoot
  · by_cases h : Real.sqrt (3/(M:ℝ)) ≤ root
    · rw [min_eq_left h]
      exact hsecond
    · rw [min_eq_right (le_of_not_ge h)]
      exact hroot

/-- In any finite row band, the deterministic capacity pays both
columns by B*sqrt U / w. This is the optional finite-cap term in #541. -/
theorem finite_row_normalized_loss (d m U i : ℕ) (z B : ℝ)
    (hi : i < d) (hm : 0 < m) (hU : m ≤ U)
    (hz : 0 < z) (hz1 : z ≤ 1) (hB : lossWeight i z ≤ B) :
    jointExpect d m m 0 z (layerLoss i z)/Real.sqrt m ≤ B*Real.sqrt U/(2:ℝ)^i ∧
    Real.sqrt (jointExpect d m m 0 z (fun l => (layerLoss i z l)^2))/Real.sqrt m ≤
      B*Real.sqrt U/(2:ℝ)^i := by
  let Y := layerLoss i z
  let w : ℝ := (2:ℝ)^i
  let C := B/w
  have hB0 : 0 ≤ B := (lossWeight_bounds i z hz hz1).1.trans hB
  have hw : 0 < w := by unfold w; positivity
  have hC : 0 ≤ C := div_nonneg hB0 hw.le
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hU' : (m:ℝ) ≤ U := by exact_mod_cast hU
  have h2 : jointExpect d m m 0 z (fun l => (Y l)^2) ≤ ((m:ℝ)*C)^2 := by
    rw [← joint_const d m m 0 le_rfl z hz.le (((m:ℝ)*C)^2)]
    apply joint_mono_cap d m m 0 le_rfl z hz.le
    intro l hl
    have h0 : 0 ≤ Y l := mul_nonneg (lossWeight_bounds i z hz hz1).1 (Nat.cast_nonneg _)
    have hle : Y l ≤ (m:ℝ)*C := by
      unfold Y layerLoss
      calc
        _ ≤ B*(l i:ℝ) := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)
        _ ≤ B*((m:ℝ)/w) := mul_le_mul_of_nonneg_left (cap_real d m i l hi hl) hB0
        _ = _ := by unfold C; ring
    exact pow_le_pow_left₀ h0 hle 2
  have hn := normalized_sqrt _ m (C^2*(m:ℝ))
    (joint_nonneg_all d m m 0 le_rfl z hz.le _ (fun l => sq_nonneg (Y l)))
    hmr (mul_nonneg (sq_nonneg C) hmr.le) (by
      calc
        _ ≤ ((m:ℝ)*C)^2 := h2
        _ = _ := by ring)
  rw [Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC] at hn
  have hfinal : Real.sqrt (jointExpect d m m 0 z (fun l => (Y l)^2))/Real.sqrt m ≤
      B*Real.sqrt U/(2:ℝ)^i := by
    calc
      _ ≤ C*Real.sqrt m := hn
      _ ≤ C*Real.sqrt U := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hU') hC
      _ = _ := by unfold C w; ring
  exact ⟨(div_le_div_of_nonneg_right (first_le_L2 d m z hz.le Y)
    (Real.sqrt_nonneg _)).trans hfinal,hfinal⟩

end
#print axioms meanLoss_split_nine
#print axioms cell_normalized_loss
#print axioms finite_row_normalized_loss
#print axioms scaled_joint_moments
#print axioms normalized_scaled_caps
#print axioms normalized_loss_ratio
#print axioms omitted_levels_pad
end Swarm.BBFM7.ModerateSuffixSoundness
