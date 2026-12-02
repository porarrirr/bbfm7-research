import Swarm.Contributions.BBFM7ModerateExactVariance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The literal deterministic angular reserve, for every frequency in
a slab, not only at the cell endpoint. Both merge alternatives are
included; no stochastic assumption is made. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.ModerateExactDamping
open SingleGeometricLedger ModerateLedgerPolarRows ModerateExactVariance
noncomputable section

def reserveRow (M : ℕ) (a : ℚ) (r : Row) : ℚ :=
  let w : ℚ := r.w
  if a*w≤2 then
    w*max 0 (1-w/M)*min (2*r.v*(1-(a*w/2)^2/6)^2)
      (4*r.u*(1-(a*w)^2/6)^2)/2
  else 0

def groupRow (m : ℕ) (z t : ℝ) (i : ℕ) : ℝ :=
  let w := (2:ℝ)^i
  let x := z^(2^i:ℕ)
  ((m/2^i:ℕ):ℝ)*min
    (2*var (prob x)*(1-Real.cos (w*t)))
    (var (prob (x^2))*(1-Real.cos (2*w*t)))

theorem angular_chord {x b : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) (hb : b ≤ 2) :
    2*x^2*(1-b^2/6)^2 ≤ 1-Real.cos (2*x) := by
  have hb0 : 0 ≤ b := hx.trans hxb
  have hb2 : b^2 ≤ 4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0 ≤ 2+b)]
  have hfac : 0 ≤ 1-b^2/6 := by linarith
  have hsq : x^2 ≤ b^2 := (sq_le_sq₀ hx hb0).2 hxb
  have hs := Real.sin_ge_sub_cube hx
  have hlow : x*(1-b^2/6) ≤ Real.sin x := by
    nlinarith only [hs,mul_nonneg hx (sub_nonneg.mpr hsq)]
  have hs0 : 0 ≤ x*(1-b^2/6) := mul_nonneg hx hfac
  have hss := (sq_le_sq₀ hs0 (hs0.trans hlow)).2 hlow
  rw [Real.cos_two_mul_eq_one_sub]
  nlinarith only [hss]

private theorem var_nonneg_of_tilt (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ var (prob x) := by
  unfold var prob
  have h := (div_le_iff₀ (by linarith : 0 < 1+x)).2 (by linarith : x ≤ 1*(1+x))
  exact mul_nonneg (by positivity) (by linarith)

theorem groupRow_nonneg (m : ℕ) (z t : ℝ) (i : ℕ) (hz : 0 ≤ z) :
    0 ≤ groupRow m z t i := by
  unfold groupRow
  dsimp only
  exact mul_nonneg (by positivity) (le_min
    (mul_nonneg (mul_nonneg (by norm_num) (var_nonneg_of_tilt _ (by positivity)))
      (sub_nonneg.mpr (Real.cos_le_one _)))
    (mul_nonneg (var_nonneg_of_tilt _ (sq_nonneg _))
      (sub_nonneg.mpr (Real.cos_le_one _))))

/-- One exact rational reserve summand bounds the literal angular
group payment, including the actual floor count. -/
theorem reserve_row_sound (m M i : ℕ) (lo hi a : ℚ) (z t : ℝ)
    (hM : 2048 ≤ M) (hm : M ≤ m) (hi9 : i < 9)
    (hlo : 0 ≤ (lo:ℝ)) (hlz : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (ht : 0 ≤ t) (hta : t ≤ (a:ℝ))
    (hg : rowGood (row lo hi i) = true) :
    (m:ℝ)*(reserveRow M a (row lo hi i):ℝ)*t^2 ≤ groupRow m z t i := by
  let r := row lo hi i
  let w := (2:ℝ)^i
  let x := z^(2^i:ℕ)
  let C := ((m/2^i:ℕ):ℝ)
  have hw : (r.w:ℝ) = w := by dsimp [r,row,w]; push_cast; rfl
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hw256 : w ≤ 256 := by
    dsimp [w]
    calc
      (2:ℝ)^i ≤ 2^8 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by norm_num
  have hMR : (2048:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
  have hfac : 0 ≤ 1-w/(M:ℝ) := by
    have h := (div_le_iff₀ (by linarith : 0 < (M:ℝ))).2 (by linarith : w ≤ 1*(M:ℝ))
    linarith
  have hgood : 0≤r.p ∧ r.p≤r.P ∧ r.P≤1/2 ∧
      0≤r.q ∧ r.q≤r.R ∧ r.R≤1/2 ∧ 0≤r.B ∧
      0≤r.v ∧ 0≤r.u ∧ 0≤r.V ∧ 0≤r.U ∧ 0≤r.rho ∧ r.rho≤1 := by
    simpa only [r,rowGood,decide_eq_true_eq] using hg
  have hv0 : 0 ≤ (r.v:ℝ) := by exact_mod_cast hgood.2.2.2.2.2.2.2.1
  have hu0 : 0 ≤ (r.u:ℝ) := by exact_mod_cast hgood.2.2.2.2.2.2.2.2.1
  have he := row_enclosures lo hi z i hlo hlz hzh hg
  have hv : (r.v:ℝ) ≤ var (prob x) := he.2.2.2.2.1
  have hu : (r.u:ℝ) ≤ var (prob (x^2)) := he.2.2.2.2.2.2.1
  have hfloor := (floor_band m M (2^i) (by omega) hm (by positivity)).1
  push_cast at hfloor
  change (m:ℝ)*(1-w/M) ≤ C*w at hfloor
  change (m:ℝ)*(reserveRow M a r:ℝ)*t^2 ≤ _
  unfold reserveRow
  dsimp only
  split_ifs with hcut
  · have hcutR : (a:ℝ)*w ≤ 2 := by
      have h : ((a*(r.w:ℚ)):ℝ) ≤ (2:ℝ) := by exact_mod_cast hcut
      push_cast at h
      rwa [hw] at h
    let A := 2*(r.v:ℝ)*(1-((a:ℝ)*w/2)^2/6)^2
    let B := 4*(r.u:ℝ)*(1-((a:ℝ)*w)^2/6)^2
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hsin1 := angular_chord (x:=w*t/2) (b:=(a:ℝ)*w/2)
      (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left hta hw0]) (by linarith)
    have hsin2 := angular_chord (x:=w*t) (b:=(a:ℝ)*w)
      (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left hta hw0]) hcutR
    rw [show 2*(w*t/2)=w*t by ring] at hsin1
    have hpay1 : w^2*t^2/2*A ≤ 2*var (prob x)*(1-Real.cos (w*t)) := by
      have h1 := mul_le_mul_of_nonneg_left hv
        (show 0 ≤ w^2*t^2*(1-((a:ℝ)*w/2)^2/6)^2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hsin1 (show 0 ≤ var (prob x) from hv0.trans hv)
      dsimp [A]
      nlinarith only [h1,h2]
    have hpay2 : w^2*t^2/2*B ≤ var (prob (x^2))*(1-Real.cos (2*w*t)) := by
      have h1 := mul_le_mul_of_nonneg_left hu
        (show 0 ≤ 2*w^2*t^2*(1-((a:ℝ)*w)^2/6)^2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hsin2 (show 0 ≤ var (prob (x^2)) from hu0.trans hu)
      rw [show 2*(w*t)=2*w*t by ring] at h2
      dsimp [B]
      nlinarith only [h1,h2]
    have hmin : w^2*t^2/2*min A B ≤
        min (2*var (prob x)*(1-Real.cos (w*t)))
          (var (prob (x^2))*(1-Real.cos (2*w*t))) :=
      le_min ((mul_le_mul_of_nonneg_left (min_le_left A B) (by positivity)).trans hpay1)
        ((mul_le_mul_of_nonneg_left (min_le_right A B) (by positivity)).trans hpay2)
    push_cast
    rw [hw,max_eq_right hfac]
    change (m:ℝ)*(w*(1-w/M)*min A B/2)*t^2 ≤
      C*min (2*var (prob x)*(1-Real.cos (w*t)))
        (var (prob (x^2))*(1-Real.cos (2*w*t)))
    calc
      _ ≤ C*(w^2*t^2/2*min A B) := by
        have h := mul_le_mul_of_nonneg_right hfloor
          (show 0 ≤ w*t^2/2*min A B from mul_nonneg (by positivity) (le_min hA hB))
        nlinarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin (by dsimp [C]; positivity)
  · simp only [Rat.cast_zero,mul_zero,zero_mul]
    exact groupRow_nonneg m z t i (hlo.trans hlz)

theorem raw_reserve_sound (n m M : ℕ) (lo hi a : ℚ) (z t : ℝ)
    (hM : 2048 ≤ M) (hm : M ≤ m)
    (hlo : 0 ≤ (lo:ℝ)) (hlz : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (ht : 0 ≤ t) (hta : t ≤ (a:ℝ))
    (hg : ∀ i < 9, rowGood (row lo hi i) = true) :
    (m:ℝ)*(rawReserve M a (rows lo hi):ℝ)*t^2 ≤
      ∑ i ∈ range (9+n), groupRow m z t i := by
  have he : rawReserve M a (rows lo hi) =
      sumQ ((rows lo hi).map (reserveRow M a)) := rfl
  rw [he,cast_ledger_sum,Finset.mul_sum,Finset.sum_mul,Finset.sum_range_add]
  have h9 := Finset.sum_le_sum (s:=range 9) (fun i hi' =>
    reserve_row_sound m M i lo hi a z t hM hm (Finset.mem_range.mp hi')
      hlo hlz hzh ht hta (hg i (Finset.mem_range.mp hi')))
  have htail : 0 ≤ ∑ j ∈ range n, groupRow m z t (9+j) :=
    Finset.sum_nonneg (fun j _ => groupRow_nonneg m z t (9+j) (hlo.trans hlz))
  linarith only [h9,htail]

/-- Exact normalized ledger rate; applies also to the exterior slabs
where the upper frequency endpoint differs from the cell cutoff. -/
theorem normalized_damp_sound (m M : ℕ) (lo hi a : ℚ) (V t G : ℝ)
    (hvu : 0 < (vu lo hi:ℝ)) (hd : 0 ≤ (damp M a (vu lo hi) (rows lo hi):ℝ))
    (hV : V ≤ (m:ℝ)*(vu lo hi:ℝ))
    (hG : (m:ℝ)*(rawReserve M a (rows lo hi):ℝ)*t^2 ≤ G) :
    (damp M a (vu lo hi) (rows lo hi):ℝ)*V*t^2 ≤ G := by
  let d := (damp M a (vu lo hi) (rows lo hi):ℝ)
  have h : d ≤ (rawReserve M a (rows lo hi):ℝ)/(vu lo hi:ℝ) := by
    dsimp [d,damp]
    have h' : (down (rawReserve M a (rows lo hi)/vu lo hi):ℝ) ≤
      ((rawReserve M a (rows lo hi)/vu lo hi:ℚ):ℝ) := by exact_mod_cast down_le _
    push_cast at h'
    exact h'
  have hmul := (le_div_iff₀ hvu).1 h
  have h1 := mul_le_mul_of_nonneg_left hV hd
  have h2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg m : 0 ≤ (m:ℝ))
  have h3 : d*V ≤ (m:ℝ)*(rawReserve M a (rows lo hi):ℝ) := by
    nlinarith only [h1,h2]
  exact (mul_le_mul_of_nonneg_right h3 (sq_nonneg t)).trans hG

end
#print axioms angular_chord
#print axioms reserve_row_sound
#print axioms raw_reserve_sound
#print axioms normalized_damp_sound
end Swarm.BBFM7.ModerateExactDamping
