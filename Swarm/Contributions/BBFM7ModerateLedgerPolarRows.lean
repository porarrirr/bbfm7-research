import Swarm.Contributions.BBFM7SingleGeometricLedger

/-! Real-valued soundness of the unchanged directed polar row evaluator.
The two literal bit multiplicities are used, including the cap loss.
All retained row hypotheses are exactly the ledger's Boolean guards. -/
namespace Swarm.BBFM7.ModerateLedgerPolarRows
open SingleGeometricLedger
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def prob (x : ℝ) : ℝ := x/(1+x)
def var (p : ℝ) : ℝ := p*(1-p)
def den (p t : ℝ) : ℝ := 1-var p*min 4 (t^2)

private theorem prob_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : prob x ≤ prob y := by
  unfold prob
  apply (div_le_div_iff₀ (by linarith : 0 < 1+x) (by linarith : 0 < 1+y)).2
  linarith only [hxy]

private theorem var_mono {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ 1/2) : var p ≤ var q := by
  unfold var
  nlinarith only [mul_nonneg (sub_nonneg.mpr hpq) (show 0 ≤ 1-p-q by linarith)]

private lemma cast_down (x : ℚ) : (down x : ℝ) ≤ (x : ℝ) := by exact_mod_cast down_le x
private lemma cast_up (x : ℚ) : (x : ℝ) ≤ (up x : ℝ) := by exact_mod_cast le_up x

private lemma prob_interval (x y : ℚ) (t : ℝ) (hx : 0 ≤ (x:ℝ))
    (hl : (x:ℝ) ≤ t) (hh : t ≤ (y:ℝ)) :
    (down (x/(1+x)) : ℝ) ≤ prob t ∧ prob t ≤ (up (y/(1+y)) : ℝ) := by
  have h1 := cast_down (x/(1+x))
  have h2 := cast_up (y/(1+y))
  push_cast at h1 h2
  exact ⟨h1.trans (prob_mono hx hl), (prob_mono (hx.trans hl) hh).trans h2⟩

/-- All eight directed probability and variance columns enclose the
actual logistic probabilities at every real tilt in the closed cell. -/
theorem row_enclosures (lo hi : ℚ) (z : ℝ) (i : ℕ)
    (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (hg : rowGood (row lo hi i) = true) :
    let r := row lo hi i
    let p := prob (z^(2^i:ℕ))
    let q := prob ((z^(2^i:ℕ))^2)
    (r.p:ℝ) ≤ p ∧ p ≤ (r.P:ℝ) ∧
    (r.q:ℝ) ≤ q ∧ q ≤ (r.R:ℝ) ∧
    (r.v:ℝ) ≤ var p ∧ var p ≤ (r.V:ℝ) ∧
    (r.u:ℝ) ≤ var q ∧ var q ≤ (r.U:ℝ) := by
  let w : ℕ := 2^i
  let x : ℚ := lo^w
  let y : ℚ := hi^w
  let t : ℝ := z^w
  let r := row lo hi i
  have hx : 0 ≤ (x:ℝ) := by dsimp [x]; push_cast; positivity
  have hxt : (x:ℝ) ≤ t := by
    dsimp [x,t]; push_cast
    exact pow_le_pow_left₀ hl hzl _
  have hty : t ≤ (y:ℝ) := by
    dsimp [t,y]; push_cast
    exact pow_le_pow_left₀ (hl.trans hzl) hzh _
  have ht : 0 ≤ t := hx.trans hxt
  have hy : 0 ≤ (y:ℝ) := ht.trans hty
  have hp := prob_interval x y t hx hxt hty
  have hx2 : ((x*x:ℚ):ℝ) ≤ t^2 := by
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxt) (show 0 ≤ t+(x:ℝ) by linarith)]
  have hy2 : t^2 ≤ ((y*y:ℚ):ℝ) := by
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr hty) (show 0 ≤ (y:ℝ)+t by linarith)]
  have hq := prob_interval (x*x) (y*y) (t^2) (by push_cast; positivity) hx2 hy2
  have hp' : (r.p:ℝ) ≤ prob t ∧ prob t ≤ (r.P:ℝ) := hp
  have hq' : (r.q:ℝ) ≤ prob (t^2) ∧ prob (t^2) ≤ (r.R:ℝ) := hq
  have hg' : 0≤r.p ∧ r.p≤r.P ∧ r.P≤1/2 ∧
      0≤r.q ∧ r.q≤r.R ∧ r.R≤1/2 ∧ 0≤r.B ∧
      0≤r.v ∧ 0≤r.u ∧ 0≤r.V ∧ 0≤r.U ∧ 0≤r.rho ∧ r.rho≤1 := by
    simpa only [rowGood,decide_eq_true_eq] using hg
  have hP : (r.P:ℝ) ≤ 1/2 := by
    have h : (r.P:ℝ) ≤ ((1/2:ℚ):ℝ) := by exact_mod_cast hg'.2.2.1
    norm_num at h
    exact h
  have hR : (r.R:ℝ) ≤ 1/2 := by
    have h : (r.R:ℝ) ≤ ((1/2:ℚ):ℝ) := by exact_mod_cast hg'.2.2.2.2.2.1
    norm_num at h
    exact h
  have hvL : (r.v:ℝ) ≤ var (r.p:ℝ) := by
    have h := cast_down (r.p*(1-r.p))
    push_cast at h
    exact h
  have hvU : var (r.P:ℝ) ≤ (r.V:ℝ) := by
    have h := cast_up (r.P*(1-r.P))
    push_cast at h
    exact h
  have huL : (r.u:ℝ) ≤ var (r.q:ℝ) := by
    have h := cast_down (r.q*(1-r.q))
    push_cast at h
    exact h
  have huU : var (r.R:ℝ) ≤ (r.U:ℝ) := by
    have h := cast_up (r.R*(1-r.R))
    push_cast at h
    exact h
  exact ⟨hp'.1,hp'.2,hq'.1,hq'.2,
    hvL.trans (var_mono hp'.1 (hp'.2.trans hP)),
    (var_mono hp'.2 hP).trans hvU,
    huL.trans (var_mono hq'.1 (hq'.2.trans hR)),
    (var_mono hq'.2 hR).trans huU⟩

private theorem polar_ratio_bounds (p L H t T : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1/2) (hL : L ≤ p) (hH : var p ≤ H)
    (ht : 0 ≤ t) (htT : t ≤ T) (hD : 0 < 1-H*min 4 (T^2)) :
    0 ≤ var p^2 / den p t ∧
    var p^2 / den p t ≤ H^2 / (1-H*min 4 (T^2)) ∧
    0 ≤ var p*(1-2*p)/den p t ∧
    var p*(1-2*p)/den p t ≤ H*(1-2*L)/(1-H*min 4 (T^2)) := by
  have hv : 0 ≤ var p := by unfold var; exact mul_nonneg hp (by linarith)
  have hH0 := hv.trans hH
  have ht2 : t^2 ≤ T^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr htT) (show 0 ≤ T+t by linarith)]
  have hm : min 4 (t^2) ≤ min 4 (T^2) := min_le_min_left _ ht2
  have hprod := mul_le_mul hH hm (le_min (by norm_num) (sq_nonneg t)) hH0
  have hden : 1-H*min 4 (T^2) ≤ den p t := by unfold den; linarith only [hprod]
  have hd := hD.trans_le hden
  have hs : var p^2 ≤ H^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hH) (show 0 ≤ H+var p by linarith)]
  have hn : var p*(1-2*p) ≤ H*(1-2*L) :=
    mul_le_mul hH (by linarith) (by linarith) hH0
  exact ⟨div_nonneg (sq_nonneg _) hd.le,
    (div_le_div_of_nonneg_right hs hd.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg H) hD hden),
    div_nonneg (mul_nonneg hv (by linarith)) hd.le,
    (div_le_div_of_nonneg_right hn hd.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hH0 (by linarith)) hD hden)⟩

def Qrow (a : ℚ) (r : Row) : ℚ := up ((r.w:ℚ)^3*r.V^2/den1 a r)
def Jrow (a : ℚ) (r : Row) : ℚ :=
  up ((r.w:ℚ)^2*max (2*r.V*(1-2*r.p)/den1 a r)
    (8*r.U*(1-2*r.q)/den2 a r))

def quartic (p t : ℝ) : ℝ := var p^2/den p t
def cubic (p t : ℝ) : ℝ := var p*(1-2*p)/den p t

private lemma den1_cast (a : ℚ) (r : Row) :
    (den1 a r:ℝ) = 1-(r.V:ℝ)*min 4 (((r.w:ℝ)*(a:ℝ))^2) := by
  unfold den1
  push_cast
  rfl

private lemma den2_cast (a : ℚ) (r : Row) :
    (den2 a r:ℝ) = 1-(r.U:ℝ)*min 4 ((2*(r.w:ℝ)*(a:ℝ))^2) := by
  unfold den2
  push_cast
  rfl

/-- These are precisely the rounded Qref and J summands in marginData,
with the actual real frequency (not the cell endpoint). -/
theorem row_rate_sound (lo hi a : ℚ) (z theta : ℝ) (i : ℕ)
    (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (ht : 0 ≤ theta) (hta : theta ≤ (a:ℝ))
    (hg : rowGood (row lo hi i) = true)
    (hd1 : 0 < den1 a (row lo hi i)) (hd2 : 0 < den2 a (row lo hi i)) :
    let r := row lo hi i
    let w : ℝ := (2:ℝ)^i
    let p := prob (z^(2^i:ℕ))
    let q := prob ((z^(2^i:ℕ))^2)
    0 ≤ quartic p (w*theta) ∧ 0 ≤ cubic p (w*theta) ∧
    0 ≤ cubic q (2*w*theta) ∧
    w^3*quartic p (w*theta) ≤ (Qrow a r:ℝ) ∧
    w^2*max (2*cubic p (w*theta)) (8*cubic q (2*w*theta)) ≤ (Jrow a r:ℝ) := by
  let r := row lo hi i
  let w : ℝ := (2:ℝ)^i
  let p := prob (z^(2^i:ℕ))
  let q := prob ((z^(2^i:ℕ))^2)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hw' : (r.w:ℝ) = w := by dsimp [r,row,w]; push_cast; rfl
  have he := row_enclosures lo hi z i hl hzl hzh hg
  change (r.p:ℝ) ≤ p ∧ p ≤ (r.P:ℝ) ∧ (r.q:ℝ) ≤ q ∧ q ≤ (r.R:ℝ) ∧
    (r.v:ℝ) ≤ var p ∧ var p ≤ (r.V:ℝ) ∧
    (r.u:ℝ) ≤ var q ∧ var q ≤ (r.U:ℝ) at he
  rcases he with ⟨hpL,hpU,hqL,hqU,_,hvU,_,huU⟩
  have hg' : 0≤r.p ∧ r.p≤r.P ∧ r.P≤1/2 ∧
      0≤r.q ∧ r.q≤r.R ∧ r.R≤1/2 ∧ 0≤r.B ∧
      0≤r.v ∧ 0≤r.u ∧ 0≤r.V ∧ 0≤r.U ∧ 0≤r.rho ∧ r.rho≤1 := by
    simpa only [rowGood,decide_eq_true_eq] using hg
  have hp0 : 0 ≤ p := (show 0 ≤ (r.p:ℝ) by exact_mod_cast hg'.1).trans hpL
  have hq0 : 0 ≤ q := (show 0 ≤ (r.q:ℝ) by exact_mod_cast hg'.2.2.2.1).trans hqL
  have hP : (r.P:ℝ) ≤ 1/2 := by
    have h : (r.P:ℝ) ≤ ((1/2:ℚ):ℝ) := by exact_mod_cast hg'.2.2.1
    norm_num at h
    exact h
  have hR : (r.R:ℝ) ≤ 1/2 := by
    have h : (r.R:ℝ) ≤ ((1/2:ℚ):ℝ) := by exact_mod_cast hg'.2.2.2.2.2.1
    norm_num at h
    exact h
  have hd1' : 0 < (den1 a r:ℝ) := by exact_mod_cast hd1
  have hd2' : 0 < (den2 a r:ℝ) := by exact_mod_cast hd2
  rw [den1_cast,hw'] at hd1'
  rw [den2_cast,hw'] at hd2'
  have h1 := polar_ratio_bounds p (r.p:ℝ) (r.V:ℝ) (w*theta) (w*(a:ℝ))
    hp0 (hpU.trans hP) hpL hvU (mul_nonneg hw ht)
    (mul_le_mul_of_nonneg_left hta hw) hd1'
  have h2 := polar_ratio_bounds q (r.q:ℝ) (r.U:ℝ) (2*w*theta) (2*w*(a:ℝ))
    hq0 (hqU.trans hR) hqL huU (by positivity)
    (mul_le_mul_of_nonneg_left hta (by positivity)) hd2'
  have hD1 : (den1 a r:ℝ) = 1-(r.V:ℝ)*min 4 ((w*(a:ℝ))^2) := by rw [den1_cast,hw']
  have hD2 : (den2 a r:ℝ) = 1-(r.U:ℝ)*min 4 ((2*w*(a:ℝ))^2) := by rw [den2_cast,hw']
  rw [← hD1] at h1
  rw [← hD2] at h2
  change 0 ≤ quartic p (w*theta) ∧ 0 ≤ cubic p (w*theta) ∧
    0 ≤ cubic q (2*w*theta) ∧ w^3*quartic p (w*theta) ≤ (Qrow a r:ℝ) ∧
    w^2*max (2*cubic p (w*theta)) (8*cubic q (2*w*theta)) ≤ (Jrow a r:ℝ)
  refine ⟨h1.1,h1.2.2.1,h2.2.2.1,?_,?_⟩
  · have hr := cast_up ((r.w:ℚ)^3*r.V^2/den1 a r)
    push_cast at hr
    rw [hw'] at hr
    exact (mul_le_mul_of_nonneg_left h1.2.1 (pow_nonneg hw 3)).trans
      (by simpa only [Qrow,mul_div_assoc] using hr)
  · have hb1 : 2*cubic p (w*theta) ≤ 2*(r.V:ℝ)*(1-2*(r.p:ℝ))/(den1 a r:ℝ) := by
      have h := mul_le_mul_of_nonneg_left h1.2.2.2 (by norm_num : (0:ℝ) ≤ 2)
      simpa only [cubic,mul_div_assoc,mul_assoc] using h
    have hb2 : 8*cubic q (2*w*theta) ≤ 8*(r.U:ℝ)*(1-2*(r.q:ℝ))/(den2 a r:ℝ) := by
      have h := mul_le_mul_of_nonneg_left h2.2.2.2 (by norm_num : (0:ℝ) ≤ 8)
      simpa only [cubic,mul_div_assoc,mul_assoc] using h
    have hr := cast_up ((r.w:ℚ)^2*max (2*r.V*(1-2*r.p)/den1 a r)
      (8*r.U*(1-2*r.q)/den2 a r))
    push_cast at hr
    rw [hw'] at hr
    exact (mul_le_mul_of_nonneg_left (max_le_max hb1 hb2) (sq_nonneg w)).trans (by
      simpa only [Jrow] using hr)

end
#print axioms row_enclosures
#print axioms row_rate_sound
end Swarm.BBFM7.ModerateLedgerPolarRows
