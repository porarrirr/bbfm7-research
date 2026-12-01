import Swarm.Contributions.BBFM7SingleGeometricLedger
import Swarm.Contributions.BBFM7ModerateRetainedPolar

namespace Swarm.BBFM7.ModerateRetainedLedger
open SingleGeometricLedger ModerateRetainedPolar
noncomputable section

def pr (x : ℝ) : ℝ := x/(1+x)

lemma pr_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : pr x ≤ pr y := by
  have hy := hx.trans hxy
  unfold pr
  apply (div_le_div_iff₀ (by positivity : 0 < 1+x) (by positivity : 0 < 1+y)).2
  nlinarith only [hxy]

lemma rd (x : ℚ) : (down x : ℝ) ≤ (x : ℝ) := by exact_mod_cast down_le x
lemma ru (x : ℚ) : (x : ℝ) ≤ (up x : ℝ) := by exact_mod_cast le_up x

theorem probability_enclosure (lo hi : ℚ) (i : ℕ) (z : ℝ)
    (hlo : 0 ≤ (lo:ℝ)) (hlz : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ)) :
    let r := row lo hi i
    let t := z^(2^i:ℕ)
    (r.p:ℝ) ≤ pr t ∧ pr t ≤ (r.P:ℝ) ∧
    (r.q:ℝ) ≤ pr (t^2) ∧ pr (t^2) ≤ (r.R:ℝ) := by
  let w : ℕ := 2^i
  let x : ℚ := lo^w
  let y : ℚ := hi^w
  let t : ℝ := z^w
  have hz : 0 ≤ z := hlo.trans hlz
  have hhi : 0 ≤ (hi:ℝ) := hz.trans hzh
  have hx : 0 ≤ (x:ℝ) := by dsimp [x]; push_cast; positivity
  have hy : 0 ≤ (y:ℝ) := by dsimp [y]; push_cast; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hxt : (x:ℝ) ≤ t := by
    dsimp [x,t]; push_cast
    exact pow_le_pow_left₀ hlo hlz w
  have hty : t ≤ (y:ℝ) := by
    dsimp [y,t]; push_cast
    exact pow_le_pow_left₀ hz hzh w
  have hx2 : (x:ℝ)*(x:ℝ) ≤ t^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxt) (show 0 ≤ t+(x:ℝ) by linarith)]
  have hy2 : t^2 ≤ (y:ℝ)*(y:ℝ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hty) (show 0 ≤ t+(y:ℝ) by linarith)]
  change (down (x/(1+x)):ℝ) ≤ pr t ∧ pr t ≤ (up (y/(1+y)):ℝ) ∧
    (down (x*x/(1+x*x)):ℝ) ≤ pr (t^2) ∧ pr (t^2) ≤ (up (y*y/(1+y*y)):ℝ)
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ ≤ ((x/(1+x):ℚ):ℝ) := rd _
      _ = pr (x:ℝ) := by simp [pr]
      _ ≤ _ := pr_mono hx hxt
  · calc
      _ ≤ pr (y:ℝ) := pr_mono ht hty
      _ = ((y/(1+y):ℚ):ℝ) := by simp [pr]
      _ ≤ _ := ru _
  · calc
      _ ≤ ((x*x/(1+x*x):ℚ):ℝ) := rd _
      _ = pr ((x:ℝ)*(x:ℝ)) := by simp [pr]
      _ ≤ _ := pr_mono (mul_nonneg hx hx) hx2
  · calc
      _ ≤ pr ((y:ℝ)*(y:ℝ)) := pr_mono (sq_nonneg t) hy2
      _ = ((y*y/(1+y*y):ℚ):ℝ) := by simp [pr]
      _ ≤ _ := ru _

lemma row_good_spec (r : Row) (h : rowGood r = true) :
    0≤r.p ∧ r.p≤r.P ∧ r.P≤1/2 ∧
    0≤r.q ∧ r.q≤r.R ∧ r.R≤1/2 ∧ 0≤r.B ∧
    0≤r.v ∧ 0≤r.u ∧ 0≤r.V ∧ 0≤r.U ∧ 0≤r.rho ∧ r.rho≤1 := by
  exact of_decide_eq_true h

theorem variance_enclosure (lo hi : ℚ) (i : ℕ) (z : ℝ)
    (hlo : 0 ≤ (lo:ℝ)) (hlz : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (hg : rowGood (row lo hi i) = true) :
    let r := row lo hi i
    let t := z^(2^i:ℕ)
    (r.v:ℝ) ≤ v (pr t) ∧ v (pr t) ≤ (r.V:ℝ) ∧
    (r.u:ℝ) ≤ v (pr (t^2)) ∧ v (pr (t^2)) ≤ (r.U:ℝ) := by
  let r := row lo hi i
  let t := z^(2^i:ℕ)
  obtain ⟨hpL,hpU,hqL,hqU⟩ := probability_enclosure lo hi i z hlo hlz hzh
  obtain ⟨_,_,hP,_,_,hR,_⟩ := row_good_spec r hg
  have hpmax : (r.P:ℝ) ≤ 1/2 := by
    have h : 2*r.P ≤ (1:ℚ) := by linarith only [hP]
    have h' : 2*(r.P:ℝ) ≤ 1 := by exact_mod_cast h
    linarith only [h']
  have hqmax : (r.R:ℝ) ≤ 1/2 := by
    have h : 2*r.R ≤ (1:ℚ) := by linarith only [hR]
    have h' : 2*(r.R:ℝ) ≤ 1 := by exact_mod_cast h
    linarith only [h']
  have hvL : (r.v:ℝ) ≤ v (r.p:ℝ) := by
    have h := rd (r.p*(1-r.p))
    change (down (r.p*(1-r.p)):ℝ) ≤ _
    simpa [v] using h
  have hvU : v (r.P:ℝ) ≤ (r.V:ℝ) := by
    have h := ru (r.P*(1-r.P))
    change _ ≤ (up (r.P*(1-r.P)):ℝ)
    simpa [v] using h
  have huL : (r.u:ℝ) ≤ v (r.q:ℝ) := by
    have h := rd (r.q*(1-r.q))
    change (down (r.q*(1-r.q)):ℝ) ≤ _
    simpa [v] using h
  have huU : v (r.R:ℝ) ≤ (r.U:ℝ) := by
    have h := ru (r.R*(1-r.R))
    change _ ≤ (up (r.R*(1-r.R)):ℝ)
    simpa [v] using h
  exact ⟨hvL.trans (variance_mono_half hpL (hpU.trans hpmax)),
    (variance_mono_half hpU hpmax).trans hvU,
    huL.trans (variance_mono_half hqL (hqU.trans hqmax)),
    (variance_mono_half hqU hqmax).trans huU⟩

/-- Exact casts of the two original rational denominator fields. -/
lemma den1_real (a : ℚ) (r : Row) :
    (den1 a r:ℝ) = den (r.V:ℝ) ((r.w:ℝ)*(a:ℝ)) := by
  unfold den1 den
  push_cast
  rfl

lemma den2_real (a : ℚ) (r : Row) :
    (den2 a r:ℝ) = den (r.U:ℝ) (2*(r.w:ℝ)*(a:ℝ)) := by
  unfold den2 den
  push_cast
  ring

/-- The exact evaluated retained-row rates, before the final upward grid rounding. -/
theorem retained_cost_enclosure (lo hi a : ℚ) (i : ℕ) (z theta : ℝ)
    (hlo : 0 ≤ (lo:ℝ)) (hlz : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (ht : 0 ≤ theta) (hta : theta ≤ (a:ℝ))
    (hg : rowGood (row lo hi i) = true)
    (hd1 : 0 < den1 a (row lo hi i)) (hd2 : 0 < den2 a (row lo hi i)) :
    let r := row lo hi i
    let t := z^(2^i:ℕ)
    0 ≤ quartic (pr t) ((r.w:ℝ)*theta) ∧
    quartic (pr t) ((r.w:ℝ)*theta) ≤ ((r.V^2/den1 a r:ℚ):ℝ) ∧
    0 ≤ cubic (pr t) ((r.w:ℝ)*theta) ∧
    cubic (pr t) ((r.w:ℝ)*theta) ≤ ((r.V*(1-2*r.p)/den1 a r:ℚ):ℝ) ∧
    0 ≤ cubic (pr (t^2)) (2*(r.w:ℝ)*theta) ∧
    cubic (pr (t^2)) (2*(r.w:ℝ)*theta) ≤ ((r.U*(1-2*r.q)/den2 a r:ℚ):ℝ) := by
  let r := row lo hi i
  let t := z^(2^i:ℕ)
  obtain ⟨hpL,hpU,hqL,hqU⟩ := probability_enclosure lo hi i z hlo hlz hzh
  obtain ⟨hp0,_,hP,hq0,_,hR,_⟩ := row_good_spec r hg
  have hpmax : (r.P:ℝ) ≤ 1/2 := by
    have h : 2*r.P ≤ (1:ℚ) := by linarith only [hP]
    have h' : 2*(r.P:ℝ) ≤ 1 := by exact_mod_cast h
    linarith only [h']
  have hqmax : (r.R:ℝ) ≤ 1/2 := by
    have h : 2*r.R ≤ (1:ℚ) := by linarith only [hR]
    have h' : 2*(r.R:ℝ) ≤ 1 := by exact_mod_cast h
    linarith only [h']
  have hpmin : 0 ≤ (r.p:ℝ) := by exact_mod_cast hp0
  have hqmin : 0 ≤ (r.q:ℝ) := by exact_mod_cast hq0
  have hvU : v (r.P:ℝ) ≤ (r.V:ℝ) := by
    have h := ru (r.P*(1-r.P))
    change _ ≤ (up (r.P*(1-r.P)):ℝ)
    simpa [v] using h
  have huU : v (r.R:ℝ) ≤ (r.U:ℝ) := by
    have h := ru (r.R*(1-r.R))
    change _ ≤ (up (r.R*(1-r.R)):ℝ)
    simpa [v] using h
  have hw : 0 ≤ (r.w:ℝ) := Nat.cast_nonneg _
  have hd1' : 0 < den (r.V:ℝ) ((r.w:ℝ)*(a:ℝ)) := by
    rw [← den1_real]
    exact_mod_cast hd1
  have hd2' : 0 < den (r.U:ℝ) (2*(r.w:ℝ)*(a:ℝ)) := by
    rw [← den2_real]
    exact_mod_cast hd2
  obtain ⟨hQ0,hQ,hJ0,hJ⟩ := cost_transport (pr t) (r.p:ℝ) (r.P:ℝ) (r.V:ℝ)
    ((r.w:ℝ)*theta) ((r.w:ℝ)*(a:ℝ)) hpmin hpL hpU hpmax hvU
    (mul_nonneg hw ht) (mul_le_mul_of_nonneg_left hta hw) hd1'
  obtain ⟨_,_,hK0,hK⟩ := cost_transport (pr (t^2)) (r.q:ℝ) (r.R:ℝ) (r.U:ℝ)
    (2*(r.w:ℝ)*theta) (2*(r.w:ℝ)*(a:ℝ)) hqmin hqL hqU hqmax huU
    (by positivity) (mul_le_mul_of_nonneg_left hta (by positivity)) hd2'
  rw [← den1_real] at hQ hJ
  rw [← den2_real] at hK
  refine ⟨hQ0,?_,hJ0,?_,hK0,?_⟩
  · exact_mod_cast hQ
  · exact_mod_cast hJ
  · exact_mod_cast hK

/-- The actual row count is floor(m/2^i), and the arbitrary supported
lag is retained. The upper bounds are exactly the two upward-rounded
summands in the existing accepted ledger, not new per-row constants. -/
theorem retained_row_capacity (lo hi a : ℚ) (i m lag : ℕ) (z theta : ℝ)
    (hlo : 0 ≤ (lo:ℝ)) (hlz : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (ht : 0 ≤ theta) (hta : theta ≤ (a:ℝ)) (hl : lag ≤ m/2^i)
    (hg : rowGood (row lo hi i) = true)
    (hd1 : 0 < den1 a (row lo hi i)) (hd2 : 0 < den2 a (row lo hi i)) :
    let r := row lo hi i
    let w : ℝ := r.w
    let n : ℝ := (m/2^i:ℕ)
    let t := z^(2^i:ℕ)
    n*quartic (pr t) (w*theta)*(w*theta)^4 ≤
      (m:ℝ)*(up ((r.w:ℚ)^3*r.V^2/den1 a r):ℝ)*theta^4 ∧
    2*(n-(lag:ℝ))*cubic (pr t) (w*theta)*(w*theta)^3/6+
      (lag:ℝ)*cubic (pr (t^2)) (2*w*theta)*(2*w*theta)^3/6 ≤
      (m:ℝ)*(up ((r.w:ℚ)^2*max (2*r.V*(1-2*r.p)/den1 a r)
        (8*r.U*(1-2*r.q)/den2 a r)):ℝ)*theta^3/6 := by
  let r := row lo hi i
  let w : ℝ := r.w
  let n : ℝ := (m/2^i:ℕ)
  let t := z^(2^i:ℕ)
  let Q : ℝ := (r.V^2/den1 a r:ℚ)
  let A : ℝ := (r.V*(1-2*r.p)/den1 a r:ℚ)
  let B : ℝ := (r.U*(1-2*r.q)/den2 a r:ℚ)
  let J := max (2*A) (8*B)
  obtain ⟨hQ0,hQ,hA0,hA,hB0,hB⟩ :=
    retained_cost_enclosure lo hi a i z theta hlo hlz hzh ht hta hg hd1 hd2
  have hQp : 0 ≤ Q := hQ0.trans hQ
  have hAp : 0 ≤ A := hA0.trans hA
  have hBp : 0 ≤ B := hB0.trans hB
  have hJp : 0 ≤ J := (show 0 ≤ 2*A by positivity).trans (le_max_left _ _)
  have hwn : 0 ≤ w := Nat.cast_nonneg _
  have hnn : 0 ≤ n := Nat.cast_nonneg _
  have hln : (lag:ℝ) ≤ n := by exact_mod_cast hl
  have hcap : w*n ≤ (m:ℝ) := by
    have h : (m/2^i)*2^i ≤ m := Nat.div_mul_le_self _ _
    have hc : n*w ≤ (m:ℝ) := by
      change ((m/2^i:ℕ):ℝ)*((2^i:ℕ):ℝ) ≤ _
      exact_mod_cast h
    linarith only [hc]
  obtain ⟨hqn,hjn⟩ := capacity_normalization (m:ℝ) n w theta Q J hwn ht hQp hJp hcap
  have hqu : w^3*Q ≤ (up ((r.w:ℚ)^3*r.V^2/den1 a r):ℝ) := by
    have h := ru ((r.w:ℚ)^3*r.V^2/den1 a r)
    have he : w^3*Q = (((r.w:ℚ)^3*r.V^2/den1 a r:ℚ):ℝ) := by
      dsimp [w,Q]; push_cast; ring
    exact he.le.trans h
  have hju : w^2*J ≤ (up ((r.w:ℚ)^2*max (2*r.V*(1-2*r.p)/den1 a r)
      (8*r.U*(1-2*r.q)/den2 a r)):ℝ) := by
    have h := ru ((r.w:ℚ)^2*max (2*r.V*(1-2*r.p)/den1 a r)
      (8*r.U*(1-2*r.q)/den2 a r))
    have he : w^2*J = (((r.w:ℚ)^2*max (2*r.V*(1-2*r.p)/den1 a r)
        (8*r.U*(1-2*r.q)/den2 a r):ℚ):ℝ) := by
      dsimp [w,J,A,B]; push_cast
      congr 1
      congr 1 <;> ring
    exact he.le.trans h
  constructor
  · calc
      _ ≤ n*Q*(w*theta)^4 := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQ hnn) (by positivity : 0 ≤ (w*theta)^4)
        exact h
      _ ≤ (m:ℝ)*(w^3*Q)*theta^4 := hqn
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hqu (Nat.cast_nonneg _)) (by positivity)
  · have hg' := cubic_group_bound n (lag:ℝ) w theta
      (cubic (pr t) (w*theta)) (cubic (pr (t^2)) (2*w*theta))
      (Nat.cast_nonneg _) hln hwn ht
    have hmax : max (2*cubic (pr t) (w*theta)) (8*cubic (pr (t^2)) (2*w*theta)) ≤ J :=
      max_le_max (mul_le_mul_of_nonneg_left hA (by norm_num))
        (mul_le_mul_of_nonneg_left hB (by norm_num))
    have hg'' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hnn)
      (show 0 ≤ (w*theta)^3/6 by positivity)
    calc
      _ ≤ n*max (2*cubic (pr t) (w*theta)) (8*cubic (pr (t^2)) (2*w*theta))*(w*theta)^3/6 := hg'
      _ ≤ n*J*(w*theta)^3/6 := by linarith only [hg'',show
        n*max (2*cubic (pr t) (w*theta)) (8*cubic (pr (t^2)) (2*w*theta))*(w*theta)^3/6 =
        (n*max (2*cubic (pr t) (w*theta)) (8*cubic (pr (t^2)) (2*w*theta)))*((w*theta)^3/6) by ring,
        show n*J*(w*theta)^3/6 = (n*J)*((w*theta)^3/6) by ring]
      _ ≤ (m:ℝ)*(w^2*J)*theta^3/6 := hjn
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hju
          (Nat.cast_nonneg m)) (show 0 ≤ theta^3/6 by positivity)
        linarith only [h,show (m:ℝ)*(w^2*J)*theta^3/6=(m:ℝ)*(w^2*J)*(theta^3/6) by ring,
          show (m:ℝ)*(up ((r.w:ℚ)^2*max (2*r.V*(1-2*r.p)/den1 a r)
          (8*r.U*(1-2*r.q)/den2 a r)):ℝ)*theta^3/6 =
          (m:ℝ)*(up ((r.w:ℚ)^2*max (2*r.V*(1-2*r.p)/den1 a r)
          (8*r.U*(1-2*r.q)/den2 a r)):ℝ)*(theta^3/6) by ring]

#print axioms retained_row_capacity

#print axioms probability_enclosure
#print axioms variance_enclosure
#print axioms retained_cost_enclosure
end
end Swarm.BBFM7.ModerateRetainedLedger
