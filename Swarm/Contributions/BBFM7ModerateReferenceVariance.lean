import Swarm.Contributions.BBFM7ModerateLiteralPolarBudget

/-! Reference variance soundness for the unchanged directed scalar ledger.
Retain the true floor capacity and sum every omitted dyadic layer.
No upper bound on m or exhausting depth is used. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.ModerateReferenceVariance
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open SingleGeometricLedger
noncomputable section
set_option maxHeartbeats 4000000

def lower (M : ℕ) (lo hi : ℚ) : ℚ :=
  down (sumQ ((rows lo hi).map (fun r => 2*(r.w:ℚ)*r.v*(1-(r.w:ℚ)/M))))

def upper (lo hi : ℚ) : ℚ :=
  up (sumQ ((rows lo hi).map (fun r => 2*(r.w:ℚ)*r.V))+pad)

private theorem sumQ_eq_sum (xs : List ℚ) : sumQ xs = xs.sum := by
  unfold sumQ
  have h (ys : List ℚ) (x : ℚ) : ys.foldl (·+·) x = x+ys.sum := by
    induction ys generalizing x with
    | nil => simp
    | cons y ys ih => simp only [List.foldl_cons,List.sum_cons,ih]; ring
  simpa using h xs 0

private theorem cast_row_sum {α : Type} (xs : List α) (f : α → ℚ) :
    (sumQ (xs.map f):ℝ) = (xs.map (fun x => (f x:ℝ))).sum := by
  rw [sumQ_eq_sum]
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons,ih]

private theorem row_sum_cast (lo hi : ℚ) (f : Row → ℚ) :
    (sumQ ((rows lo hi).map f):ℝ) =
      ∑ i ∈ range 9, (f (row lo hi i):ℝ) := by
  rw [cast_row_sum,rows,List.map_map]
  exact range_map_sum _ _

/-- Both floor inequalities, with lower row-band endpoint M, not m. -/
theorem floor_bounds (m M w : ℕ) (hM : 0 < M) (hm : M ≤ m) (hw : 0 < w) :
    (m:ℝ)*(1-(w:ℝ)/M) ≤ ((m/w:ℕ):ℝ)*(w:ℝ) ∧
      ((m/w:ℕ):ℝ)*(w:ℝ) ≤ (m:ℝ) := by
  have hM0 : 0 < (M:ℝ) := by exact_mod_cast hM
  have hw0 : 0 < (w:ℝ) := by exact_mod_cast hw
  have hmm : (M:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hdiv := Nat.mod_add_div m w
  have hmod := Nat.mod_lt m hw
  have hn : m ≤ (m/w)*w+w := by
    rw [Nat.mul_comm (m/w) w]
    omega
  have hr : (m:ℝ) ≤ ((m/w:ℕ):ℝ)*(w:ℝ)+(w:ℝ) := by exact_mod_cast hn
  have hratio := mul_le_mul_of_nonneg_right hmm (show 0 ≤ (w:ℝ)/M by positivity)
  have he : (M:ℝ)*((w:ℝ)/M)=(w:ℝ) := by field_simp
  rw [he] at hratio
  exact ⟨by nlinarith only [hr,hratio],by exact_mod_cast Nat.div_mul_le_self m w⟩

private theorem variance_nonneg_le (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ variance (probability x) ∧ variance (probability x) ≤ x := by
  obtain ⟨hp0,hp1⟩ := probability_bounds x hx
  have hp : probability x ≤ x := by
    unfold probability
    apply (div_le_iff₀ (by linarith : 0 < 1+x)).2
    nlinarith only [sq_nonneg x]
  unfold variance
  exact ⟨mul_nonneg hp0 (sub_nonneg.mpr hp1),by nlinarith only [hp,sq_nonneg (probability x)]⟩

/-- Full arbitrary-depth reference variance lies in the literal ledger
interval [m*vl,m*vu]; the omitted variance is absorbed by its existing pad. -/
theorem reference_variance_bounds (n m M : ℕ) (lo hi : ℚ) (z : ℝ)
    (hM : 0 < M) (hm : M ≤ m) (hz : 0 < z) (hz1 : z ≤ 8/9)
    (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (hg : ∀ i < 9, rowGood (row lo hi i) = true) :
    (m:ℝ)*(lower M lo hi:ℝ) ≤ refVariance (9+n) m z ∧
      refVariance (9+n) m z ≤ (m:ℝ)*(upper lo hi:ℝ) := by
  let w (i : ℕ) : ℝ := (2:ℝ)^i
  let v (i : ℕ) : ℝ := variance (probability (levelTilt i z))
  let F (i : ℕ) : ℝ := 2*(levelRow i m:ℝ)*(w i)^2*v i
  have hv (i : ℕ) : 0 ≤ v i ∧ v i ≤ levelTilt i z := by
    exact variance_nonneg_le _ (levelTilt_range i z hz (by linarith)).1.le
  have hF (i : ℕ) : 0 ≤ F i := by
    dsimp [F]
    exact mul_nonneg (by positivity) (hv i).1
  have hlo : (m:ℝ)*(∑ i ∈ range 9,
      2*w i*((row lo hi i).v:ℝ)*(1-w i/M)) ≤ ∑ i ∈ range 9,F i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi'
    have hr := ModerateLedgerPolarRows.row_enclosures lo hi z i hl hzl hzh
      (hg i (Finset.mem_range.mp hi'))
    have hvl : ((row lo hi i).v:ℝ) ≤ v i := by
      simpa only [v,levelTilt_pow,variance,probability,ModerateLedgerPolarRows.var,
        ModerateLedgerPolarRows.prob] using hr.2.2.2.2.1
    have hgood := hg i (Finset.mem_range.mp hi')
    simp only [rowGood,decide_eq_true_eq] at hgood
    have hv0 : 0 ≤ ((row lo hi i).v:ℝ) := by exact_mod_cast hgood.2.2.2.2.2.2.2.1
    have hb := floor_bounds m M (2^i) hM hm (by positivity)
    simp only [Nat.cast_pow,Nat.cast_ofNat] at hb
    change (m:ℝ)*(1-w i/M) ≤ ((m/2^i:ℕ):ℝ)*w i ∧ _ at hb
    rw [← levelRow_div] at hb
    have h1 := mul_le_mul_of_nonneg_right hb.1 (show 0 ≤ 2*w i*((row lo hi i).v:ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hvl (show 0 ≤ 2*(levelRow i m:ℝ)*(w i)^2 by positivity)
    dsimp [F]
    nlinarith only [h1,h2]
  have hhi : (∑ i ∈ range 9,F i) ≤ (m:ℝ)*(∑ i ∈ range 9,2*w i*((row lo hi i).V:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi'
    have hr := ModerateLedgerPolarRows.row_enclosures lo hi z i hl hzl hzh
      (hg i (Finset.mem_range.mp hi'))
    have hvu : v i ≤ ((row lo hi i).V:ℝ) := by
      simpa only [v,levelTilt_pow,variance,probability,ModerateLedgerPolarRows.var,
        ModerateLedgerPolarRows.prob] using hr.2.2.2.2.2.1
    have hv0 := (hv i).1.trans hvu
    have hb := (floor_bounds m M (2^i) hM hm (by positivity)).2
    simp only [Nat.cast_pow,Nat.cast_ofNat,← levelRow_div] at hb
    change (levelRow i m:ℝ)*w i ≤ (m:ℝ) at hb
    have h1 := mul_le_mul_of_nonneg_left hvu (show 0 ≤ 2*(levelRow i m:ℝ)*(w i)^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*w i*((row lo hi i).V:ℝ) by positivity)
    dsimp [F]
    nlinarith only [h1,h2]
  let g (j : ℕ) : ℝ := (1024/10^25:ℝ)*(1/4)^j
  have htail : (∑ j ∈ range n,F (9+j)) ≤ (m:ℝ)*(pad:ℝ) := by
    calc
      _ ≤ ∑ j ∈ range n,(m:ℝ)*g j := by
        apply Finset.sum_le_sum
        intro j _
        let i := 9+j
        have hb := (floor_bounds m M (2^i) hM hm (by positivity)).2
        simp only [Nat.cast_pow,Nat.cast_ofNat,← levelRow_div] at hb
        change (levelRow i m:ℝ)*w i ≤ (m:ℝ) at hb
        have hd := ModerateNormalizedSuffix.depth_nine_decay j z hz hz1
        change w i*levelTilt i z ≤ _ at hd
        have h1 := mul_le_mul_of_nonneg_left (hv i).2 (show 0 ≤ 2*(levelRow i m:ℝ)*(w i)^2 by positivity)
        have h2 := mul_le_mul_of_nonneg_right hb (show 0 ≤ 2*w i*levelTilt i z by
          exact mul_nonneg (by positivity) (levelTilt_range i z hz (by linarith)).1.le)
        have h3 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*(m:ℝ) by positivity)
        change F i ≤ (m:ℝ)*g j
        dsimp [F,g]
        nlinarith only [h1,h2,h3]
      _ = (m:ℝ)*(∑ j ∈ range n,g j) := by rw [Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := AllTiltDisplacement.finite_decay_sum g n (fun j => by dsimp [g]; positivity)
          (fun j => by dsimp [g]; rw [pow_succ (1/4:ℝ) j]; nlinarith only [show 0 ≤ (1/4:ℝ)^j by positivity])
        exact h.trans (by norm_num [g,pad])
  have htail0 : 0 ≤ ∑ j ∈ range n,F (9+j) := Finset.sum_nonneg (fun j _ => hF (9+j))
  have hL : (lower M lo hi:ℝ) ≤ ∑ i ∈ range 9,
      2*w i*((row lo hi i).v:ℝ)*(1-w i/M) := by
    have h := down_le (sumQ ((rows lo hi).map (fun r => 2*(r.w:ℚ)*r.v*(1-(r.w:ℚ)/M))))
    have h' : (lower M lo hi:ℝ) ≤
        (sumQ ((rows lo hi).map (fun r => 2*(r.w:ℚ)*r.v*(1-(r.w:ℚ)/M))):ℝ) := by
      unfold lower
      exact_mod_cast h
    rw [row_sum_cast] at h'
    convert h' using 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w,row]
    push_cast
    rfl
  have hH : (∑ i ∈ range 9,2*w i*((row lo hi i).V:ℝ))+(pad:ℝ) ≤ (upper lo hi:ℝ) := by
    have h := le_up (sumQ ((rows lo hi).map (fun r => 2*(r.w:ℚ)*r.V))+pad)
    have h' : (sumQ ((rows lo hi).map (fun r => 2*(r.w:ℚ)*r.V))+pad:ℚ) ≤ upper lo hi := h
    have h'' : ((sumQ ((rows lo hi).map (fun r => 2*(r.w:ℚ)*r.V))+pad:ℚ):ℝ) ≤ (upper lo hi:ℝ) := by exact_mod_cast h'
    push_cast at h''
    rw [row_sum_cast] at h''
    convert h'' using 2
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w,row]
    push_cast
    rfl
  change _ ≤ ∑ i ∈ range (9+n),F i ∧ ∑ i ∈ range (9+n),F i ≤ _
  rw [Finset.sum_range_add]
  constructor
  · have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ (m:ℝ) by positivity)
    linarith only [h,hlo,htail0]
  · have h := mul_le_mul_of_nonneg_left hH (show 0 ≤ (m:ℝ) by positivity)
    nlinarith only [h,hhi,htail]

/-- Extract the original guard, not a separate lower-variance premise. -/
theorem accepted_variance_guards (M : ℕ) (U : Option ℕ) (c : Cell)
    (ha : accept M U c = true) :
    let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
    let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
    let a : ℚ := (c.a:ℚ)/256
    2048≤M ∧ c.l<c.u ∧ c.u≤4096 ∧ 0<a ∧ a≤1-hi ∧
      (4/(1-hi))*a≤3/2 ∧ 0<lower M lo hi ∧ lower M lo hi≤upper lo hi := by
  let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
  let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
  let a : ℚ := (c.a:ℚ)/256
  have hbase : 2048≤M ∧ c.l<c.u ∧ c.u≤4096 ∧ 0<a ∧ a≤1-hi ∧
      (4/(1-hi))*a≤3/2 := by
    by_contra h
    have hn : marginData M U c = none := by
      unfold marginData
      change (if ¬ (2048≤M ∧ c.l<c.u ∧ c.u≤4096 ∧ 0<a ∧ a≤1-hi ∧
        (4/(1-hi))*a≤3/2) then none else _) = none
      rw [ite_eq_left h]
    simp [accept,hn] at ha
  have hvar : 0<lower M lo hi ∧ lower M lo hi≤upper lo hi := by
    by_contra h
    have hf : decide (0<lower M lo hi ∧ lower M lo hi≤upper lo hi) = false :=
      decide_eq_false_iff_not.mpr h
    unfold lower upper at hf
    have hf' : decide (0<down (sumQ ((rows (1/3+5*(c.l:ℚ)/(9*4096)) (1/3+5*(c.u:ℚ)/(9*4096))).map
        (fun r => 2*(r.w:ℚ)*r.v*(1-(r.w:ℚ)/M)))) ∧
        down (sumQ ((rows (1/3+5*(c.l:ℚ)/(9*4096)) (1/3+5*(c.u:ℚ)/(9*4096))).map
        (fun r => 2*(r.w:ℚ)*r.v*(1-(r.w:ℚ)/M)))) ≤
        up (sumQ ((rows (1/3+5*(c.l:ℚ)/(9*4096)) (1/3+5*(c.u:ℚ)/(9*4096))).map
        (fun r => 2*(r.w:ℚ)*r.V))+pad)) = false := hf
    have hn : marginData M U c = none := by
      simp only [marginData,hf',Bool.not_false,Bool.true_or,ite_true,ite_self]
    simp [accept,hn] at ha
  exact ⟨hbase.1,hbase.2.1,hbase.2.2.1,hbase.2.2.2.1,hbase.2.2.2.2.1,
    hbase.2.2.2.2.2,hvar.1,hvar.2⟩

/-- The reference-variance bound has no external row or variance
assumptions: acceptance is the existing scalar certificate. -/
theorem accepted_reference_variance (n m M : ℕ) (U : Option ℕ) (c : Cell) (z : ℝ)
    (hm : M≤m) (hz : 0<z) (hz1 : z≤8/9)
    (hl : (1/3:ℝ)+5*(c.l:ℝ)/(9*4096)≤z)
    (hh : z≤(1/3:ℝ)+5*(c.u:ℝ)/(9*4096))
    (ha : accept M U c = true) :
    let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
    let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
    0 < (lower M lo hi:ℝ) ∧
      (m:ℝ)*(lower M lo hi:ℝ) ≤ refVariance (9+n) m z ∧
      refVariance (9+n) m z ≤ (m:ℝ)*(upper lo hi:ℝ) := by
  let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
  let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
  have hguard := accepted_variance_guards M U c ha
  have hM : 0<M := by have := hguard.1; omega
  have hl0 : 0≤(lo:ℝ) := by unfold lo; push_cast; positivity
  have hzl : (lo:ℝ)≤z := by unfold lo; push_cast; exact hl
  have hzh : z≤(hi:ℝ) := by unfold hi; push_cast; exact hh
  have h := reference_variance_bounds n m M lo hi z hM hm hz hz1 hl0 hzl hzh
    (ModerateLiteralPolarBudget.accepted_polar_guards M U c ha).1
  exact ⟨by exact_mod_cast hguard.2.2.2.2.2.2.1,h.1,h.2⟩

/-- The exact expression used by DeterministicModerateSource.localReserve
in #542, with the lower tilt endpoint and the slab's upper frequency. -/
def analyticReserveRow (M : ℕ) (z t : ℝ) (i : ℕ) : ℝ :=
  let w := (2:ℝ)^i
  let x := z^(2^i:ℕ)
  if w*t ≤ 2 then
    w/2*(1-w/(M:ℝ)) *
      min (2*(x/(1+x)^2)*(1-(t*w/2)^2/6)^2)
          (4*(x^2/(1+x^2)^2)*(1-(t*w)^2/6)^2)
  else 0

def analyticReserve (M : ℕ) (z t : ℝ) : ℝ :=
  ∑ i ∈ range 9, analyticReserveRow M z t i

private lemma logistic_variance_eq (x : ℝ) (hx : 0≤x) :
    ModerateLedgerPolarRows.var (ModerateLedgerPolarRows.prob x) = x/(1+x)^2 := by
  unfold ModerateLedgerPolarRows.var ModerateLedgerPolarRows.prob
  have h : 1+x ≠ 0 := by linarith
  field_simp [h]
  ring

/-- Every rounded reserve row is bounded by the literal analytic
all-path reserve; the zeroed rows and max floor guard are preserved. -/
theorem reserve_sound (M : ℕ) (lo hi a : ℚ)
    (hM : 2048≤M) (hl : 0≤(lo:ℝ)) (hh : (lo:ℝ)≤(hi:ℝ))
    (hg : ∀ i < 9, rowGood (row lo hi i) = true) :
    (rawReserve M a (rows lo hi):ℝ) ≤ analyticReserve M (lo:ℝ) (a:ℝ) := by
  unfold rawReserve analyticReserve
  rw [row_sum_cast]
  apply Finset.sum_le_sum
  intro i hi'
  let r := row lo hi i
  let w : ℝ := (2:ℝ)^i
  let x : ℝ := (lo:ℝ)^(2^i:ℕ)
  have hw0 : 0≤w := by dsimp [w]; positivity
  have hw : w≤256 := by
    dsimp [w]
    calc
      (2:ℝ)^i ≤ 2^8 := pow_le_pow_right₀ (by norm_num) (by have := mem_range.mp hi'; omega)
      _ = 256 := by norm_num
  have hM' : (2048:ℝ)≤(M:ℝ) := by exact_mod_cast hM
  have hM0 : 0 < (M:ℝ) := by linarith
  have hfloor : 0≤1-w/(M:ℝ) := by
    have h := (div_le_iff₀ hM0).2 (by linarith : w≤1*(M:ℝ))
    linarith
  have hrw : (r.w:ℝ)=w := by dsimp [r,row,w]; push_cast; rfl
  have hbox := ModerateLedgerPolarRows.row_enclosures lo hi (lo:ℝ) i hl le_rfl hh
    (hg i (mem_range.mp hi'))
  have hv : (r.v:ℝ)≤x/(1+x)^2 := by
    have h := hbox.2.2.2.2.1
    change (r.v:ℝ) ≤ ModerateLedgerPolarRows.var (ModerateLedgerPolarRows.prob x) at h
    rwa [logistic_variance_eq x (by dsimp [x]; positivity)] at h
  have hu : (r.u:ℝ)≤x^2/(1+x^2)^2 := by
    have h := hbox.2.2.2.2.2.2.1
    change (r.u:ℝ) ≤ ModerateLedgerPolarRows.var (ModerateLedgerPolarRows.prob (x^2)) at h
    rwa [logistic_variance_eq (x^2) (sq_nonneg x)] at h
  change ((if a*(r.w:ℚ)≤2 then
    (r.w:ℚ)*max 0 (1-(r.w:ℚ)/M)*
      min (2*r.v*(1-(a*(r.w:ℚ)/2)^2/6)^2)
        (4*r.u*(1-(a*(r.w:ℚ))^2/6)^2)/2 else 0:ℚ):ℝ) ≤ _
  unfold analyticReserveRow
  change _ ≤ if w*(a:ℝ)≤2 then
    w/2*(1-w/(M:ℝ))*
      min (2*(x/(1+x)^2)*(1-((a:ℝ)*w/2)^2/6)^2)
        (4*(x^2/(1+x^2)^2)*(1-((a:ℝ)*w)^2/6)^2) else 0
  by_cases h : a*(r.w:ℚ)≤2
  · have hR : (a:ℝ)*(r.w:ℝ)≤2 := by exact_mod_cast h
    rw [hrw] at hR
    have hR' : w*(a:ℝ)≤2 := by linarith
    rw [ite_eq_left h,ite_eq_left hR']
    push_cast
    rw [hrw,max_eq_right hfloor]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ)≤2))
      (sq_nonneg (1-((a:ℝ)*w/2)^2/6))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤4))
      (sq_nonneg (1-((a:ℝ)*w)^2/6))
    have hm := min_le_min h1 h2
    have hp := mul_le_mul_of_nonneg_left hm (show 0≤w/2*(1-w/(M:ℝ)) by positivity)
    nlinarith only [hp]
  · have hR : 2 < (a:ℝ)*(r.w:ℝ) := by exact_mod_cast (lt_of_not_ge h)
    rw [hrw] at hR
    have hR' : ¬ w*(a:ℝ)≤2 := by linarith
    rw [ite_eq_right h,ite_eq_right hR']
    norm_num

/-- The normalized ledger rate is safe in the negative error term.
It is no larger than the analytic rate, even for exterior slab endpoints. -/
theorem normalized_damping (M m : ℕ) (lo hi a : ℚ) (V : ℝ)
    (hM : 2048≤M) (hl : 0≤(lo:ℝ)) (hh : (lo:ℝ)≤(hi:ℝ))
    (hg : ∀ i < 9, rowGood (row lo hi i) = true)
    (hvu : 0<(upper lo hi:ℝ)) (hV : V≤(m:ℝ)*(upper lo hi:ℝ))
    (hd : 0≤(damp M a (upper lo hi) (rows lo hi):ℝ)) :
    (damp M a (upper lo hi) (rows lo hi):ℝ)*V ≤
      (m:ℝ)*analyticReserve M (lo:ℝ) (a:ℝ) := by
  have h := down_le (rawReserve M a (rows lo hi)/upper lo hi)
  have h' : (damp M a (upper lo hi) (rows lo hi):ℝ)≤
      (rawReserve M a (rows lo hi):ℝ)/(upper lo hi:ℝ) := by
    unfold damp
    exact_mod_cast h
  have hb := (le_div_iff₀ hvu).1 h'
  have hc := mul_le_mul_of_nonneg_left hV hd
  have he := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m)
  have hf := mul_le_mul_of_nonneg_left (reserve_sound M lo hi a hM hl hh hg) (Nat.cast_nonneg m)
  nlinarith only [hc,he,hf]

end
#print axioms reserve_sound
#print axioms normalized_damping
#print axioms accepted_variance_guards
#print axioms accepted_reference_variance
#print axioms floor_bounds
#print axioms reference_variance_bounds
end Swarm.BBFM7.ModerateReferenceVariance
