import Swarm.Contributions.BBFM7ModerateLedgerPolarRows

/-! The exact directed variance endpoints of the unchanged moderate
ledger. The floor loss is uniform in the lower band endpoint, and the
omitted reference tail is paid by the original pad. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.ModerateExactVariance
open SingleGeometricLedger ModerateLedgerPolarRows
noncomputable section

def vl (M : ℕ) (lo hi : ℚ) : ℚ :=
  down (sumQ ((rows lo hi).map (fun r => 2*(r.w:ℚ)*r.v*(1-(r.w:ℚ)/M))))

def vu (lo hi : ℚ) : ℚ :=
  up (sumQ ((rows lo hi).map (fun r => 2*(r.w:ℚ)*r.V))+pad)

def term (m : ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  2*((m/2^i:ℕ):ℝ)*((2:ℝ)^i)^2*var (prob (z^(2^i:ℕ)))

def varianceSum (d m : ℕ) (z : ℝ) : ℝ := ∑ i ∈ range d, term m z i

theorem floor_band (m M w : ℕ) (hM : 0 < M) (hm : M ≤ m) (hw : 0 < w) :
    (m:ℝ)*(1-(w:ℝ)/M) ≤ ((m/w:ℕ):ℝ)*(w:ℝ) ∧
      ((m/w:ℕ):ℝ)*(w:ℝ) ≤ (m:ℝ) := by
  have hmod := Nat.mod_lt m hw
  have he : ((m/w:ℕ):ℝ)*(w:ℝ)+((m%w:ℕ):ℝ) = (m:ℝ) := by
    exact_mod_cast (by simpa [mul_comm] using Nat.div_add_mod m w :
      m/w*w+m%w=m)
  have hr : ((m%w:ℕ):ℝ) < (w:ℝ) := by exact_mod_cast hmod
  have hMR : 0 < (M:ℝ) := by exact_mod_cast hM
  have hmR : (M:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : (w:ℝ) ≤ (m:ℝ)*(w:ℝ)/M := by
    apply (le_div_iff₀ hMR).2
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hmR (Nat.cast_nonneg w)
  constructor
  · nlinarith only [he,hr,hp,show (m:ℝ)*(1-(w:ℝ)/M)=(m:ℝ)-(m:ℝ)*(w:ℝ)/M by ring]
  · exact_mod_cast Nat.div_mul_le_self m w

theorem term_nonneg (m : ℕ) (z : ℝ) (i : ℕ) (hz : 0 ≤ z) :
    0 ≤ term m z i := by
  let x := z^(2^i:ℕ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hp : 0 ≤ prob x := by unfold prob; positivity
  have hq : prob x ≤ 1 := by
    unfold prob
    exact (div_le_iff₀ (by linarith : 0 < 1+x)).2 (by linarith)
  unfold term
  change 0 ≤ 2*((m/2^i:ℕ):ℝ)*((2:ℝ)^i)^2*var (prob x)
  exact mul_nonneg (by positivity) (mul_nonneg hp (sub_nonneg.mpr hq))

theorem row_variance (m M i : ℕ) (lo hi : ℚ) (z : ℝ)
    (hM : 2048 ≤ M) (hm : M ≤ m) (hi9 : i < 9)
    (hlo : 0 ≤ (lo:ℝ)) (hlz : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (hg : rowGood (row lo hi i) = true) :
    (m:ℝ)*(2*((row lo hi i).w:ℝ)*((row lo hi i).v:ℝ)*
      (1-((row lo hi i).w:ℝ)/M)) ≤ term m z i ∧
    term m z i ≤ (m:ℝ)*(2*((row lo hi i).w:ℝ)*((row lo hi i).V:ℝ)) := by
  let r := row lo hi i
  let w := (2:ℝ)^i
  let v := var (prob (z^(2^i:ℕ)))
  let c := ((m/2^i:ℕ):ℝ)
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
  have hrv : 0 ≤ (r.v:ℝ) := by exact_mod_cast hgood.2.2.2.2.2.2.2.1
  have he := row_enclosures lo hi z i hlo hlz hzh hg
  have hvL : (r.v:ℝ) ≤ v := he.2.2.2.2.1
  have hvU : v ≤ (r.V:ℝ) := he.2.2.2.2.2.1
  have hfloor := floor_band m M (2^i) (by omega) hm (by positivity)
  push_cast at hfloor
  change (m:ℝ)*(1-w/M) ≤ c*w ∧ c*w ≤ (m:ℝ) at hfloor
  change (m:ℝ)*(2*(r.w:ℝ)*(r.v:ℝ)*(1-(r.w:ℝ)/M)) ≤ 2*c*w^2*v ∧
    2*c*w^2*v ≤ (m:ℝ)*(2*(r.w:ℝ)*(r.V:ℝ))
  rw [hw]
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hfloor.1
      (show 0 ≤ 2*w*(r.v:ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hvL
      (show 0 ≤ 2*c*w^2 by dsimp [c]; positivity)
    nlinarith only [h1,h2]
  · have h1 := mul_le_mul_of_nonneg_left hvU
      (show 0 ≤ 2*c*w^2 by dsimp [c]; positivity)
    have hV0 := (hrv.trans hvL).trans hvU
    have h2 := mul_le_mul_of_nonneg_right hfloor.2
      (show 0 ≤ 2*w*(r.V:ℝ) by positivity)
    nlinarith only [h1,h2]

private theorem sumQ_eq_sum (xs : List ℚ) : sumQ xs = xs.sum := by
  unfold sumQ
  have h (ys : List ℚ) (x : ℚ) : ys.foldl (·+·) x = x+ys.sum := by
    induction ys generalizing x with
    | nil => simp
    | cons y ys ih => simp only [List.foldl_cons,List.sum_cons,ih]; ring
  simpa using h xs 0

private theorem list_range_sum (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
    simp

theorem cast_ledger_sum (lo hi : ℚ) (f : Row → ℚ) :
    (sumQ ((rows lo hi).map f):ℝ) =
      ∑ i ∈ range 9, (f (row lo hi i):ℝ) := by
  rw [sumQ_eq_sum]
  have h (xs : List Row) : ((xs.map f).sum:ℝ) = (xs.map (fun x => (f x:ℝ))).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [List.sum_cons,ih]
  rw [h,rows,List.map_map,← list_range_sum]
  rfl

/-- Uniform omitted scale estimate, with no upper cutoff on m. -/
theorem omitted_variance (m j : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hdec : (2:ℝ)^(9+j)*z^(2^(9+j):ℕ) ≤ (512/10^25:ℝ)*(1/4)^j) :
    term m z (9+j) ≤ (m:ℝ)*((1024/10^25:ℝ)*(1/4)^j) := by
  let w := (2:ℝ)^(9+j)
  let t := z^(2^(9+j):ℕ)
  let c := ((m/2^(9+j):ℕ):ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hp0 : 0 ≤ prob t := by unfold prob; positivity
  have hpt : prob t ≤ t := by
    unfold prob
    apply (div_le_iff₀ (by linarith : 0 < 1+t)).2
    nlinarith only [sq_nonneg t]
  have hv : var (prob t) ≤ t := by unfold var; nlinarith only [hpt,sq_nonneg (prob t)]
  have hcap : c*w ≤ (m:ℝ) := by dsimp [c,w]; exact_mod_cast Nat.div_mul_le_self m (2^(9+j))
  change 2*c*w^2*var (prob t) ≤ _
  calc
    _ ≤ 2*c*w^2*t := mul_le_mul_of_nonneg_left hv (by dsimp [c,w]; positivity)
    _ = (c*w)*(2*(w*t)) := by ring
    _ ≤ (m:ℝ)*(2*(w*t)) := mul_le_mul_of_nonneg_right hcap (by dsimp [w]; positivity)
    _ ≤ _ := by
      change w*t ≤ _ at hdec
      have h := mul_le_mul_of_nonneg_left hdec (show 0 ≤ 2*(m:ℝ) by positivity)
      nlinarith only [h]

private theorem geom_bound (n : ℕ) :
    (∑ j ∈ range n, (1/4:ℝ)^j) ≤ 2 := by
  have h (n : ℕ) : (∑ j ∈ range n, (1/4:ℝ)^j) ≤ 2*(1-(1/4:ℝ)^n) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ,pow_succ]
      nlinarith only [ih,show 0 ≤ (1/4:ℝ)^n by positivity]
  exact (h n).trans (by nlinarith only [show 0 ≤ (1/4:ℝ)^n by positivity])

/-- The same rational lower and upper endpoints appearing in marginData,
not new variance constants. The depth hypothesis is supplied by the
actual source's geometric decay theorem. -/
theorem full_variance_from_decay (n m M : ℕ) (lo hi : ℚ) (z : ℝ)
    (hM : 2048 ≤ M) (hm : M ≤ m) (hlo : 0 ≤ (lo:ℝ))
    (hlz : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (hg : ∀ i < 9, rowGood (row lo hi i) = true)
    (hdec : ∀ j : ℕ, (2:ℝ)^(9+j)*z^(2^(9+j):ℕ) ≤ (512/10^25:ℝ)*(1/4)^j) :
    (m:ℝ)*(vl M lo hi:ℝ) ≤ varianceSum (9+n) m z ∧
      varianceSum (9+n) m z ≤ (m:ℝ)*(vu lo hi:ℝ) := by
  have hz := hlo.trans hlz
  have hm0 : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
  have hlow : (m:ℝ)*(sumQ ((rows lo hi).map
      (fun r => 2*(r.w:ℚ)*r.v*(1-(r.w:ℚ)/M))):ℝ) ≤ varianceSum 9 m z := by
    rw [cast_ledger_sum,Finset.mul_sum,varianceSum]
    apply Finset.sum_le_sum
    intro i hi'
    have h := (row_variance m M i lo hi z hM hm (Finset.mem_range.mp hi') hlo hlz hzh
      (hg i (Finset.mem_range.mp hi'))).1
    push_cast
    exact h
  have hup : varianceSum 9 m z ≤ (m:ℝ)*(sumQ ((rows lo hi).map
      (fun r => 2*(r.w:ℚ)*r.V)):ℝ) := by
    rw [cast_ledger_sum,Finset.mul_sum,varianceSum]
    apply Finset.sum_le_sum
    intro i hi'
    have h := (row_variance m M i lo hi z hM hm (Finset.mem_range.mp hi') hlo hlz hzh
      (hg i (Finset.mem_range.mp hi'))).2
    push_cast
    exact h
  have htail0 : 0 ≤ ∑ j ∈ range n, term m z (9+j) :=
    Finset.sum_nonneg (fun j _ => term_nonneg m z (9+j) hz)
  have htail : (∑ j ∈ range n, term m z (9+j)) ≤ (m:ℝ)*(pad:ℝ) := by
    calc
      _ ≤ ∑ j ∈ range n, (m:ℝ)*((1024/10^25:ℝ)*(1/4)^j) :=
        Finset.sum_le_sum (fun j _ => omitted_variance m j z hz (hdec j))
      _ = (m:ℝ)*(1024/10^25:ℝ)*(∑ j ∈ range n, (1/4:ℝ)^j) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (geom_bound n)
          (show 0 ≤ (m:ℝ)*(1024/10^25:ℝ) by positivity)
        norm_num [pad]
        nlinarith only [h,hm0]
  have he : varianceSum (9+n) m z = varianceSum 9 m z +
      ∑ j ∈ range n, term m z (9+j) := by simp only [varianceSum,Finset.sum_range_add]
  rw [he]
  constructor
  · have hd : (vl M lo hi:ℝ) ≤ (sumQ ((rows lo hi).map
        (fun r => 2*(r.w:ℚ)*r.v*(1-(r.w:ℚ)/M))):ℝ) := by
      unfold vl
      exact_mod_cast down_le _
    have h := mul_le_mul_of_nonneg_left hd hm0
    linarith only [h,hlow,htail0]
  · have hu : (sumQ ((rows lo hi).map (fun r => 2*(r.w:ℚ)*r.V)):ℝ)+(pad:ℝ)
        ≤ (vu lo hi:ℝ) := by
      unfold vu
      have h : ((sumQ ((rows lo hi).map (fun r => 2*(r.w:ℚ)*r.V))+pad:ℚ):ℝ) ≤
        (up (sumQ ((rows lo hi).map (fun r => 2*(r.w:ℚ)*r.V))+pad):ℝ) := by
          exact_mod_cast le_up _
      push_cast at h
      exact h
    have h := mul_le_mul_of_nonneg_left hu hm0
    nlinarith only [h,hup,htail]

end
#print axioms floor_band
#print axioms row_variance
#print axioms omitted_variance
#print axioms full_variance_from_decay
end Swarm.BBFM7.ModerateExactVariance
