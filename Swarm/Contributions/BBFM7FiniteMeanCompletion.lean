import Swarm.Contributions.BBFM7SourceDeficitPayment

/-! The unbounded-count branch of the directed certificate needs the
geometric mean and a variance upper bound, not an infinite probability
space. Translate each finite clipped comparator by its missing mean.
This keeps the variance unchanged and increases every monotone payoff.
The actual dyadic paths remain dependent. -/

namespace Swarm.BBFM7.FiniteMeanCompletion

open DirectedExp DirectedScalarReplay ClippedGeometricLaw
open ClippedDeficitPayment DirectedFiniteDominator SourceDeficitWindow
open ExcessDecoder

noncomputable section

def infMean (r : ℝ) : ℝ := r/(1-r)
def infVar (r : ℝ) : ℝ := r/(1-r)^2

theorem clipped_mean_var_bound (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    clippedMean r K ≤ infMean r ∧
    clippedSecond r K-(clippedMean r K)^2 ≤ infVar r := by
  have hd : 0 < 1-r := sub_pos.mpr hr1
  have hm0 : 0 ≤ infMean r := div_nonneg hr hd.le
  have hv0 : 0 ≤ infVar r := div_nonneg hr (sq_nonneg _)
  have heM : r*(1+infMean r)=infMean r := by
    unfold infMean
    field_simp [ne_of_gt hd]
    <;> ring
  have he1 : 1+infMean r=1/(1-r) := by
    unfold infMean
    field_simp [ne_of_gt hd]
    <;> ring
  have heV : r*infVar r+r*(1-r)*(1+infMean r)^2=infVar r := by
    rw [he1]
    unfold infVar
    field_simp [ne_of_gt hd]
    <;> ring
  induction K with
  | zero => simpa [clippedMean,clippedSecond] using And.intro hm0 hv0
  | succ K ih =>
    have hM := mul_le_mul_of_nonneg_left (add_le_add_left ih.1 1) hr
    have hsq := pow_le_pow_left₀ (show 0≤1+clippedMean r K by
      linarith only [clippedMean_nonneg r hr K]) (add_le_add_left ih.1 1) 2
    have hV := add_le_add (mul_le_mul_of_nonneg_left ih.2 hr)
      (mul_le_mul_of_nonneg_left hsq (mul_nonneg hr hd.le))
    constructor
    · rw [clippedMean_shift,← heM]
      exact hM
    · calc
        clippedSecond r (K+1)-(clippedMean r (K+1))^2 =
            r*(clippedSecond r K-(clippedMean r K)^2)+
            r*(1-r)*(1+clippedMean r K)^2 := by
              rw [clippedSecond_shift,clippedMean_shift]
              ring
        _ ≤ r*infVar r+r*(1-r)*(1+infMean r)^2 := hV
        _ = infVar r := heV

def meanSum : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | d+1, r, c => c 0*infMean (r 0)+meanSum d (fun i => r (i+1)) (fun i => c (i+1))

def varSum : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | d+1, r, c => c 0^2*infVar (r 0)+varSum d (fun i => r (i+1)) (fun i => c (i+1))

theorem finite_moments_le (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ) (c : ℕ → ℝ)
    (hr : ∀ i, 0≤r i) (hr1 : ∀ i, r i<1) (hc : ∀ i, 0≤c i) :
    totalMean d r K c≤meanSum d r c ∧ totalVar d r K c≤varSum d r c := by
  induction d generalizing r K c with
  | zero => simp [totalMean,totalVar,meanSum,varSum]
  | succ d ih =>
    have h := clipped_mean_var_bound (r 0) (hr 0) (hr1 0) (K 0)
    have ht := ih (fun i => r (i+1)) (fun i => K (i+1)) (fun i => c (i+1))
      (fun i => hr (i+1)) (fun i => hr1 (i+1)) (fun i => hc (i+1))
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left h.1 (hc 0)) ht.1,
      add_le_add (mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)) ht.2⟩

/-- All three signed payments, on an arbitrary finite clipped product,
from the infinite-mean/variance formula used by the executable checker.
The proof uses no limit theorem or infinite product law. -/
theorem finite_payoffs_from_infinite_moments (d : ℕ) (r : ℕ → ℝ) (K : ℕ → ℕ)
    (c : ℕ → ℝ) (x : ℝ) (hx : 0≤x)
    (hr : ∀ i, 0≤r i) (hr1 : ∀ i, r i<1) (hc : ∀ i, 0≤c i)
    (ml mh v : ℚ) (hl0 : 0≤ml) (hv0 : 0≤v)
    (hl : (ml:ℝ)≤x+meanSum d r c) (hu : x+meanSum d r c≤(mh:ℝ))
    (hv : varSum d r c≤(v:ℝ)) :
    Real.sqrt (affineEval d r K c x signedEnvelope)≤((roundedPay ml mh v).1:ℝ) ∧
    affineEval d r K c x adverse≤((roundedPay ml mh v).2.1:ℝ) ∧
    Real.sqrt (affineEval d r K c x adverseSquare)≤((roundedPay ml mh v).2.2:ℝ) := by
  have hm := finite_moments_le d r K c hr hr1 hc
  let x' := x+meanSum d r c-totalMean d r K c
  have hxx : x≤x' := by dsimp [x']; linarith only [hm.1]
  have he : x'+totalMean d r K c=x+meanSum d r c := by dsimp [x']; ring
  have hp := roundedPay_sound d r K hr (fun i => (hr1 i).le) c x' ml mh v
    hl0 hv0 (by rw [he]; exact hl) (by rw [he]; exact hu) (hm.2.trans hv)
  have hmono (f : ℝ → ℝ) (hf : ∀ a b, 0≤a → a≤b → f a≤f b) :
      affineEval d r K c x f≤affineEval d r K c x' f := by
    rw [affineEval_eq,affineEval_eq]
    apply clipJoint_mono d r K hr (fun i => (hr1 i).le)
    intro e
    apply hf _ _ (score_nonneg d c x hx hc e)
    unfold score
    exact add_le_add_right hxx _
  exact ⟨(Real.sqrt_le_sqrt (hmono signedEnvelope signedEnvelope_mono)).trans hp.1,
    (hmono adverse (fun a b _ h => adverse_mono a b h)).trans hp.2.1,
    (Real.sqrt_le_sqrt (hmono adverseSquare (fun a b _ h =>
      adverseSquare_mono a b h))).trans hp.2.2⟩

def unboundedStep (p : ℚ × ℚ × ℚ) (t : Term) : ℚ × ℚ × ℚ :=
  (p.1+down (t.coeff*(t.ratio/(1-t.ratio))),
   p.2.1+up (t.coeff*(t.ratio/(1-t.ratio))),
   p.2.2+up (t.coeff*t.coeff*(t.ratio/(1-t.ratio)^2)))

def unboundedInitial (rs : List Row) (cut : ℕ) : ℚ :=
  sumQ ((selected rs cut).map Row.ac)

def unboundedStats (rs : List Row) (cut : ℕ) : ℚ × ℚ × ℚ :=
  let x := unboundedInitial rs cut
  (terms rs cut 0).foldl unboundedStep (x,x,0)

theorem fold_unbounded_sound (ts : List Term) (p : ℚ × ℚ × ℚ) (x y : ℝ)
    (hv : ∀ t ∈ ts, ValidTerm t)
    (hp0 : 0≤p.1) (hpV : 0≤p.2.2)
    (hpl : (p.1:ℝ)≤x) (hpu : x≤(p.2.1:ℝ)) (hpv : y≤(p.2.2:ℝ)) :
    let q := ts.foldl unboundedStep p
    0≤q.1 ∧ 0≤q.2.2 ∧
    (q.1:ℝ)≤x+meanSum ts.length (R ts) (C ts) ∧
    x+meanSum ts.length (R ts) (C ts)≤(q.2.1:ℝ) ∧
    y+varSum ts.length (R ts) (C ts)≤(q.2.2:ℝ) := by
  induction ts generalizing p x y with
  | nil =>
    simpa only [List.foldl_nil,List.length_nil,meanSum,varSum,add_zero] using
      And.intro hp0 (And.intro hpV (And.intro hpl (And.intro hpu hpv)))
  | cons t ts ih =>
    obtain ⟨hc,hr,hr1⟩ := hv t (by simp)
    let M := t.ratio/(1-t.ratio)
    let V := t.ratio/(1-t.ratio)^2
    have hM : 0≤M := div_nonneg hr (sub_nonneg.mpr hr1.le)
    have hV : 0≤V := div_nonneg hr (sq_nonneg _)
    have h1 : 0≤(unboundedStep p t).1 := add_nonneg hp0
      (down_nonneg _ (mul_nonneg hc hM))
    have h2 : 0≤(unboundedStep p t).2.2 := add_nonneg hpV
      ((mul_nonneg (mul_nonneg hc hc) hV).trans (le_up _))
    have hl : ((unboundedStep p t).1:ℝ)≤x+(t.coeff:ℝ)*(M:ℝ) := by
      change ((p.1+down (t.coeff*M)):ℝ)≤_
      have h : (down (t.coeff*M):ℝ)≤(t.coeff:ℝ)*(M:ℝ) := by exact_mod_cast down_le (t.coeff*M)
      push_cast
      linarith only [hpl,h]
    have hu : x+(t.coeff:ℝ)*(M:ℝ)≤((unboundedStep p t).2.1:ℝ) := by
      change _≤((p.2.1+up (t.coeff*M)):ℝ)
      have h : (t.coeff:ℝ)*(M:ℝ)≤(up (t.coeff*M):ℝ) := by exact_mod_cast le_up (t.coeff*M)
      push_cast
      linarith only [hpu,h]
    have hv' : y+(t.coeff:ℝ)^2*(V:ℝ)≤((unboundedStep p t).2.2:ℝ) := by
      change _≤((p.2.2+up (t.coeff*t.coeff*V)):ℝ)
      have h : (t.coeff:ℝ)*(t.coeff:ℝ)*(V:ℝ)≤(up (t.coeff*t.coeff*V):ℝ) := by
        exact_mod_cast le_up (t.coeff*t.coeff*V)
      push_cast
      linarith only [hpv,h]
    have hh := ih (unboundedStep p t) (x+(t.coeff:ℝ)*(M:ℝ))
      (y+(t.coeff:ℝ)^2*(V:ℝ)) (fun u hu => hv u (by simp [hu])) h1 h2 hl hu hv'
    dsimp only at hh ⊢
    rw [List.foldl_cons]
    have hm : meanSum (t::ts).length (R (t::ts)) (C (t::ts)) =
        (t.coeff:ℝ)*(M:ℝ)+meanSum ts.length (R ts) (C ts) := by
      simp only [List.length_cons,meanSum,R,C,List.getD_cons_zero,List.getD_cons_succ,
        M,infMean,Rat.cast_div,Rat.cast_sub,Rat.cast_one]
    have hvv : varSum (t::ts).length (R (t::ts)) (C (t::ts)) =
        (t.coeff:ℝ)^2*(V:ℝ)+varSum ts.length (R ts) (C ts) := by
      simp only [List.length_cons,varSum,R,C,List.getD_cons_zero,List.getD_cons_succ,
        V,infVar,Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_pow]
    rw [hm,hvv]
    simpa only [add_assoc] using hh

theorem unbounded_initial_nonneg (rs : List Row) (cut : ℕ)
    (ha : ∀ r∈rs, 0≤r.ac) : 0≤unboundedInitial rs cut := by
  unfold unboundedInitial
  apply sumQ_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨r,hr,rfl⟩
  exact ha r (List.mem_filter.mp hr).1

/-- The *same* fold as the none branch of the directed checker,
with arbitrary finite comparison caps K. -/
theorem unbounded_stats_payoffs (rs : List Row) (cut : ℕ) (K : ℕ → ℕ)
    (ha : ∀ r∈rs, 0≤r.ac)
    (hr : ∀ r∈selected rs cut, 0≤r.rho ∧ r.rho<1) :
    let ts := terms rs cut 0
    let x := (unboundedInitial rs cut:ℝ)
    let p := unboundedStats rs cut
    let q := roundedPay p.1 p.2.1 p.2.2
    Real.sqrt (affineEval ts.length (R ts) K (C ts) x signedEnvelope)≤(q.1:ℝ) ∧
    affineEval ts.length (R ts) K (C ts) x adverse≤(q.2.1:ℝ) ∧
    Real.sqrt (affineEval ts.length (R ts) K (C ts) x adverseSquare)≤(q.2.2:ℝ) := by
  let ts := terms rs cut 0
  let x := unboundedInitial rs cut
  have hx := unbounded_initial_nonneg rs cut ha
  have hv := terms_valid rs cut 0 ha hr
  have hh := fold_unbounded_sound ts (x,x,0) (x:ℝ) 0 hv hx (by norm_num)
    le_rfl le_rfl (by norm_num)
  dsimp only at hh
  simp only [zero_add] at hh
  exact finite_payoffs_from_infinite_moments ts.length (R ts) K (C ts) (x:ℝ)
    (by exact_mod_cast hx)
    (fun i => by exact_mod_cast (valid_getD ts hv i).2.1)
    (fun i => by exact_mod_cast (valid_getD ts hv i).2.2)
    (fun i => by exact_mod_cast (valid_getD ts hv i).1)
    _ _ _ hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2

def finePay (rs : List Row) (cut : ℕ) : ℚ :=
  4/(3*4096^2)+8*sumQ ((selected rs cut).map (fun r => r.ac/(2:ℚ)^(r.j+1)))

def highPay (rs : List Row) (N : ℚ) (cut : ℕ) (first : Bool) : ℚ :=
  1/10^8+sumQ ((remainder rs cut).map (fun r => coarseNorm r N first))

theorem dominator_none_eq (rs : List Row) (N : ℚ) (cut : ℕ) :
    dominator rs N cut 4 none =
      let p := unboundedStats rs cut
      let q := roundedPay p.1 p.2.1 p.2.2
      let f := finePay rs cut
      let rt := sqrtDown N
      (up ((q.1+f)/rt+highPay rs N cut false),
       up ((q.2.1+f)/rt+highPay rs N cut true),
       up ((q.2.2+f)/rt+highPay rs N cut false)) := by
  unfold dominator unboundedStats unboundedInitial terms selected remainder
    coeff roundedPay finePay highPay
  simp only [List.foldl_map,unboundedStep]
  rfl

#print axioms clipped_mean_var_bound
#print axioms finite_payoffs_from_infinite_moments
#print axioms unbounded_stats_payoffs
#print axioms dominator_none_eq

end
end Swarm.BBFM7.FiniteMeanCompletion
