import Swarm.Contributions.BBFM7ClippedDeficitPayment

/-! Soundness of the finite-count branch of the unmodified #422
dominator. Interpret the exact list fold as an independent clipped
comparison, not as moments of the actual source law. -/

namespace Swarm.BBFM7.DirectedFiniteDominator

open DirectedExp DirectedScalarReplay ClippedGeometricLaw
open DirectedDeficitArithmetic ClippedDeficitPayment ExcessDecoder

noncomputable section


structure Term where
  coeff : ℚ
  ratio : ℚ
  cap : ℕ
  deriving Inhabited

def selected (rs : List Row) (cut : ℕ) : List Row :=
  rs.filter (fun r => r.j≤cut+12)

def remainder (rs : List Row) (cut : ℕ) : List Row :=
  rs.filter (fun r => r.j>cut+12)

def coeff (sel : List Row) (r : Row) : ℚ :=
  sumQ ((sel.filter (fun s => r.j≤s.j)).map (fun s => s.ac/(2:ℚ)^(s.j-r.j)))

def terms (rs : List Row) (cut : ℕ) (U : ℚ) : List Term :=
  let sel := selected rs cut
  sel.map (fun r => ⟨coeff sel r,r.rho,(⌊U/r.tl⌋:ℤ).toNat⟩)

def initial (rs : List Row) (cut : ℕ) (U : ℚ) : ℚ :=
  sumQ ((selected rs cut).map Row.ac)+1/10^8+
    sumQ ((remainder rs cut).map (fun r => up (r.ac*U/r.tl)))

def step (p : ℚ × ℚ × ℚ) (t : Term) : ℚ × ℚ × ℚ :=
  (p.1+down (t.coeff*(geom t.ratio t.cap).1),
   p.2.1+up (t.coeff*(geom t.ratio t.cap).2.1),
   p.2.2+up (t.coeff*t.coeff*(geom t.ratio t.cap).2.2))


lemma step_geom (p : ℚ × ℚ × ℚ) (c rho : ℚ) (cap : ℕ) :
    step p ⟨c,rho,cap⟩ =
      let (a,b,v) := geom rho cap
      (p.1+down (c*a),p.2.1+up (c*b),p.2.2+up (c*c*v)) := by
  dsimp [step]


lemma foldl_step_eq (sel : List Row) (U : ℚ) (init : ℚ × ℚ × ℚ) :
    sel.foldl (fun x r =>
      let c := coeff sel r
      (x.1+down (c*(geom r.rho (⌊U/r.tl⌋:ℤ).toNat).1),
       x.2.1+up (c*(geom r.rho (⌊U/r.tl⌋:ℤ).toNat).2.1),
       x.2.2+up (c*c*(geom r.rho (⌊U/r.tl⌋:ℤ).toNat).2.2))) init =
    (sel.map (fun r => ⟨coeff sel r,r.rho,(⌊U/r.tl⌋:ℤ).toNat⟩)).foldl step init := by
  rw [List.foldl_map]
  have hfun : (fun x r =>
      let c := coeff sel r
      (x.1+down (c*(geom r.rho (⌊U/r.tl⌋:ℤ).toNat).1),
       x.2.1+up (c*(geom r.rho (⌊U/r.tl⌋:ℤ).toNat).2.1),
       x.2.2+up (c*c*(geom r.rho (⌊U/r.tl⌋:ℤ).toNat).2.2))) =
      (fun x r => step x ⟨coeff sel r,r.rho,(⌊U/r.tl⌋:ℤ).toNat⟩) := by
    funext x r
    rw [step_geom]
  rw [hfun]

def stats (rs : List Row) (cut : ℕ) (U : ℚ) : ℚ × ℚ × ℚ :=
  let C := initial rs cut U
  (terms rs cut U).foldl step (C,C,0)

def ValidTerm (t : Term) : Prop :=
  0 ≤ t.coeff ∧ 0 ≤ t.ratio ∧ t.ratio < 1

def R (ts : List Term) (i : ℕ) : ℝ := ((ts.getD i default).ratio:ℝ)
def K (ts : List Term) (i : ℕ) : ℕ := (ts.getD i default).cap
def C (ts : List Term) (i : ℕ) : ℝ := ((ts.getD i default).coeff:ℝ)

lemma valid_getD (ts : List Term) (h : ∀ t ∈ ts, ValidTerm t) (i : ℕ) :
    ValidTerm (ts.getD i default) := by
  induction ts generalizing i with
  | nil =>
    cases i <;> exact ⟨le_rfl,le_rfl,(show (0:ℚ)<1 by norm_num)⟩
  | cons t ts ih =>
    cases i with
    | zero => rw [List.getD_cons_zero]; exact h t (by simp)
    | succ i =>
      rw [List.getD_cons_succ]
      exact ih (fun t ht => h t (by simp [ht])) i

lemma sumQ_nonneg (xs : List ℚ) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ sumQ xs := by
  have aux (l : List ℚ) (a : ℚ) (ha : 0 ≤ a) (hl : ∀ x ∈ l, 0 ≤ x) :
      0 ≤ l.foldl (·+·) a := by
    induction l generalizing a with
    | nil => exact ha
    | cons x l ih =>
      exact ih (a+x) (add_nonneg ha (hl x (by simp)))
        (fun y hy => hl y (by simp [hy]))
  exact aux xs 0 le_rfl h

lemma selected_ac_nonneg (rs : List Row) (cut : ℕ) (r : Row)
    (h : ∀ s ∈ rs, 0 ≤ s.ac) : 0 ≤ coeff (selected rs cut) r := by
  unfold coeff
  apply sumQ_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨s,hs,rfl⟩
  have hs' : s ∈ rs := (List.mem_filter.mp ((List.mem_filter.mp hs).1)).1
  exact div_nonneg (h s hs') (by positivity)

lemma initial_nonneg (rs : List Row) (cut : ℕ) (U : ℚ) (hU : 0 ≤ U)
    (ha : ∀ r ∈ rs, 0 ≤ r.ac) (ht : ∀ r ∈ rs, 0 < r.tl) :
    0 ≤ initial rs cut U := by
  unfold initial
  apply add_nonneg
  · apply add_nonneg
    · apply sumQ_nonneg
      intro x hx
      rcases List.mem_map.mp hx with ⟨r,hr,rfl⟩
      exact ha r (List.mem_filter.mp hr).1
    · norm_num
  · apply sumQ_nonneg
    intro x hx
    rcases List.mem_map.mp hx with ⟨r,hr,rfl⟩
    have hm : r ∈ rs := (List.mem_filter.mp hr).1
    exact (div_nonneg (mul_nonneg (ha r hm) hU) (ht r hm).le).trans (le_up _)

theorem terms_valid (rs : List Row) (cut : ℕ) (U : ℚ)
    (ha : ∀ r ∈ rs, 0 ≤ r.ac)
    (hr : ∀ r ∈ selected rs cut, 0 ≤ r.rho ∧ r.rho < 1) :
    ∀ t ∈ terms rs cut U, ValidTerm t := by
  intro t ht
  unfold terms at ht
  rcases List.mem_map.mp ht with ⟨r,hm,rfl⟩
  exact ⟨selected_ac_nonneg rs cut r ha, hr r hm⟩

lemma mean_cons (t : Term) (ts : List Term) :
    totalMean (t::ts).length (R (t::ts)) (K (t::ts)) (C (t::ts)) =
      (t.coeff:ℝ)*clippedMean (t.ratio:ℝ) t.cap+
      totalMean ts.length (R ts) (K ts) (C ts) := by
  rfl

lemma var_cons (t : Term) (ts : List Term) :
    totalVar (t::ts).length (R (t::ts)) (K (t::ts)) (C (t::ts)) =
      (t.coeff:ℝ)^2*(clippedSecond (t.ratio:ℝ) t.cap-clippedMean (t.ratio:ℝ) t.cap^2)+
      totalVar ts.length (R ts) (K ts) (C ts) := by
  rfl

/-- Exact list fold invariant, with arbitrary starting mean/variance.
This is the fold actually executed in the finite branch of #422. -/
theorem fold_stats_sound (ts : List Term) (p : ℚ × ℚ × ℚ) (x y : ℝ)
    (hv : ∀ t ∈ ts, ValidTerm t)
    (hp0 : 0 ≤ p.1) (hpV : 0 ≤ p.2.2)
    (hpl : (p.1:ℝ) ≤ x) (hpu : x ≤ (p.2.1:ℝ)) (hpv : y ≤ (p.2.2:ℝ)) :
    let q := ts.foldl step p
    0 ≤ q.1 ∧ 0 ≤ q.2.2 ∧
    (q.1:ℝ) ≤ x+totalMean ts.length (R ts) (K ts) (C ts) ∧
    x+totalMean ts.length (R ts) (K ts) (C ts) ≤ (q.2.1:ℝ) ∧
    y+totalVar ts.length (R ts) (K ts) (C ts) ≤ (q.2.2:ℝ) := by
  induction ts generalizing p x y with
  | nil =>
    simpa only [List.foldl_nil,List.length_nil,totalMean,totalVar,add_zero] using
      And.intro hp0 (And.intro hpV (And.intro hpl (And.intro hpu hpv)))
  | cons t ts ih =>
    have ht := hv t (by simp)
    rcases ht with ⟨hc,hr,hr1⟩
    let M := clippedMean (t.ratio:ℝ) t.cap
    let V := clippedSecond (t.ratio:ℝ) t.cap-M^2
    let g := geom t.ratio t.cap
    have hg := geom_sound t.ratio t.cap hr hr1
    have hV0 : 0 ≤ V := clipped_var_nonneg _ _ (by exact_mod_cast hr) (by exact_mod_cast hr1.le)
    have hgV : 0 ≤ g.2.2 := by exact_mod_cast hV0.trans hg.2.2.2
    have hcl : 0 ≤ (t.coeff:ℝ) := by exact_mod_cast hc
    have hlow : (down (t.coeff*g.1):ℝ) ≤ (t.coeff:ℝ)*M :=
      (by exact_mod_cast down_le (t.coeff*g.1) :
        (down (t.coeff*g.1):ℝ) ≤ (t.coeff:ℝ)*(g.1:ℝ)).trans
        (mul_le_mul_of_nonneg_left hg.2.1 hcl)
    have hhigh : (t.coeff:ℝ)*M ≤ (up (t.coeff*g.2.1):ℝ) :=
      (mul_le_mul_of_nonneg_left hg.2.2.1 hcl).trans
        (by exact_mod_cast le_up (t.coeff*g.2.1))
    have hvar : (t.coeff:ℝ)^2*V ≤ (up (t.coeff*t.coeff*g.2.2):ℝ) := by
      calc
        _ ≤ (t.coeff:ℝ)^2*(g.2.2:ℝ) :=
          mul_le_mul_of_nonneg_left hg.2.2.2 (sq_nonneg _)
        _ = (t.coeff:ℝ)*(t.coeff:ℝ)*(g.2.2:ℝ) := by ring
        _ ≤ _ := by exact_mod_cast le_up (t.coeff*t.coeff*g.2.2)
    have h1 : 0 ≤ (step p t).1 := add_nonneg hp0
      (down_nonneg _ (mul_nonneg hc hg.1))
    have h2 : 0 ≤ (step p t).2.2 := add_nonneg hpV
      ((mul_nonneg (mul_nonneg hc hc) hgV).trans (le_up _))
    have hl : ((step p t).1:ℝ) ≤ x+(t.coeff:ℝ)*M := by
      dsimp [step]
      push_cast
      linarith only [hpl,hlow]
    have hu : x+(t.coeff:ℝ)*M ≤ ((step p t).2.1:ℝ) := by
      dsimp [step]
      push_cast
      linarith only [hpu,hhigh]
    have hv' : y+(t.coeff:ℝ)^2*V ≤ ((step p t).2.2:ℝ) := by
      dsimp [step]
      push_cast
      linarith only [hpv,hvar]
    have hh := ih (step p t) (x+(t.coeff:ℝ)*M) (y+(t.coeff:ℝ)^2*V)
      (fun u hu => hv u (by simp [hu])) h1 h2 hl hu hv'
    dsimp only at hh ⊢
    rw [List.foldl_cons,mean_cons,var_cons]
    simpa only [M,V,add_assoc] using hh

lemma roundedPay_explicit (ml mh v : ℚ) :
    roundedPay ml mh v =
    (sqrtUp (up (16+(up (v+max ((ml-4)^2) ((mh-4)^2)-16)+
      sqrtUp ((up (v+mh*mh))*(up (v+max ((ml-8)^2) ((mh-8)^2)))))/2)),
     max 0 ((mh-4+sqrtUp (v+max ((ml-4)^2) ((mh-4)^2)))/2),
     sqrtUp (v+max ((ml-4)^2) ((mh-4)^2))) := rfl

/-- Definitionally the same scalar result as dominator on a finite
count band. Neither its algorithm nor its accepted thresholds change. -/
theorem finite_dominator_eq (rs : List Row) (N U : ℚ) (cut : ℕ) :
    dominator rs N cut 4 (some U) =
      let p := stats rs cut U
      let q := roundedPay p.1 p.2.1 p.2.2
      (q.1+1/40,q.2.1+1/40,q.2.2+1/40) := by
  let sel := selected rs cut
  let init := initial rs cut U
  change (let p := sel.foldl (fun x r =>
      let c := coeff sel r
      (x.1+down (c*(geom r.rho (⌊U/r.tl⌋:ℤ).toNat).1),
       x.2.1+up (c*(geom r.rho (⌊U/r.tl⌋:ℤ).toNat).2.1),
       x.2.2+up (c*c*(geom r.rho (⌊U/r.tl⌋:ℤ).toNat).2.2))) (init,init,0)
    let ml := p.1
    let mh := p.2.1
    let var := p.2.2
    let e2 := up (var+mh*mh)
    let d2 := up (var+max ((ml-2*4)^2) ((mh-2*4)^2))
    let cross := up (var+max ((ml-4)^2) ((mh-4)^2)-4*4)
    let A2 := up (4*4+(cross+sqrtUp (e2*d2))/2)
    let Ap := sqrtUp (var+max ((ml-4)^2) ((mh-4)^2))
    (sqrtUp A2+1/40,max 0 ((mh-4+Ap)/2)+1/40,Ap+1/40)) =
      (let p := stats rs cut U
       let q := roundedPay p.1 p.2.1 p.2.2
       (q.1+1/40,q.2.1+1/40,q.2.2+1/40))
  rw [foldl_step_eq sel U (init,init,0)]
  change (let p := stats rs cut U
    let ml := p.1
    let mh := p.2.1
    let var := p.2.2
    let e2 := up (var+mh*mh)
    let d2 := up (var+max ((ml-2*4)^2) ((mh-2*4)^2))
    let cross := up (var+max ((ml-4)^2) ((mh-4)^2)-4*4)
    let A2 := up (4*4+(cross+sqrtUp (e2*d2))/2)
    let Ap := sqrtUp (var+max ((ml-4)^2) ((mh-4)^2))
    (sqrtUp A2+1/40,max 0 ((mh-4+Ap)/2)+1/40,Ap+1/40)) =
      (let p := stats rs cut U
       let q := roundedPay p.1 p.2.1 p.2.2
       (q.1+1/40,q.2.1+1/40,q.2.2+1/40))
  generalize stats rs cut U = pp
  dsimp only
  rw [roundedPay_explicit]
  norm_num

/-- Direct soundness of the finite-count dominator outputs for the
affine comparison score, before transporting the omitted-level residual.
The extra 1/40 is reserved, not silently spent on the comparison. -/
theorem finite_dominator_payoffs (rs : List Row) (N U : ℚ) (cut : ℕ)
    (hU : 0 ≤ U) (ha : ∀ r ∈ rs, 0 ≤ r.ac)
    (ht : ∀ r ∈ rs, 0 < r.tl)
    (hr : ∀ r ∈ selected rs cut, 0 ≤ r.rho ∧ r.rho < 1) :
    let ts := terms rs cut U
    let x := (initial rs cut U:ℝ)
    let q := dominator rs N cut 4 (some U)
    Real.sqrt (affineEval ts.length (R ts) (K ts) (C ts) x signedEnvelope)+1/40 ≤ (q.1:ℝ) ∧
    affineEval ts.length (R ts) (K ts) (C ts) x adverse+1/40 ≤ (q.2.1:ℝ) ∧
    Real.sqrt (affineEval ts.length (R ts) (K ts) (C ts) x adverseSquare)+1/40 ≤ (q.2.2:ℝ) := by
  let ts := terms rs cut U
  let x := initial rs cut U
  have hx := initial_nonneg rs cut U hU ha ht
  have hv := terms_valid rs cut U ha hr
  have hstats := fold_stats_sound ts (x,x,0) (x:ℝ) 0 hv hx
    le_rfl le_rfl le_rfl (by norm_num)
  dsimp only at hstats
  simp only [zero_add] at hstats
  let p := stats rs cut U
  have hr0 (i : ℕ) : 0 ≤ R ts i := by
    dsimp [R]
    exact_mod_cast (valid_getD ts hv i).2.1
  have hr1 (i : ℕ) : R ts i ≤ 1 := by
    dsimp [R]
    exact_mod_cast (valid_getD ts hv i).2.2.le
  have h := roundedPay_sound ts.length (R ts) (K ts) hr0 hr1 (C ts) (x:ℝ)
    p.1 p.2.1 p.2.2 hstats.1 hstats.2.1 hstats.2.2.1
    hstats.2.2.2.1 hstats.2.2.2.2
  dsimp only
  rw [finite_dominator_eq]
  dsimp only
  push_cast
  exact ⟨add_le_add_left h.1 _,add_le_add_left h.2.1 _,add_le_add_left h.2.2 _⟩

#print axioms finite_dominator_eq
#print axioms finite_dominator_payoffs

end
end Swarm.BBFM7.DirectedFiniteDominator
