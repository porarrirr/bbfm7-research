import Swarm.Contributions.BBFM7TerminalIntervalDP

/-!
Normalization and geometric completion soundness for the actual classMoment
implementation. The real comparator uses the same upper score coefficients
and exact suffix ratios, not an inflated independent source law.
-/
namespace Swarm.BBFM7.TerminalIntervalDP
open Swarm.BBFM7.PositiveCarryReplay
open Swarm.BBFM7.TerminalResidueReplay
noncomputable section

def MVEncl (a : ℚ × ℚ × ℚ) (A : ℝ × ℝ) : Prop :=
  0 ≤ a.1 ∧ (a.1:ℝ) ≤ A.1 ∧ A.1 ≤ (a.2.1:ℝ) ∧ A.2 ≤ (a.2.2:ℝ)

def GeoEncl (a : Box × ℚ) (A : ℝ × ℚ) : Prop :=
  Encl a.1 A.1 ∧ a.1.hi < 1 ∧ 0 ≤ a.2 ∧ a.2 = A.2

def ratGeo (a : ℚ × ℚ × ℚ) (p : Box × ℚ) : ℚ × ℚ × ℚ :=
  let (ml,mh,V) := a
  let (b,c) := p
  (ml+c*b.lo/(1-b.lo),mh+c*b.hi/(1-b.hi),V+c*c*b.hi/(1-b.hi)^2)

def realGeo (a : ℝ × ℝ) (p : ℝ × ℚ) : ℝ × ℝ :=
  (a.1+(p.2:ℝ)*p.1/(1-p.1),
    a.2+(p.2:ℝ)*(p.2:ℝ)*p.1/(1-p.1)^2)

lemma geom_mean_mono {p q : ℝ} (hpq : p ≤ q) (hq : q < 1) :
    p/(1-p) ≤ q/(1-q) := by
  apply (div_le_div_iff₀ (by linarith : 0 < 1-p) (by linarith : 0 < 1-q)).2
  linarith only [hpq]

lemma geom_variance_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : q < 1) : p/(1-p)^2 ≤ q/(1-q)^2 := by
  have hdp : 0 < 1-p := by linarith
  have hdq : 0 < 1-q := by linarith
  have h1 := geom_mean_mono hpq hq
  have h2 : 1/(1-p) ≤ 1/(1-q) := by
    apply (div_le_div_iff₀ hdp hdq).2
    linarith
  calc
    _ = (p/(1-p))*(1/(1-p)) := by field_simp <;> ring
    _ ≤ (q/(1-q))*(1/(1-q)) :=
      mul_le_mul h1 h2 (by positivity) (div_nonneg (hp.trans hpq) hdq.le)
    _ = _ := by field_simp <;> ring

lemma geo_step_sound {a : ℚ × ℚ × ℚ} {A : ℝ × ℝ}
    {p : Box × ℚ} {P : ℝ × ℚ} (ha : MVEncl a A) (hp : GeoEncl p P) :
    MVEncl (ratGeo a p) (realGeo A P) := by
  rcases a with ⟨ml,mh,V⟩
  rcases A with ⟨mu,v⟩
  rcases p with ⟨b,c⟩
  rcases P with ⟨q,C⟩
  rcases hp with ⟨hb,hbhi,hc,he⟩
  change c=C at he
  subst C
  have hb0 : (0:ℝ) ≤ (b.lo:ℝ) := by exact_mod_cast hb.1
  have hb1 : (b.hi:ℝ) < 1 := by exact_mod_cast hbhi
  have hq0 : 0 ≤ q := encl_nonneg hb
  have hq1 : q < 1 := hb.2.2.trans_lt hb1
  have hcl : (0:ℝ) ≤ (c:ℝ) := by exact_mod_cast hc
  have hlo : (b.lo:ℝ) < 1 := hb.2.1.trans_lt hq1
  have hlo' : b.lo < 1 := by exact_mod_cast hlo
  have hl := geom_mean_mono hb.2.1 hq1
  have hh := geom_mean_mono hb.2.2 hb1
  have hv := geom_variance_mono hq0 hb.2.2 hb1
  change 0 ≤ ml+c*b.lo/(1-b.lo) ∧
    ((ml+c*b.lo/(1-b.lo):ℚ):ℝ) ≤ mu+(c:ℝ)*q/(1-q) ∧
    mu+(c:ℝ)*q/(1-q) ≤ ((mh+c*b.hi/(1-b.hi):ℚ):ℝ) ∧
    v+(c:ℝ)*(c:ℝ)*q/(1-q)^2 ≤ ((V+c*c*b.hi/(1-b.hi)^2:ℚ):ℝ)
  refine ⟨add_nonneg ha.1 (div_nonneg (mul_nonneg hc hb.1)
    (sub_nonneg.mpr hlo'.le)), ?_, ?_, ?_⟩
  · push_cast
    simp only [mul_div_assoc]
    exact add_le_add ha.2.1 (mul_le_mul_of_nonneg_left hl hcl)
  · push_cast
    simp only [mul_div_assoc]
    exact add_le_add ha.2.2.1 (mul_le_mul_of_nonneg_left hh hcl)
  · push_cast
    simp only [mul_div_assoc]
    exact add_le_add ha.2.2.2 (mul_le_mul_of_nonneg_left hv (mul_nonneg hcl hcl))

def roundMV (a : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  (down a.1,up a.2.1,up a.2.2)

lemma roundMV_sound {a : ℚ × ℚ × ℚ} {A : ℝ × ℝ} (h : MVEncl a A) :
    MVEncl (roundMV a) A := by
  refine ⟨down_nonneg grid (by decide) a.1 h.1, ?_, ?_, ?_⟩
  · exact (show (down a.1:ℝ) ≤ (a.1:ℝ) by
      exact_mod_cast downAt_le grid (by decide) a.1).trans h.2.1
  · exact h.2.2.1.trans (show (a.2.1:ℝ) ≤ (up a.2.1:ℝ) by
      exact_mod_cast le_upAt grid (by decide) a.2.1)
  · exact h.2.2.2.trans (show (a.2.2:ℝ) ≤ (up a.2.2:ℝ) by
      exact_mod_cast le_upAt grid (by decide) a.2.2)

def exactBase (T : RealTriple) : ℝ × ℝ :=
  (T.first/T.mass,T.second/T.mass-(T.first/T.mass)^2)

/-- An accepted classMoment gives the true completed mean and variance
bounds. The variance is computed by subtraction only after both raw
moments and the lower mean have been enclosed. -/
theorem classMoment_sound (ps : List Box) (cs : List ℚ) (t : Triple)
    (T : RealTriple) (q : ℚ × ℚ × ℚ) (xs : List (ℝ × ℚ))
    (ht : TEncl t T) (hgeo : Align GeoEncl (ps.zip cs) xs)
    (hacc : classMoment ps cs t = some q) :
    MVEncl q (xs.foldl realGeo (exactBase T)) := by
  by_cases hm : t.mass.lo ≤ 0
  · simp [classMoment,hm] at hacc
  let mu := bdiv t.first t.mass
  let sec := bdiv t.second t.mass
  let v := sec.hi-mu.lo^2
  have hpos : 0 < t.mass.lo := lt_of_not_ge hm
  have hb := normalized_variance_sound t T ht hpos
  have hb' : MVEncl (mu.lo,mu.hi,v) (exactBase T) :=
    ⟨hb.1.1,hb.1.2.1,hb.1.2.2,hb.2⟩
  by_cases hv : v<0 ∨ mu.lo<0
  · have hfalse : classMoment ps cs t = none := by
      unfold classMoment
      simp only [hm,↓reduceIte]
      change (if v<0 ∨ mu.lo<0 then none else _) = none
      simp [hv]
    rw [hfalse] at hacc
    contradiction
  let R := (ps.zip cs).foldl ratGeo (mu.lo,mu.hi,v)
  have hR : classMoment ps cs t = some (roundMV R) := by
    unfold classMoment
    simp only [hm,↓reduceIte]
    change (if v<0 ∨ mu.lo<0 then none else
      let (ml,mh,V) := R
      some (down ml,up mh,up V)) = some (roundMV R)
    simp only [hv,↓reduceIte]
    rcases R with ⟨ml,mh,V⟩
    rfl
  have hq : q = roundMV R := Option.some.inj (hacc.symm.trans hR)
  rw [hq]
  apply roundMV_sound
  exact align_fold_pair hgeo ratGeo realGeo _ _ hb'
    (fun _ _ _ _ h₁ h₂ => geo_step_sound h₁ h₂)

end

#print axioms classMoment_sound

end Swarm.BBFM7.TerminalIntervalDP
