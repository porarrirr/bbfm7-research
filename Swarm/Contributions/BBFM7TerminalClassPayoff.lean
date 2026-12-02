import Swarm.Contributions.BBFM7TerminalIntervalSoundness

/-! Turn a successful directed cumulative class moment computation into
the precise signed payoff inequality required by the terminal source law.
This uses the actual finite geometric completion, not a normal approximation. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.TerminalClassPayoff
open PositiveCarryResidue PositiveCarryReplay
open FiniteGeometricCompletion TerminalResidueMixture TerminalIntervalSoundness

noncomputable section

def massOf {α : Type*} (s : Finset α) (w : α → ℝ) : ℝ :=
  ∑ a∈s,w a

def meanOf {α : Type*} (s : Finset α) (w x : α → ℝ) : ℝ :=
  (∑ a∈s,w a*x a)/massOf s w

def varOf {α : Type*} (s : Finset α) (w x : α → ℝ) : ℝ :=
  (∑ a∈s,w a*(x a)^2)/massOf s w-(meanOf s w x)^2

lemma centered_moment {α : Type*} (s : Finset α) (w x : α → ℝ)
    (hW : 0<massOf s w) (A C : ℝ) :
    (∑ a∈s,w a*((x a+A)^2+C))=
      massOf s w*((meanOf s w x+A)^2+varOf s w x+C) := by
  have he (a : α) : w a*((x a+A)^2+C)=
      w a*(x a)^2+(2*A)*(w a*x a)+(A^2+C)*w a := by ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum]
  unfold varOf meanOf massOf at *
  field_simp [hW.ne']
  ring

lemma variance_nonneg {α : Type*} (s : Finset α) (w x : α → ℝ)
    (hw : ∀ a∈s,0≤w a) (hW : 0<massOf s w) :
    0≤varOf s w x := by
  have hp : 0≤∑ a∈s,w a*((x a-meanOf s w x)^2+0) :=
    sum_nonneg (fun a ha => mul_nonneg (hw a ha) (by positivity))
  simp only [sub_eq_add_neg] at hp
  rw [centered_moment s w x hW (-(meanOf s w x)) 0] at hp
  simp at hp
  exact nonneg_of_mul_nonneg_right hp hW

lemma mean_nonneg {α : Type*} (s : Finset α) (w x : α → ℝ)
    (hw : ∀ a∈s,0≤w a) (hx : ∀ a∈s,0≤x a) (hW : 0<massOf s w) :
    0≤meanOf s w x := by
  exact div_nonneg (sum_nonneg (fun a ha => mul_nonneg (hw a ha) (hx a ha))) hW.le

lemma totalMean_nonneg (rs : List (ℝ×ℝ)) (hr : Good rs) : 0≤totalMean rs := by
  induction rs with
  | nil => norm_num [totalMean]
  | cons p ps ih =>
    rw [totalMean]
    exact add_nonneg (mul_nonneg hr.2.2.1
      (div_nonneg hr.1 (sub_pos.mpr hr.2.1).le)) (ih hr.2.2.2)

lemma totalVariance_nonneg (rs : List (ℝ×ℝ)) (hr : Good rs) :
    0≤totalVariance rs := by
  induction rs with
  | nil => norm_num [totalVariance]
  | cons p ps ih =>
    rw [totalVariance]
    exact add_nonneg (mul_nonneg (sq_nonneg _)
      (div_nonneg hr.1 (sq_nonneg _))) (ih hr.2.2.2)

/-- Negative mean displacement is retained, not replaced by its absolute
value. This is essential at the lower end of the moderate strip. -/
theorem signed_class_payment {α : Type*} (s : Finset α) (w x : α → ℝ)
    (hw : ∀ a∈s,0≤w a) (hx : ∀ a∈s,0≤x a) (hW : 0<massOf s w)
    (rs : List (ℝ×ℝ)) (hr : Good rs) (K : ℕ) (S d V t : ℝ)
    (hS : 0≤S) (ht : 0<t)
    (hd : meanOf s w x+totalMean rs-S≤d)
    (hv : varOf s w x+totalVariance rs≤V)
    (ht2 : V+d^2≤t^2) :
    (∑ a∈s,w a*(score K rs (squarePay S) (x a)-
      (V+(max 0 d)^2)))≤0 ∧
    (∑ a∈s,w a*(score K rs (positivePay S) (x a)-
      ((t+d)/2)))≤0 := by
  let mu0 := meanOf s w x+totalMean rs
  let v0 := varOf s w x+totalVariance rs
  let W := massOf s w
  have hmu : 0≤mu0 := add_nonneg (mean_nonneg s w x hw hx hW)
    (totalMean_nonneg rs hr)
  let c := min S mu0
  have hc : 0≤c := le_min hS hmu
  have hcs : c≤S := min_le_left _ _
  have hm : mu0-c=max 0 (mu0-S) := by
    by_cases hh : S≤mu0
    · rw [show c=S by exact min_eq_left hh,max_eq_right (sub_nonneg.mpr hh)]
    · have hh' : mu0≤S := le_of_not_ge hh
      rw [show c=mu0 by exact min_eq_right hh',sub_self,max_eq_left (sub_nonpos.mpr hh')]
  have hb : (mu0-c)^2+v0≤V+(max 0 d)^2 := by
    rw [hm]
    have hmax := max_le_max (le_refl (0:ℝ)) hd
    have hsq := pow_le_pow_left₀ (le_max_left 0 (mu0-S)) hmax 2
    linarith only [hsq,hv]
  have hsqpay : (∑ a∈s,w a*score K rs (squarePay S) (x a))≤
      W*(V+(max 0 d)^2) := by
    calc
      _ ≤ ∑ a∈s,w a*((x a+totalMean rs-c)^2+totalVariance rs) :=
        sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left
          (squarePay_score K rs hr S (x a) c hc hcs) (hw a ha))
      _ = W*((mu0-c)^2+v0) := by
        have hcongr : (∑ a∈s,w a*((x a+totalMean rs-c)^2+totalVariance rs)) =
            ∑ a∈s,w a*((x a+(totalMean rs-c))^2+totalVariance rs) := by
          apply Finset.sum_congr rfl
          intro a _
          ring
        rw [hcongr,centered_moment s w x hW (totalMean rs-c) (totalVariance rs)]
        dsimp [W,mu0,v0]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hW.le
  let u := mu0-d
  have hu : u≤S := by dsimp [u,mu0] at *; linarith only [hd]
  have hpospay : (∑ a∈s,w a*score K rs (positivePay S) (x a))≤
      W*((t+d)/2) := by
    have hbound : ((d+t)^2+v0)/(4*t)≤(t+d)/2 := by
      apply (div_le_iff₀ (by positivity : 0<4*t)).2
      dsimp [v0]
      nlinarith only [ht2,hv]
    calc
      _ ≤ ∑ a∈s,w a*(((x a+totalMean rs-u+t)^2+totalVariance rs)/(4*t)) :=
        sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left
          (positivePay_score K rs hr S (x a) u t hu ht) (hw a ha))
      _ = W*(((d+t)^2+v0)/(4*t)) := by
        have he (a : α) : w a*(((x a+totalMean rs-u+t)^2+totalVariance rs)/(4*t))=
            (w a*((x a+(totalMean rs-u+t))^2+totalVariance rs))/(4*t) := by ring
        simp_rw [he,← Finset.sum_div]
        rw [centered_moment s w x hW]
        dsimp [W,v0,u,mu0]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound hW.le
  constructor
  · simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    exact sub_nonpos.mpr hsqpay
  · simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    exact sub_nonpos.mpr hpospay

/-- The original classMoment result gives both exact signed inequalities
required by literal_terminal_payment. The only semantic input is the
unnormalized positive raw triple, not a hypothesized moment bound.
The square root is the actual directed rational su in the cell code. -/
theorem directed_class_payment {α : Type*} (s : Finset α) (w x : α → ℝ)
    (hw : ∀ a∈s,0≤w a) (hx : ∀ a∈s,0≤x a)
    (ps : List Box) (cs : List ℚ) (r : List (ℝ×ℝ))
    (t : Triple) (ml mh V : ℚ)
    (ht : Encl3 t (moments s w x))
    (hp : List.Forall₂ PairEncl (ps.zip cs) r)
    (ha : TerminalResidueReplay.classMoment ps cs t=some (ml,mh,V))
    (K : ℕ) (S : ℝ) (Slo : ℚ) (hS : 0≤S) (hlo : (Slo:ℝ)≤S) :
    let d := mh-Slo
    let v := V+(max 0 d)^2
    let t0 := su (V+d^2)
    (∑ a∈s,w a*(score K r (squarePay S) (x a)-(v:ℝ)))≤0 ∧
    (∑ a∈s,w a*(score K r (positivePay S) (x a)-
      (up ((t0+d)/2):ℝ)))≤0 := by
  intro d v t0
  have hc := classMoment_sound ps cs t r (moments s w x) (ml,mh,V) ht hp ha
  have hW : 0<massOf s w := hc.1
  have hr := pair_good _ _ hp
  have hV : 0≤V := by
    have hv := hc.2.2.2
    change varOf s w x+totalVariance r≤(V:ℝ) at hv
    exact_mod_cast (add_nonneg (variance_nonneg s w x hw hW)
      (totalVariance_nonneg r hr)).trans hv
  have hd : meanOf s w x+totalMean r-S≤(d:ℝ) := by
    have hh := hc.2.2.1
    change meanOf s w x+totalMean r≤(mh:ℝ) at hh
    dsimp [d]
    push_cast
    linarith only [hh,hlo]
  have hv : varOf s w x+totalVariance r≤(V:ℝ) := hc.2.2.2
  have hq : 0≤V+d^2 := add_nonneg hV (sq_nonneg _)
  have hs := (sqrt_bounds (V+d^2) hq).2
  have htpos : 0<(t0:ℝ) := by
    have hslq : 0≤sl (V+d^2) := by unfold sl; positivity
    have hgq : 0<(1/(grid:ℚ)) := by norm_num [grid]
    have hqpos : 0<su (V+d^2) := by
      unfold su
      exact add_pos_of_nonneg_of_pos hslq hgq
    exact_mod_cast hqpos
  have hs2 : (V:ℝ)+(d:ℝ)^2≤(t0:ℝ)^2 := by
    have hn := pow_le_pow_left₀ (Real.sqrt_nonneg ((V+d^2:ℚ):ℝ)) hs 2
    rw [Real.sq_sqrt (by exact_mod_cast hq)] at hn
    push_cast at hn
    exact hn
  have hh := signed_class_payment s w x hw hx hW r hr K S (d:ℝ) (V:ℝ)
    (t0:ℝ) hS htpos hd hv hs2
  constructor
  · simpa only [v,Rat.cast_add,Rat.cast_pow,Rat.cast_max,Rat.cast_zero] using hh.1
  · refine le_trans (sum_le_sum ?_) hh.2
    intro a ha'
    apply mul_le_mul_of_nonneg_left _ (hw a ha')
    apply sub_le_sub_left
    have hround := le_upAt grid (by decide) ((t0+d)/2)
    exact_mod_cast hround

end

#print axioms centered_moment
#print axioms signed_class_payment
#print axioms directed_class_payment
end Swarm.BBFM7.TerminalClassPayoff
