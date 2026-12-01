import Swarm.Contributions.BBFM7ExactPolarSource
import Swarm.Contributions.BBFM7OuterDependentMoments

/-!
Deterministic cubic and quartic coefficient transport for the exact polar
source. The only stochastic quantities in the resulting scalar pointwise
bound are explicit root-reweighted moments of the literal mean loss.
The normalizer bound is derived directly from the already verified
finite geometric MGF of the actual root conditional law.
-/
open Polynomial Finset BinaryResearch
open scoped BigOperators
namespace Swarm.BBFM7.ExactPolar
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath

noncomputable section
set_option maxHeartbeats 2000000

lemma denominator_mono (p t T : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1/4)
    (ht : 0 ≤ t) (hT : t ≤ T) :
    denominator p T ≤ denominator p t := by
  have hs : t^2≤T^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hT) (show 0≤T+t by linarith)]
  have hh := mul_le_mul_of_nonneg_left
    (min_le_min (le_refl (4:ℝ)) hs) (variance_cap p hp hp1).1
  unfold denominator
  linarith

def cubicCoeff (p w a : ℝ) : ℝ :=
  variance p*(1-2*p)*w^3/denominator p (w*a)
def quarticCoeff (p w a : ℝ) : ℝ :=
  variance p^2*w^4/(2*denominator p (w*a))

lemma cubic_scaled (p w a t : ℝ) (hp : 0≤p) (hp1 : p≤1/4)
    (hw : 0≤w) (ht : 0≤t) (hta : t≤a) :
    phaseCost p (w*t)≤cubicCoeff p w a*t^3/6 := by
  have hden := denominator_mono p (w*t) (w*a) hp hp1 (mul_nonneg hw ht)
    (mul_le_mul_of_nonneg_left hta hw)
  have hpos := denominator_pos p (w*a) hp hp1
  have hnum : 0≤variance p*(1-2*p)*(w*t)^3 :=
    mul_nonneg (mul_nonneg (variance_cap p hp hp1).1 (by linarith))
      (pow_nonneg (mul_nonneg hw ht) _)
  unfold phaseCost cubicCoeff
  calc
    _ ≤ variance p*(1-2*p)*(w*t)^3/(6*denominator p (w*a)) :=
      div_le_div_of_nonneg_left hnum (by positivity)
        (mul_le_mul_of_nonneg_left hden (by norm_num))
    _ = _ := by ring

lemma quartic_scaled (p w a t : ℝ) (hp : 0≤p) (hp1 : p≤1/4)
    (hw : 0≤w) (ht : 0≤t) (hta : t≤a) :
    amplitudeCost p (w*t)≤quarticCoeff p w a*t^4 := by
  have hden := denominator_mono p (w*t) (w*a) hp hp1 (mul_nonneg hw ht)
    (mul_le_mul_of_nonneg_left hta hw)
  have hpos := denominator_pos p (w*a) hp hp1
  unfold amplitudeCost quarticCoeff
  calc
    _ ≤ variance p^2*(w*t)^4/(2*denominator p (w*a)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hden (by norm_num))
    _ = _ := by ring

lemma levelTilt_small (i : ℕ) (z : ℝ) (hz : 0≤z) (hz1 : z≤1/3) :
    0≤levelTilt i z ∧ levelTilt i z≤1/3 := by
  induction i generalizing z with
  | zero => exact ⟨hz,hz1⟩
  | succ i ih => exact ih (z^2) (sq_nonneg z) (child_tilt z hz hz1)

def cubicGroup (z w a : ℝ) : ℝ :=
  max (2*cubicCoeff (probability z) w a)
    (cubicCoeff (probability (z^2)) (2*w) a)
def cubicBudget (d m : ℕ) (z a : ℝ) : ℝ :=
  ∑ i ∈ range d, (levelRow i m:ℝ)*
    cubicGroup (levelTilt i z) ((2:ℝ)^i) a
def quarticBudget (d m : ℕ) (z a : ℝ) : ℝ :=
  ∑ i ∈ range d, 2*(levelRow i m:ℝ)*
    quarticCoeff (probability (levelTilt i z)) ((2:ℝ)^i) a

/-- The maximum is over the two alternatives of each actual group, not
over a separately assumed third moment. -/
theorem actual_cubic_budget (d m : ℕ) (z a theta : ℝ) (l : ℕ → ℕ)
    (hz : 0≤z) (hz1 : z≤1/3) (ht : 0≤theta) (hta : theta≤a)
    (hl : CapOK d m l) :
    costList (actualBits d m z l) theta≤cubicBudget d m z a*theta^3/6 := by
  unfold costList cubicBudget
  rw [actual_bitSum,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  let M := levelRow i m
  let L := l i
  let u := levelTilt i z
  let w : ℝ := 2^i
  have hL : L≤M := by
    dsimp [L,M]
    rw [levelRow_div]
    exact hl i (Finset.mem_range.mp hi)
  have hu := levelTilt_small i z hz hz1
  have hp := probability_quarter u hu.1 hu.2
  have hq := probability_quarter (u^2) (sq_nonneg u) (child_tilt u hu.1 hu.2)
  have hw : 0≤w := by dsimp [w]; positivity
  have h1 := cubic_scaled (probability u) w a theta hp.1 hp.2 hw ht hta
  have h2 := cubic_scaled (probability (u^2)) (2*w) a theta hq.1 hq.2
    (by positivity) ht hta
  let G := cubicGroup u w a
  have hg1 : 2*cubicCoeff (probability u) w a≤G := le_max_left _ _
  have hg2 : cubicCoeff (probability (u^2)) (2*w) a≤G := le_max_right _ _
  change ((2*(M-L):ℕ):ℝ)*phaseCost (probability u) (w*theta)+
    (L:ℝ)*phaseCost (probability (u^2)) (2*w*theta)≤(M:ℝ)*G*theta^3/6
  have h3 := mul_le_mul_of_nonneg_left h1
    (show 0≤((2*(M-L):ℕ):ℝ) by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg L)
  have h5 := mul_le_mul_of_nonneg_left hg1 (Nat.cast_nonneg (M-L))
  have h6 := mul_le_mul_of_nonneg_left hg2 (Nat.cast_nonneg L)
  have hh := mul_le_mul_of_nonneg_right (add_le_add h5 h6)
    (show 0≤theta^3/6 by positivity)
  push_cast [Nat.cast_sub hL] at h3 hh ⊢
  nlinarith only [h3,h4,hh]

theorem actual_reference_quartic_budget (d m : ℕ) (z a theta : ℝ)
    (hz : 0≤z) (hz1 : z≤1/3) (ht : 0≤theta) (hta : theta≤a) :
    referenceCost d m z theta≤quarticBudget d m z a*theta^4 := by
  unfold referenceCost modulusCostList quarticBudget
  rw [actual_bitSum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hu := levelTilt_small i z hz hz1
  have hp := probability_quarter (levelTilt i z) hu.1 hu.2
  have h := quartic_scaled (probability (levelTilt i z)) ((2:ℝ)^i) a theta
    hp.1 hp.2 (by positivity) ht hta
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left h (show 0≤2*(levelRow i m:ℝ) by positivity)

def rootQ (z : ℝ) : ℝ := 1/(1-variance (probability z)/16)
def rootWeight (z : ℝ) (l : ℕ → ℕ) : ℝ := rootQ z^(l 0)
def weightMass (d m : ℕ) (z : ℝ) : ℝ :=
  jointExpect (d+1) m m 0 z (rootWeight z)
def centeredLoss (d m : ℕ) (z : ℝ) (k : ℕ) (l : ℕ → ℕ) : ℝ :=
  refMean d m z-meanLoss d z l-(k:ℝ)
def weightedSquare (d m : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  jointExpect (d+1) m m 0 z (fun l => rootWeight z l*(centeredLoss (d+1) m z k l)^2)
def weightedAdverse (d m : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  jointExpect (d+1) m m 0 z
    (fun l => rootWeight z l*max 0 (-centeredLoss (d+1) m z k l))

lemma rootQ_ge_one (z : ℝ) (hz : 0≤z) (hz1 : z≤1/3) : 1≤rootQ z := by
  have hp := probability_quarter z hz hz1
  have hv := variance_cap (probability z) hp.1 hp.2
  unfold rootQ
  exact (le_div_iff₀ (by linarith : 0<1-variance (probability z)/16)).2
    (by linarith only [hv.1])

lemma angular_reweight (z theta : ℝ) (n : ℕ)
    (hz : 0≤z) (hz1 : z≤1/3) (ht : 0≤theta) (ha : theta≤1/4) :
    Real.exp (2*angularCost (probability z) theta*(n:ℝ))≤rootQ z^n := by
  let v := variance (probability z)
  have hp := probability_quarter z hz hz1
  have hv := variance_cap (probability z) hp.1 hp.2
  have ht2 : theta^2≤(1/4:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0≤1/4+theta by linarith)]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := theta)
  have h : 2*angularCost (probability z) theta≤v/16 := by
    have h1 := mul_le_mul_of_nonneg_left hcos hv.1
    have h2 := mul_le_mul_of_nonneg_left ht2 hv.1
    dsimp [v,angularCost] at *
    nlinarith only [h1,h2]
  have he : Real.exp (2*angularCost (probability z) theta)≤rootQ z :=
    (Real.exp_le_exp.mpr h).trans
      (exp_upper_recip (v/16) (by dsimp [v]; linarith only [hv.2]))
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le he n

lemma root_weight_mass_eq (d m : ℕ) (z : ℝ) (_hz : 0≤z) :
    weightMass d m z=conditional m m 0 z (fun l => rootQ z^l) := by
  unfold weightMass rootWeight
  rw [jointExpect]
  have he : (fun l => jointExpect d (m/2) ((m-l)/2) 0 (z^2)
      (fun tail => rootQ z^(consLag l tail 0))) = (fun l => rootQ z^l) := by
    funext l
    exact joint_const d (m/2) ((m-l)/2) 0 (by omega) (z^2) (sq_nonneg z) (rootQ z^l)
  rw [he]

/-- The actual root-only angular normalizer is <=32/31 on the entire
large-tilt domain, proved using the verified finite root MGF. -/
theorem actual_root_mass_le (d m : ℕ) (z : ℝ) (hz : 0<z) (hz1 : z≤1/3) :
    weightMass d m z≤32/31 := by
  let v := variance (probability z)
  let q := rootQ z
  have hp := probability_quarter z hz.le hz1
  have hv := variance_cap (probability z) hp.1 hp.2
  have hvpos : 0<v := by
    unfold v variance probability
    have h : 0<z/(1+z) := by positivity
    have hq : z/(1+z)<1 := (div_lt_iff₀ (by linarith)).2 (by linarith)
    exact mul_pos h (sub_pos.mpr hq)
  have hd : 0<1-v/16 := by dsimp [v]; linarith only [hv.2]
  have hr : rho z=1-2*v := by
    rw [rho_prob z hz]
    dsimp [v,variance,prob,probability]
    ring
  have hq : 1≤q := rootQ_ge_one z hz.le hz1
  have hcoef : 1-rho z*q=(31/16)*v/(1-v/16) := by
    have hd16 : (16-v)≠0 := by nlinarith only [hd]
    rw [hr]
    change 1-(1-2*v)*(1/(1-v/16))=_
    field_simp [hd.ne',hd16]
    ring
  have hcpos : 0<1-rho z*q := by rw [hcoef]; positivity
  have hmgf := actual_excess_mgf m m 0 le_rfl z q hz hq
  have hnorm := normalizer_pos m m 0 le_rfl z hz.le
  rw [root_weight_mass_eq d m z hz.le]
  unfold conditional
  simp only [Nat.sub_self,Nat.zero_add,Nat.sub_zero] at *
  change weighted (excessWeight m m 0 z) (fun i => q^i) (m+1)/
    weighted (excessWeight m m 0 z) (fun _ => 1) (m+1)≤32/31
  have hbound : weighted (excessWeight m m 0 z) (fun i => q^i) (m+1)/
      weighted (excessWeight m m 0 z) (fun _ => 1) (m+1)≤
        (1-rho z)/(1-rho z*q) := by
    exact (div_le_div_iff₀ hnorm hcpos).2 (by nlinarith only [hmgf])
  apply hbound.trans
  rw [hcoef,hr]
  calc
    _ = (32/31)*(1-v/16) := by
      field_simp [hd.ne',hvpos.ne']
      ring
    _ ≤ _ := by dsimp [v]; linarith only [hv.1]

lemma phasePayment_mono (delta A B : ℝ) (hA : 0≤A) (hAB : A≤B) :
    phasePayment delta A≤phasePayment delta B := by
  have hs : A^2≤B^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hAB) (show 0≤A+B by linarith)]
  have hh := mul_le_mul_of_nonneg_left hAB (le_max_left 0 (-delta))
  unfold phasePayment
  linarith only [hs,hh]

/-- Exact reduction of the mixed signed payment to three actual moments,
with the deterministic coefficients at the fixed cutoff. -/
theorem literal_weighted_polar_lower (d m : ℕ) (z theta : ℝ) (k : ℕ)
    (hz : 0<z) (hz1 : z≤1/3) (ht : 0≤theta) (ha : theta≤1/4)
    (hm : m<2^(d+1)) :
    let T := cubicBudget (d+1) m z (1/4)*theta^3/6
    Real.exp (-(refVariance (d+1) m z*theta^2/2+
      quarticBudget (d+1) m z (1/4)*theta^4)) -
      Real.exp (-recoveredReserve d m z theta)*
      (theta^2/2*weightedSquare d m z k+
        theta*T*weightedAdverse d m z k+
        T^2/2*weightMass d m z)
      ≤ ExactFourier.phase (numB (2*m)) z k theta := by
  intro T
  let E := jointExpect (d+1) m m 0 z
  let R := recoveredReserve d m z theta
  let f := fun l : ℕ → ℕ => rootWeight z l*(centeredLoss (d+1) m z k l)^2
  let g := fun l : ℕ → ℕ => rootWeight z l*max 0 (-centeredLoss (d+1) m z k l)
  let W := rootWeight z
  let P := fun l : ℕ → ℕ => Real.exp (-R+2*angularCost (probability z) theta*(l 0:ℝ))*
    literalPayment (d+1) m z theta k l
  let U := fun l : ℕ → ℕ => Real.exp (-R)*(theta^2/2*f l+theta*T*g l+T^2/2*W l)
  have hmain := Real.exp_le_exp.mpr (show
      -(refVariance (d+1) m z*theta^2/2+quarticBudget (d+1) m z (1/4)*theta^4)≤
      -(refVariance (d+1) m z*theta^2/2+referenceCost (d+1) m z theta) by
        linarith only [actual_reference_quartic_budget (d+1) m z (1/4) theta hz.le hz1 ht ha])
  have hpay : E P≤E U := joint_mono_cap (d+1) m m 0 le_rfl z hz.le P U
    (fun l hl => by
      let delta := centeredLoss (d+1) m z k l
      let C := costList (actualBits (d+1) m z l) theta
      have hC := errorList_bounds (actualBits (d+1) m z l) theta ht
        (small_actual (d+1) m z l hz.le hz1)
      have hC0 : 0≤C := by dsimp [C]; linarith only [hC.1,hC.2]
      have hCT : C≤T := actual_cubic_budget (d+1) m z (1/4) theta l hz.le hz1 ht ha hl
      have hP := phasePayment_mono (delta*theta) C T hC0 hCT
      have hp0 := phasePayment_nonneg (delta*theta) C hC0
      have hW := angular_reweight z theta (l 0) hz.le hz1 ht ha
      have hE : Real.exp (-R+2*angularCost (probability z) theta*(l 0:ℝ))≤
          Real.exp (-R)*W l := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le
      have hmax : max 0 (-(delta*theta))=theta*max 0 (-delta) := by
        by_cases hd : 0≤delta
        · rw [max_eq_left (neg_nonpos.mpr (mul_nonneg hd ht)),
            max_eq_left (neg_nonpos.mpr hd),mul_zero]
        · have hneg : delta≤0 := le_of_not_ge hd
          rw [max_eq_right (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hneg ht)),
            max_eq_right (neg_nonneg.mpr hneg)]
          ring
      have he : Real.exp (-R)*W l*phasePayment (delta*theta) T=U l := by
        unfold phasePayment
        rw [hmax]
        dsimp [U,f,g,W,delta]
        ring
      change Real.exp (-R+2*angularCost (probability z) theta*(l 0:ℝ))*
        phasePayment (delta*theta) C≤U l
      rw [←he]
      exact mul_le_mul hE hP hp0
        (mul_nonneg (Real.exp_pos _).le
          (pow_nonneg (le_trans (by norm_num) (rootQ_ge_one z hz.le hz1)) _)))
  have hsum : E U=Real.exp (-R)*
      (theta^2/2*E f+theta*T*E g+T^2/2*E W) := by
    dsimp [U,E]
    rw [joint_scale (d+1) m m 0 le_rfl z hz.le (Real.exp (-R))
      (fun l => theta^2/2*f l+theta*T*g l+T^2/2*W l),
      joint_add (d+1) m m 0 le_rfl z hz.le
        (fun l => theta^2/2*f l+theta*T*g l) (fun l => T^2/2*W l),
      joint_add (d+1) m m 0 le_rfl z hz.le
        (fun l => theta^2/2*f l) (fun l => theta*T*g l),
      joint_scale (d+1) m m 0 le_rfl z hz.le (theta^2/2) f,
      joint_scale (d+1) m m 0 le_rfl z hz.le (theta*T) g,
      joint_scale (d+1) m m 0 le_rfl z hz.le (T^2/2) W]
  have h := actual_source_polar_lower d m z theta k hz.le hz1 ht hm
  change _-E P≤_ at h
  rw [hsum] at hpay
  change E P≤Real.exp (-R)*(theta^2/2*weightedSquare d m z k+
    theta*T*weightedAdverse d m z k+T^2/2*weightMass d m z) at hpay
  linarith only [h,hpay,hmain]

end
end Swarm.BBFM7.ExactPolar
#print axioms Swarm.BBFM7.ExactPolar.actual_cubic_budget
#print axioms Swarm.BBFM7.ExactPolar.actual_reference_quartic_budget
#print axioms Swarm.BBFM7.ExactPolar.actual_root_mass_le
#print axioms Swarm.BBFM7.ExactPolar.literal_weighted_polar_lower
