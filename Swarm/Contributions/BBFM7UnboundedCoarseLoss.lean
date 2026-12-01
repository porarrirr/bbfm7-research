import Swarm.Contributions.BBFM7UnboundedSourceDeficit

/-! Literal normalized coarse-scale loss under the dependent source law.
The capacity constraint is multiplied by the FIRST moment before taking
a square root. This is essential for the uniform high-scale estimate
and for the none branch of the directed evaluator. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.UnboundedCoarseLoss

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.AllTiltDisplacement
open SourcePathKernel.JointFourier.CenteredBits
open OuterDependentMoments ExcessDecoder SourceDeficitPayment FiniteCarryResidual
open DirectedScalarReplay FiniteMeanCompletion

noncomputable section

def lossMoment (D m : ℕ) (z : ℝ) (first : Bool) (f : (ℕ → ℕ) → ℝ) : ℝ :=
  if first then jointExpect D m m 0 z f else actualNorm D m z f

lemma lossMoment_scale (D m : ℕ) (z : ℝ) (hz : 0≤z) (first : Bool)
    (c : ℝ) (hc : 0≤c) (f : (ℕ → ℕ) → ℝ) :
    lossMoment D m z first (fun l => c*f l)=c*lossMoment D m z first f := by
  cases first
  · exact actualNorm_scale D m z hz c hc f
  · exact joint_scale D m m 0 le_rfl z hz c f

lemma nonneg_le_of_sq_le {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (h : x^2≤y^2) :
    x≤y := by
  calc
    x=Real.sqrt (x^2) := (Real.sqrt_sq hx).symm
    _≤Real.sqrt (y^2) := Real.sqrt_le_sqrt h
    _=y := Real.sqrt_sq hy

/-- A finite conditional capacity gives an L² bound involving the
actual first moment. No second independent law or product is used. -/
theorem actual_capacity_square (D i m : ℕ) (z : ℝ) (hz : 0<z) (hz1 : z≤1)
    (hi : i<D) :
    let p := SmallTilt.prob (levelTilt i z)
    jointExpect D m m 0 z (fun l => (p*(l i:ℝ))^2)≤
      p*(levelRow i m:ℝ)*jointExpect D m m 0 z (fun l => p*(l i:ℝ)) := by
  let p := SmallTilt.prob (levelTilt i z)
  have hp : 0≤p := SmallTilt.prob_nonneg _ (levelTilt_range i z hz hz1).1.le
  dsimp only
  rw [← joint_scale D m m 0 le_rfl z hz.le,
    joint_marginal D i m m 0 hi le_rfl z hz.le
      (fun l => (p*(l:ℝ))^2),
    joint_marginal D i m m 0 hi le_rfl z hz.le
      (fun l => p*(levelRow i m:ℝ)*(p*(l:ℝ)))]
  apply path_mono i m m 0 le_rfl z hz.le
  intro l hl
  have h := mul_le_mul_of_nonneg_left (show (l:ℝ)≤levelRow i m by exact_mod_cast hl) hp
  have h' := mul_le_mul_of_nonneg_right h (mul_nonneg hp (Nat.cast_nonneg l))
  nlinarith only [h']

/-- The four analytic coarse payments, for a common upper bound C on
the relevant scaled lag moment and its first moment.  C is constructed
from the literal source moment theorems in the next result. -/
theorem coarse_scalar_four (t p a C n Q : ℝ)
    (ht : 0<t) (hp : 0<p) (ha : 0≤a) (hca : a≤2*t*p)
    (hC : 0≤C) (hC7 : C≤7/4) (hn : 0<n)
    (hQ : 0≤Q) (hQC : Q≤C) (hsq : Q^2≤p*C*n/t)
    (he : p≤Real.exp (-t)) :
    let W := (a/p)*Q/Real.sqrt n
    0≤W ∧ W≤2*t*C/Real.sqrt n ∧
      W≤3*Real.sqrt (t*Real.exp (-t)) ∧
      W≤a*C/(p*Real.sqrt n) ∧ W≤a*Real.sqrt (C/(p*t)) := by
  let root := Real.sqrt n
  let q := Q/root
  let W := (a/p)*q
  have hr : 0<root := Real.sqrt_pos.2 hn
  have hq : 0≤q := div_nonneg hQ hr.le
  have hW : 0≤W := mul_nonneg (div_nonneg ha hp.le) hq
  have hqC : q≤C/root := div_le_div_of_nonneg_right hQC hr.le
  have hq2 : q^2≤p*C/t := by
    dsimp [q,root]
    rw [div_pow,Real.sq_sqrt hn.le]
    apply (div_le_iff₀ hn).2
    convert hsq using 1 <;> ring
  have ha2 : a/p≤2*t := (div_le_iff₀ hp).2 (by linarith only [hca])
  have hW2 : W≤2*t*q := mul_le_mul_of_nonneg_right ha2 hq
  have h1 : W≤2*t*C/root := by
    calc
      _≤2*t*q := hW2
      _≤2*t*(C/root) := mul_le_mul_of_nonneg_left hqC (by positivity)
      _=_ := by ring
  have h2sq : W^2≤(3*Real.sqrt (t*Real.exp (-t)))^2 := by
    have h := pow_le_pow_left₀ hW hW2 2
    have h' := mul_le_mul_of_nonneg_left hq2 (sq_nonneg (2*t))
    have hcp := mul_le_mul_of_nonneg_right hC7 hp.le
    have he' := mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤7)
    have hb : 4*p*C≤9*Real.exp (-t) := by
      nlinarith only [hcp,he',Real.exp_pos (-t)]
    have hb' := mul_le_mul_of_nonneg_left hb ht.le
    have hid : (2*t)^2*(p*C/t)=4*t*p*C := by field_simp [ne_of_gt ht]; ring
    calc
      W^2≤(2*t*q)^2 := h
      _=(2*t)^2*q^2 := by ring
      _≤(2*t)^2*(p*C/t) := h'
      _=4*t*p*C := hid
      _≤9*(t*Real.exp (-t)) := by nlinarith only [hb']
      _=(3*Real.sqrt (t*Real.exp (-t)))^2 := by
        rw [mul_pow,Real.sq_sqrt (by positivity : 0≤t*Real.exp (-t))]
        ring
  have h3 : W≤a*C/(p*root) := by
    calc
      _≤(a/p)*(C/root) := mul_le_mul_of_nonneg_left hqC (div_nonneg ha hp.le)
      _=_ := by ring
  have h4sq : W^2≤(a*Real.sqrt (C/(p*t)))^2 := by
    have h := mul_le_mul_of_nonneg_left hq2 (sq_nonneg (a/p))
    have hid : (a/p)^2*(p*C/t)=a^2*(C/(p*t)) := by
      field_simp [ne_of_gt hp,ne_of_gt ht]; ring
    rw [hid] at h
    dsimp [W]
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0≤C/(p*t))]
    exact h
  have heq : (a/p)*Q/Real.sqrt n=W := by dsimp [W,q,root]; ring
  rw [heq]
  exact ⟨hW,h1,nonneg_le_of_sq_le hW (by positivity) h2sq,h3,
    nonneg_le_of_sq_le hW (by positivity) h4sq⟩

/-- Literal source moments on a coarse row, including the tighter mean
used only by highPay true.  The outward Cbound is exactly the evaluator's
definition, not a new scalar input. -/
theorem actual_coarse_Cbound (D i m : ℕ) (lam : ℝ) (hl : 0<lam) (hi : i<D)
    (r : Row) (htl : 0≤r.tl) (ht : (r.tl:ℝ)≤lam*(2:ℝ)^i) (first : Bool) :
    let z := Real.exp (-lam)
    let t := lam*(2:ℝ)^i
    let p := SmallTilt.prob (levelTilt i z)
    let C := if first then min (Cbound r:ℝ) (3/2) else (Cbound r:ℝ)
    let Q := lossMoment D m z first (fun l => p*(l i:ℝ))
    0≤Q ∧ Q≤C ∧ 0≤C ∧ C≤7/4 ∧ Q^2≤p*(levelRow i m:ℝ)*C := by
  let z := Real.exp (-lam)
  let t := lam*(2:ℝ)^i
  let p := SmallTilt.prob (levelTilt i z)
  let X := fun l : ℕ → ℕ => p*(l i:ℝ)
  let A := jointExpect D m m 0 z X
  let B := actualNorm D m z X
  let c := (Cbound r:ℝ)
  have hz : 0<z := Real.exp_pos _
  have hz1 : z≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl.le)
  have hp : 0≤p := SmallTilt.prob_nonneg _ (levelTilt_range i z hz hz1).1.le
  have hA0 : 0≤A := joint_nonneg_all D m m 0 le_rfl z hz.le X
    (fun l => mul_nonneg hp (Nat.cast_nonneg _))
  have hB0 : 0≤B := Real.sqrt_nonneg _
  have hAB : A≤B := joint_expect_le_sqrt_sq D m m 0 le_rfl z hz.le X
  have hA : A≤3/2 := by
    dsimp [A,X]
    rw [joint_marginal D i m m 0 hi le_rfl z hz.le (fun l => p*(l:ℝ))]
    exact (actual_scaled_lag_moments i m 0 z hz hz1).1
  have hBsq : B^2=jointExpect D m m 0 z (fun l => (X l)^2) := by
    unfold B actualNorm
    exact Real.sq_sqrt (joint_nonneg_all D m m 0 le_rfl z hz.le _ (fun _ => sq_nonneg _))
  have hB3 : B^2≤3 := by
    rw [hBsq]
    dsimp [X]
    rw [joint_marginal D i m m 0 hi le_rfl z hz.le (fun l => (p*(l:ℝ))^2)]
    exact (actual_scaled_lag_moments i m 0 z hz hz1).2
  have hB7 : B≤7/4 := nonneg_le_of_sq_le hB0 (by norm_num) (hB3.trans (by norm_num))
  have hBexp : B≤7/8+(45/32)*Real.exp (-t/2)+(1/2)*Real.exp (-t) := by
    unfold B actualNorm
    dsimp [X]
    rw [joint_marginal D i m m 0 hi le_rfl z hz.le (fun l => (p*(l:ℝ))^2)]
    exact actual_norm_budget i m 0 lam hl.le
  have hE1 : Real.exp (-t/2)≤((expBox (r.tl/2)).2:ℝ) := by
    apply le_trans _ (expBox_sound (r.tl/2) (by positivity)).2
    apply Real.exp_le_exp.mpr
    push_cast
    change _≤_
    linarith only [ht]
  have hE2 : Real.exp (-t)≤((expBox r.tl).2:ℝ) :=
    (Real.exp_le_exp.mpr (by linarith only [ht])).trans (expBox_sound r.tl htl).2
  have hBc : B≤c := by
    unfold c Cbound
    push_cast [Rat.cast_min]
    exact le_min hB7 (hBexp.trans (by linarith only [hE1,hE2]))
  have hc7 : c≤7/4 := by
    unfold c Cbound
    exact_mod_cast min_le_left (7/4:ℚ) (7/8+(45/32)*(expBox (r.tl/2)).2+(1/2)*(expBox r.tl).2)
  have hc0 : 0≤c := hB0.trans hBc
  have hcap := actual_capacity_square D i m z hz hz1 hi
  dsimp only at hcap
  change jointExpect D m m 0 z (fun l => (X l)^2)≤p*(levelRow i m:ℝ)*A at hcap
  rw [← hBsq] at hcap
  have hcoef : 0≤p*(levelRow i m:ℝ) := by positivity
  cases first
  · change 0≤B ∧ B≤c ∧ 0≤c ∧ c≤7/4 ∧ B^2≤p*(levelRow i m:ℝ)*c
    exact ⟨hB0,hBc,hc0,hc7,hcap.trans
      (mul_le_mul_of_nonneg_left (hAB.trans hBc) hcoef)⟩
  · change 0≤A ∧ A≤min c (3/2) ∧ 0≤min c (3/2) ∧ min c (3/2)≤7/4 ∧
      A^2≤p*(levelRow i m:ℝ)*min c (3/2)
    have hAc := le_min (hAB.trans hBc) hA
    exact ⟨hA0,hAc,hA0.trans hAc,(min_le_left _ _).trans hc7,
      (pow_le_pow_left₀ hA0 hAB 2).trans (hcap.trans
        (mul_le_mul_of_nonneg_left hAc hcoef))⟩

/-- All-depth high tail is bounded by a finite geometric telescope. -/
lemma quarter_sum (f : ℕ → ℝ) (d : ℕ) (hn : ∀ i, 0≤f i)
    (hs : ∀ i, f (i+1)≤f i/4) :
    (∑ i∈range d, f i)≤(4/3)*f 0 := by
  have h : ∀ n : ℕ, (∑ i∈range n, f i)≤(4/3)*(f 0-f n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih,hs n]
  linarith only [h d,hn d]

#print axioms actual_capacity_square
#print axioms coarse_scalar_four
#print axioms actual_coarse_Cbound
#print axioms quarter_sum

end
end Swarm.BBFM7.UnboundedCoarseLoss
