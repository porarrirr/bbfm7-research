import Swarm.Contributions.BBFM7UnboundedSourceDeficit
import Swarm.Contributions.BBFM7NormalizedCoarseDeficit

/-! Outward transport of the exact four coarseNorm minima, and a
depth-uniform analytic bound for all omitted strides t >= 64. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.UnboundedCoarseTable

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.AllTiltDisplacement
open SourcePathKernel.JointFourier.CenteredBits
open OuterDependentMoments ExcessDecoder SourceDeficitPayment
open DirectedScalarReplay NormalizedCoarseDeficit
open DirectedFiniteDominator UnboundedSourceDeficit

noncomputable section

def lossMoment (D m : ℕ) (z : ℝ) (first : Bool) (f : (ℕ → ℕ) → ℝ) : ℝ :=
  if first then jointExpect D m m 0 z f else actualNorm D m z f

lemma nonneg_le_of_sq_le {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (h : x^2≤y^2) :
    x≤y := by
  calc
    x=Real.sqrt (x^2) := (Real.sqrt_sq hx).symm
    _≤Real.sqrt (y^2) := Real.sqrt_le_sqrt h
    _=y := Real.sqrt_sq hy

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


private lemma cast_up (x : ℚ) : (x:ℝ)≤(up x:ℝ) := by exact_mod_cast le_up x

/-- This is the actual coarseNorm of the executable none branch. The
inputs htl, htu, hpl and hac are deterministic outward row enclosures;
there is no supplied stochastic or signed-moment estimate. -/
theorem actual_row_coarseNorm (D i m : ℕ) (lam : ℝ) (hl : 0<lam)
    (hm : 0<m) (hi : i<D) (r : Row) (N : ℚ) (first : Bool)
    (htl : 0<r.tl) (ht : (r.tl:ℝ)≤lam*(2:ℝ)^i)
    (htu : lam*(2:ℝ)^i≤(r.tu:ℝ))
    (hpl : (r.pl:ℝ)≤SmallTilt.prob (levelTilt i (Real.exp (-lam))))
    (hac : lossCoeff lam (Real.exp (-lam)) i≤(r.ac:ℝ))
    (hrt : 0<(sqrtDown N:ℝ)) (hroot : (sqrtDown N:ℝ)≤Real.sqrt ((m:ℝ)*lam)) :
    lossMoment D m (Real.exp (-lam)) first
        (fun l => lossCoeff lam (Real.exp (-lam)) i*(l i:ℝ))/
      Real.sqrt ((m:ℝ)*lam)≤(coarseNorm r N first:ℝ) := by
  let z := Real.exp (-lam)
  let t := lam*(2:ℝ)^i
  let p := SmallTilt.prob (levelTilt i z)
  let a := lossCoeff lam z i
  let n := (m:ℝ)*lam
  let root := Real.sqrt n
  let rt := (sqrtDown N:ℝ)
  let c := if first then min (Cbound r) (3/2) else Cbound r
  let C := (c:ℝ)
  let U := if first then min (coarseC t) (3/2) else coarseC t
  let W := lossMoment D m z first (fun l => a*(l i:ℝ))/root
  have hz : 0<z := Real.exp_pos _
  have hz1 : z≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl.le)
  have ht0 : 0<t := by dsimp [t]; positivity
  have hp : 0<p := SmallTilt.prob_pos _ (levelTilt_range i z hz hz1).1
  have ha : 0≤a := lossCoeff_nonneg lam z hl.le hz hz1 i
  have hac0 : 0≤(r.ac:ℝ) := ha.trans hac
  have hn : 0<n := by dsimp [n]; positivity
  have hr : 0<root := Real.sqrt_pos.2 hn
  have hE1 : Real.exp (-t/2)≤((expBoxFast (r.tl/2)).2:ℝ) := by
    apply le_trans _ (expBoxFast_sound (r.tl/2) (by positivity)).2
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [ht]
  have hE2 : Real.exp (-t)≤((expBoxFast r.tl).2:ℝ) :=
    (Real.exp_le_exp.mpr (by linarith only [ht])).trans (expBoxFast_sound r.tl htl.le).2
  have hc0 : 0≤coarseC t := by
    unfold coarseC
    apply le_min <;> positivity
  have hcB : coarseC t≤(Cbound r:ℝ) := by
    unfold coarseC Cbound
    push_cast [Rat.cast_min]
    apply min_le_min le_rfl
    linarith only [hE1,hE2]
  have hUC : U≤C := by
    cases first
    · exact hcB
    · change min (coarseC t) (3/2)≤((min (Cbound r) (3/2):ℚ):ℝ)
      push_cast [Rat.cast_min]
      exact min_le_min hcB le_rfl
  have hU0 : 0≤U := by
    cases first
    · exact hc0
    · exact le_min hc0 (by norm_num)
  have hC : 0≤C := hU0.trans hUC
  have hb := actual_coarse_layer_bounds D m i lam hl hm hi
  dsimp only at hb
  have hraw : fourBounds W a p t n U (Real.exp (-t)) := by
    cases first
    · exact hb.1
    · exact hb.2
  have hW0 : 0≤W := by
    apply div_nonneg _ hr.le
    cases first
    · exact Real.sqrt_nonneg _
    · exact joint_nonneg_all D m m 0 le_rfl z hz.le _
        (fun l => mul_nonneg ha (Nat.cast_nonneg _))
  have h : 0≤W ∧ W≤2*t*C/root ∧ W≤3*Real.sqrt (t*Real.exp (-t)) ∧
      W≤a*C/(p*root) ∧ W≤a*Real.sqrt (C/(p*t)) := by
    unfold fourBounds at hraw
    exact ⟨hW0,hraw.1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hUC (by positivity)) hr.le),
      hraw.2.1,hraw.2.2.1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hUC ha) (by positivity)),
      hraw.2.2.2.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hUC (by positivity))) ha)⟩
  have htu0 : 0≤(r.tu:ℝ) := ht0.le.trans htu
  have h1 : W≤(up (2*r.tu*c/sqrtDown N):ℝ) := by
    have hnum : 2*t*C≤2*(r.tu:ℝ)*C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htu (by norm_num)) hC
    calc
      _≤2*t*C/root := h.2.1
      _≤2*(r.tu:ℝ)*C/root := div_le_div_of_nonneg_right hnum hr.le
      _≤2*(r.tu:ℝ)*C/rt := div_le_div_of_nonneg_left (by positivity) hrt hroot
      _≤_ := by
        have hu := cast_up (2*r.tu*c/sqrtDown N)
        push_cast at hu
        exact hu
  have hE : Real.exp (-t)≤((expBoxFast r.tl).2:ℝ) :=
    (Real.exp_le_exp.mpr (by linarith only [ht])).trans (expBoxFast_sound r.tl htl.le).2
  have hE0 : 0≤((expBoxFast r.tl).2:ℝ) := (Real.exp_pos _).le.trans hE
  have hprod : t*Real.exp (-t)≤(r.tu:ℝ)*((expBoxFast r.tl).2:ℝ) :=
    mul_le_mul htu hE (Real.exp_pos _).le htu0
  have hprod0 : 0≤r.tu*(expBoxFast r.tl).2 := by exact_mod_cast mul_nonneg htu0 hE0
  have hs := (sqrtRound_sound (r.tu*(expBoxFast r.tl).2) hprod0).2
  push_cast at hs
  have h2 : W≤(up (3*sqrtUp (r.tu*(expBoxFast r.tl).2)):ℝ) := by
    calc
      _≤3*Real.sqrt (t*Real.exp (-t)) := h.2.2.1
      _≤3*Real.sqrt ((r.tu:ℝ)*((expBoxFast r.tl).2:ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (by norm_num)
      _≤3*(sqrtUp (r.tu*(expBoxFast r.tl).2):ℝ) :=
        mul_le_mul_of_nonneg_left hs (by norm_num)
      _≤_ := by
        have hu := cast_up (3*sqrtUp (r.tu*(expBoxFast r.tl).2))
        push_cast at hu
        exact hu
  have hW : W≤(coarseNorm r N first:ℝ) := by
    let ans := min (up (2*r.tu*c/sqrtDown N))
      (up (3*sqrtUp (r.tu*(expBoxFast r.tl).2)))
    have hans : W≤(ans:ℝ) := by
      unfold ans
      push_cast [Rat.cast_min]
      exact le_min h1 h2
    have hans' : W≤min ((up (2*r.tu*c/sqrtDown N)):ℝ)
        ((up (3*sqrtUp (r.tu*(expBoxFast r.tl).2))):ℝ) := by
      dsimp [ans] at hans
      rwa [Rat.cast_min] at hans
    unfold coarseNorm
    by_cases hpl0 : 0<r.pl
    · have hpl0R : 0<(r.pl:ℝ) := by exact_mod_cast hpl0
      have htlR : 0<(r.tl:ℝ) := by exact_mod_cast htl
      have hd : (r.pl:ℝ)*rt≤p*root := mul_le_mul hpl hroot hrt.le hp.le
      have h3 : W≤(up (r.ac*c/(r.pl*sqrtDown N)):ℝ) := by
        calc
          _≤a*C/(p*root) := h.2.2.2.1
          _≤(r.ac:ℝ)*C/(p*root) := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hac hC) (by positivity)
          _≤(r.ac:ℝ)*C/((r.pl:ℝ)*rt) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hd
          _≤_ := by
            have hu := cast_up (r.ac*c/(r.pl*sqrtDown N))
            push_cast at hu
            exact hu
      have hd' : (r.pl:ℝ)*(r.tl:ℝ)≤p*t := mul_le_mul hpl ht htlR.le hp.le
      have hrat : C/(p*t)≤C/((r.pl:ℝ)*(r.tl:ℝ)) :=
        div_le_div_of_nonneg_left hC (by positivity) hd'
      have hrat0 : 0≤c/(r.pl*r.tl) := by
        have hcq : 0≤c := by
          have hh : (0:ℝ)≤(c:ℝ) := hC
          exact_mod_cast hh
        exact div_nonneg hcq (mul_nonneg hpl0.le htl.le)
      have hsr := (sqrtRound_sound (c/(r.pl*r.tl)) hrat0).2
      push_cast at hsr
      have h4 : W≤(up (r.ac*sqrtUp (c/(r.pl*r.tl))):ℝ) := by
        calc
          _≤a*Real.sqrt (C/(p*t)) := h.2.2.2.2
          _≤(r.ac:ℝ)*Real.sqrt (C/(p*t)) :=
            mul_le_mul_of_nonneg_right hac (Real.sqrt_nonneg _)
          _≤(r.ac:ℝ)*Real.sqrt (C/((r.pl:ℝ)*(r.tl:ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrat) hac0
          _≤(r.ac:ℝ)*(sqrtUp (c/(r.pl*r.tl)):ℝ) :=
            mul_le_mul_of_nonneg_left hsr hac0
          _≤_ := by
            have hu := cast_up (r.ac*sqrtUp (c/(r.pl*r.tl)))
            push_cast at hu
            exact hu
      rw [ite_eq_left hpl0]
      have hc2 : 2*r.tu*c/sqrtDown N=
          (2*r.tu*(if first=true then min (Cbound r) (3/2) else Cbound r))/sqrtDown N := by
        cases first <;> rfl
      have hc3 : r.ac*c/(r.pl*sqrtDown N)=
          (r.ac*(if first=true then min (Cbound r) (3/2) else Cbound r))/(r.pl*sqrtDown N) := by
        cases first <;> rfl
      have hc4 : c/(r.pl*r.tl)=
          (if first=true then min (Cbound r) (3/2) else Cbound r)/(r.pl*r.tl) := by
        cases first <;> rfl
      rw [←hc2,←hc3,←hc4]
      push_cast [Rat.cast_min]
      exact le_min hans' (le_min h3 h4)
    · rw [ite_eq_right hpl0]
      exact hans
  exact hW

def highWeight (t : ℝ) : ℝ := 3*Real.sqrt (t*Real.exp (-t))

lemma highWeight_nonneg (t : ℝ) : 0≤highWeight t := by unfold highWeight; positivity

lemma highWeight_step (t : ℝ) (ht : 64≤t) :
    highWeight (2*t)≤highWeight t/4 := by
  have ht0 : 0<t := by linarith
  have he : 32≤Real.exp t := by linarith only [Real.add_one_le_exp t,ht]
  have he' : Real.exp (-t)≤1/32 := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) he
  apply nonneg_le_of_sq_le (highWeight_nonneg _) (div_nonneg (highWeight_nonneg _) (by norm_num))
  unfold highWeight
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  rw [show -(2*t)=-t+ -t by ring,Real.exp_add]
  have h := mul_le_mul_of_nonneg_left he' (show 0≤t*Real.exp (-t) by positivity)
  nlinarith only [h]

lemma highWeight_start (t : ℝ) (ht : 64≤t) :
    highWeight t≤24*Real.exp (-32) := by
  have ht0 : 0<t := by linarith
  have h := Real.add_one_le_exp (t-64)
  have h' : t≤64*Real.exp (t-64) := by linarith only [h,ht]
  have hprod : t*Real.exp (-t)≤64*Real.exp (-64) := by
    calc
      _≤(64*Real.exp (t-64))*Real.exp (-t) :=
        mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
      _=_ := by rw [mul_assoc,← Real.exp_add]; congr 1; ring_nf
  apply nonneg_le_of_sq_le (highWeight_nonneg _) (by positivity)
  unfold highWeight
  have he : (Real.exp (-32))^2=Real.exp (-64) := by
    rw [pow_two,← Real.exp_add]
    norm_num
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,he]
  nlinarith only [hprod]

/-- Exactly the 10^-8 pad in highPay, at any finite physical depth.
No upper bound on m*lambda or an improper integral is used. -/
theorem omitted_high_sum (t : ℝ) (ht : 64≤t) (d : ℕ) :
    (∑ i∈range d, highWeight (t*(2:ℝ)^i))≤1/10^8 := by
  have ht0 : 0<t := by linarith
  have hall (i : ℕ) : 64≤t*(2:ℝ)^i := by
    have h : 1≤(2:ℝ)^i := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
    calc
      64≤t := ht
      _≤t*(2:ℝ)^i := by nlinarith only [mul_le_mul_of_nonneg_left h ht0.le]
  have hs := quarter_sum (fun i => highWeight (t*(2:ℝ)^i)) d
    (fun _ => highWeight_nonneg _) (fun i => by
      rw [pow_succ,show t*((2:ℝ)^i*2)=2*(t*(2:ℝ)^i) by ring]
      exact highWeight_step _ (hall i))
  have h2 : (2:ℝ)≤Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have h32 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 32
  rw [← Real.exp_nat_mul] at h32
  norm_num at h32
  have he : Real.exp (-32)≤1/4294967296 := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by positivity) h32
  simp only [pow_zero,mul_one] at hs
  calc
    _≤(4/3)*highWeight t := hs
    _≤(4/3)*(24*Real.exp (-32)) :=
      mul_le_mul_of_nonneg_left (highWeight_start t ht) (by norm_num)
    _≤1/10^8 := by norm_num at he ⊢; linarith only [he]

/-- Actual omitted levels, not merely the scalar dyadic tail. -/
theorem actual_highWeight_payment (D i m : ℕ) (lam : ℝ) (hl : 0<lam)
    (hm : 0<m) (hi : i<D) (first : Bool) :
    lossMoment D m (Real.exp (-lam)) first
        (fun l => lossCoeff lam (Real.exp (-lam)) i*(l i:ℝ))/
      Real.sqrt ((m:ℝ)*lam)≤highWeight (lam*(2:ℝ)^i) := by
  have h := actual_coarse_layer_bounds D m i lam hl hm hi
  dsimp only at h
  cases first
  · exact h.1.2.1
  · exact h.2.2.1

lemma lossMoment_sum_le {ι : Type*} (s : Finset ι) (D m : ℕ) (z : ℝ)
    (hz : 0≤z) (first : Bool) (f : ι → (ℕ → ℕ) → ℝ) :
    lossMoment D m z first (fun l => ∑ i∈s,f i l)≤
      ∑ i∈s, lossMoment D m z first (f i) := by
  cases first
  · exact joint_minkowski_finset s D m m 0 le_rfl z hz f
  · exact le_of_eq (joint_finset_sum s D m m 0 le_rfl z hz f)

theorem actual_omitted_high_payment (D m i0 h : ℕ) (lam : ℝ) (hl : 0<lam)
    (hm : 0<m) (hdepth : i0+h≤D) (ht : 64≤lam*(2:ℝ)^i0) (first : Bool) :
    lossMoment D m (Real.exp (-lam)) first (fun l =>
      ∑ j∈range h, lossCoeff lam (Real.exp (-lam)) (i0+j)*(l (i0+j):ℝ))/
      Real.sqrt ((m:ℝ)*lam)≤1/10^8 := by
  let z := Real.exp (-lam)
  let root := Real.sqrt ((m:ℝ)*lam)
  let f : ℕ → (ℕ → ℕ) → ℝ := fun j l => lossCoeff lam z (i0+j)*(l (i0+j):ℝ)
  have hz : 0≤z := (Real.exp_pos _).le
  have hs := lossMoment_sum_le (range h) D m z hz first f
  calc
    _≤(∑ j∈range h, lossMoment D m z first (f j))/root :=
      div_le_div_of_nonneg_right hs (Real.sqrt_nonneg _)
    _=∑ j∈range h, lossMoment D m z first (f j)/root := by rw [Finset.sum_div]
    _≤∑ j∈range h, highWeight ((lam*(2:ℝ)^i0)*(2:ℝ)^j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hi : i0+j<D := by have := Finset.mem_range.mp hj; omega
      have hb := actual_highWeight_payment D (i0+j) m lam hl hm hi first
      rw [pow_add] at hb
      simpa only [mul_assoc] using hb
    _≤1/10^8 := omitted_high_sum _ ht h

lemma lossMoment_add (D m : ℕ) (z : ℝ) (hz : 0≤z) (first : Bool)
    (f g : (ℕ → ℕ) → ℝ) :
    lossMoment D m z first (fun l => f l+g l)≤
      lossMoment D m z first f+lossMoment D m z first g := by
  cases first
  · exact actualNorm_add D m z hz f g
  · exact le_of_eq (OuterDependentMoments.joint_add D m m 0 le_rfl z hz f g)

private lemma foldAdd_eq_sum (xs : List ℚ) (x : ℚ) :
    xs.foldl (·+·) x=x+xs.sum := by
  induction xs generalizing x with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons,List.sum_cons,ih,add_assoc]

lemma sumQ_eq_sum (xs : List ℚ) : sumQ xs=xs.sum := by
  unfold sumQ
  rw [foldAdd_eq_sum,zero_add]

/-- Sum the literal per-row normalized bounds, retaining the same joint
law throughout. Each row is used exactly once, as in the evaluator. -/
theorem actual_coarse_list_payment (D m : ℕ) (lam : ℝ) (hl : 0<lam) (hm : 0<m)
    (rs : List Row) (idx : Row → ℕ) (N : ℚ) (first : Bool)
    (hrt : 0<(sqrtDown N:ℝ)) (hroot : (sqrtDown N:ℝ)≤Real.sqrt ((m:ℝ)*lam))
    (hrow : ∀ r∈rs, idx r<D ∧ 0<r.tl ∧
      (r.tl:ℝ)≤lam*(2:ℝ)^(idx r) ∧ lam*(2:ℝ)^(idx r)≤(r.tu:ℝ) ∧
      (r.pl:ℝ)≤SmallTilt.prob (levelTilt (idx r) (Real.exp (-lam))) ∧
      lossCoeff lam (Real.exp (-lam)) (idx r)≤(r.ac:ℝ)) :
    lossMoment D m (Real.exp (-lam)) first (fun l =>
      (rs.map (fun r => lossCoeff lam (Real.exp (-lam)) (idx r)*(l (idx r):ℝ))).sum)/
      Real.sqrt ((m:ℝ)*lam)≤(sumQ (rs.map (fun r => coarseNorm r N first)):ℝ) := by
  let z := Real.exp (-lam)
  let rt := Real.sqrt ((m:ℝ)*lam)
  have hz : 0≤z := (Real.exp_pos _).le
  induction rs with
  | nil =>
    simp only [List.map_nil,List.sum_nil,sumQ_eq_sum,Rat.cast_zero,lossMoment]
    cases first
    · simp only [Bool.false_eq_true,ite_false,actualNorm,zero_pow (by norm_num : 2≠0)]
      rw [joint_const D m m 0 le_rfl z hz 0,Real.sqrt_zero,zero_div]
    · simp only [ite_true]
      rw [joint_const D m m 0 le_rfl z hz 0,zero_div]
  | cons r rs ih =>
    obtain ⟨hi,htl,ht,htu,hpl,hac⟩ := hrow r (by simp)
    have h1 := actual_row_coarseNorm D (idx r) m lam hl hm hi r N first htl ht htu hpl hac hrt hroot
    have h2 := ih (fun u hu => hrow u (by simp [hu]))
    simp only [List.map_cons,List.sum_cons,sumQ_eq_sum] at h2 ⊢
    push_cast
    have hh := lossMoment_add D m z hz first
      (fun l => lossCoeff lam z (idx r)*(l (idx r):ℝ))
      (fun l => (rs.map (fun u => lossCoeff lam z (idx u)*(l (idx u):ℝ))).sum)
    calc
      _≤(lossMoment D m z first (fun l => lossCoeff lam z (idx r)*(l (idx r):ℝ))+
          lossMoment D m z first (fun l =>
            (rs.map (fun u => lossCoeff lam z (idx u)*(l (idx u):ℝ))).sum))/rt :=
        div_le_div_of_nonneg_right hh (Real.sqrt_nonneg _)
      _≤_ := by
        rw [add_div]
        exact add_le_add h1 (by simpa [z,rt,sumQ_eq_sum] using h2)

/-- Both the mean and L² version of the actual highPay output, with
the beyond-table sum included. Only row alignment and interval
enclosures enter; no assumed coarse moment or tail budget remains. -/
theorem actual_highPay_budget (D m i0 h cut : ℕ) (lam : ℝ) (hl : 0<lam) (hm : 0<m)
    (rs : List Row) (idx : Row → ℕ) (N : ℚ) (first : Bool)
    (hrt : 0<(sqrtDown N:ℝ)) (hroot : (sqrtDown N:ℝ)≤Real.sqrt ((m:ℝ)*lam))
    (hdepth : i0+h≤D) (htail : 64≤lam*(2:ℝ)^i0)
    (hrow : ∀ r∈remainder rs cut, idx r<D ∧ 0<r.tl ∧
      (r.tl:ℝ)≤lam*(2:ℝ)^(idx r) ∧ lam*(2:ℝ)^(idx r)≤(r.tu:ℝ) ∧
      (r.pl:ℝ)≤SmallTilt.prob (levelTilt (idx r) (Real.exp (-lam))) ∧
      lossCoeff lam (Real.exp (-lam)) (idx r)≤(r.ac:ℝ)) :
    lossMoment D m (Real.exp (-lam)) first (fun l =>
      ((remainder rs cut).map (fun r =>
        lossCoeff lam (Real.exp (-lam)) (idx r)*(l (idx r):ℝ))).sum+
      ∑ j∈range h, lossCoeff lam (Real.exp (-lam)) (i0+j)*(l (i0+j):ℝ))/
      Real.sqrt ((m:ℝ)*lam)≤(highPay rs N cut first:ℝ) := by
  let z := Real.exp (-lam)
  let root := Real.sqrt ((m:ℝ)*lam)
  let F := fun l : ℕ → ℕ => ((remainder rs cut).map (fun r =>
    lossCoeff lam z (idx r)*(l (idx r):ℝ))).sum
  let H := fun l : ℕ → ℕ => ∑ j∈range h, lossCoeff lam z (i0+j)*(l (i0+j):ℝ)
  have hF := actual_coarse_list_payment D m lam hl hm (remainder rs cut) idx N first hrt hroot hrow
  have hH := actual_omitted_high_payment D m i0 h lam hl hm hdepth htail first
  have hh := lossMoment_add D m z (Real.exp_pos _).le first F H
  change lossMoment D m z first (fun l => F l+H l)/root≤_
  calc
    _≤(lossMoment D m z first F+lossMoment D m z first H)/root :=
      div_le_div_of_nonneg_right hh (Real.sqrt_nonneg _)
    _=lossMoment D m z first F/root+lossMoment D m z first H/root := add_div _ _ _
    _≤(highPay rs N cut first:ℝ) := by
      unfold highPay
      push_cast
      linarith only [hF,hH]

#print axioms actual_highPay_budget

#print axioms actual_coarse_list_payment

#print axioms actual_omitted_high_payment

#print axioms actual_row_coarseNorm
#print axioms omitted_high_sum

end
end Swarm.BBFM7.UnboundedCoarseTable
