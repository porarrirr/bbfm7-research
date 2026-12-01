import Swarm.Contributions.BBFM7UnboundedCoarseLoss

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
open DirectedScalarReplay UnboundedCoarseLoss

noncomputable section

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
  let Q := lossMoment D m z first (fun l => p*(l i:ℝ))
  let W := (a/p)*Q/root
  have hz : 0<z := Real.exp_pos _
  have hz1 : z≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hl.le)
  have ht0 : 0<t := by dsimp [t]; positivity
  have hp : 0<p := SmallTilt.prob_pos _ (levelTilt_range i z hz hz1).1
  have ha : 0≤a := lossCoeff_nonneg lam z hl.le hz hz1 i
  have hac0 : 0≤(r.ac:ℝ) := ha.trans hac
  have hn : 0<n := by dsimp [n]; positivity
  have hr : 0<root := Real.sqrt_pos.2 hn
  have hca : a≤2*t*p := by
    have hp2 : 0≤probability ((levelTilt i z)^2) := by unfold probability; positivity
    have heq : probability (levelTilt i z)=p := rfl
    unfold a lossCoeff
    rw [heq]
    calc
      _≤lam*(2*(2:ℝ)^i*p) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_self _ hp2) (by positivity)) hl.le
      _=_ := by dsimp [t]; ring
  have hp_exp : p≤Real.exp (-t) := by
    have h := prob_le_tilt (levelTilt i z) (levelTilt_range i z hz hz1).1.le
    rw [show levelTilt i z=Real.exp (-t) by exact tilt_exp i lam] at h
    exact h
  have hCeq : C=(if first then min (Cbound r:ℝ) (3/2) else (Cbound r:ℝ)) := by
    cases first <;> simp [C,c,Rat.cast_min]
  have hcM := actual_coarse_Cbound D i m lam hl hi r htl.le ht first
  dsimp only at hcM
  rw [← hCeq] at hcM
  change 0≤Q ∧ Q≤C ∧ 0≤C ∧ C≤7/4 ∧ Q^2≤p*(levelRow i m:ℝ)*C at hcM
  obtain ⟨hQ,hQC,hC,hC7,hQ2⟩ := hcM
  have hcap0 : (levelRow i m:ℝ)*(2:ℝ)^i≤(m:ℝ) := by exact_mod_cast level_capacity i m
  have hcap : (levelRow i m:ℝ)≤n/t := by
    apply (le_div_iff₀ ht0).2
    dsimp [n,t]
    have h := mul_le_mul_of_nonneg_left hcap0 hl.le
    nlinarith only [h]
  have hQ2' : Q^2≤p*C*n/t := by
    calc
      _≤p*(levelRow i m:ℝ)*C := hQ2
      _≤p*(n/t)*C := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcap hp.le) hC
      _=_ := by ring
  have h := coarse_scalar_four t p a C n Q ht0 hp ha hca hC hC7 hn hQ hQC hQ2' hp_exp
  dsimp only at h
  change 0≤W ∧ W≤2*t*C/root ∧ W≤3*Real.sqrt (t*Real.exp (-t)) ∧
    W≤a*C/(p*root) ∧ W≤a*Real.sqrt (C/(p*t)) at h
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
  have hE : Real.exp (-t)≤((expBox r.tl).2:ℝ) :=
    (Real.exp_le_exp.mpr (by linarith only [ht])).trans (expBox_sound r.tl htl.le).2
  have hE0 : 0≤((expBox r.tl).2:ℝ) := (Real.exp_pos _).le.trans hE
  have hprod : t*Real.exp (-t)≤(r.tu:ℝ)*((expBox r.tl).2:ℝ) :=
    mul_le_mul htu hE (Real.exp_pos _).le htu0
  have hprod0 : 0≤r.tu*(expBox r.tl).2 := by exact_mod_cast mul_nonneg htu0 hE0
  have hs := (sqrtRound_sound (r.tu*(expBox r.tl).2) hprod0).2
  push_cast at hs
  have h2 : W≤(up (3*sqrtUp (r.tu*(expBox r.tl).2)):ℝ) := by
    calc
      _≤3*Real.sqrt (t*Real.exp (-t)) := h.2.2.1
      _≤3*Real.sqrt ((r.tu:ℝ)*((expBox r.tl).2:ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (by norm_num)
      _≤3*(sqrtUp (r.tu*(expBox r.tl).2):ℝ) :=
        mul_le_mul_of_nonneg_left hs (by norm_num)
      _≤_ := by
        have hu := cast_up (3*sqrtUp (r.tu*(expBox r.tl).2))
        push_cast at hu
        exact hu
  have hW : W≤(coarseNorm r N first:ℝ) := by
    let ans := min (up (2*r.tu*c/sqrtDown N))
      (up (3*sqrtUp (r.tu*(expBox r.tl).2)))
    have hans : W≤(ans:ℝ) := by
      unfold ans
      push_cast [Rat.cast_min]
      exact le_min h1 h2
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
        exact div_nonneg (by exact_mod_cast hC) (mul_nonneg hpl0.le htl.le)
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
      change W≤((if 0<r.pl then min ans (min
        (up (r.ac*c/(r.pl*sqrtDown N))) (up (r.ac*sqrtUp (c/(r.pl*r.tl)))))
        else ans):ℝ)
      rw [if_pos hpl0]
      push_cast [Rat.cast_min]
      exact le_min hans (le_min h3 h4)
    · change W≤((if 0<r.pl then min ans (min
        (up (r.ac*c/(r.pl*sqrtDown N))) (up (r.ac*sqrtUp (c/(r.pl*r.tl)))))
        else ans):ℝ)
      rw [if_neg hpl0]
      exact hans
  have heq : (fun l : ℕ → ℕ => a*(l i:ℝ)) =
      (fun l => (a/p)*(p*(l i:ℝ))) := by
    funext l
    field_simp [ne_of_gt hp]
  change lossMoment D m z first (fun l => a*(l i:ℝ))/root≤_
  rw [heq,lossMoment_scale D m z hz.le first (a/p) (div_nonneg ha hp.le)]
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
      _=_ := by rw [mul_assoc,← Real.exp_add]; congr 1; ring
  apply nonneg_le_of_sq_le (highWeight_nonneg _) (by positivity)
  unfold highWeight
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,← Real.exp_nat_mul]
  norm_num at *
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
  have he : Real.exp (-32)≤1/(2:ℝ)^32 := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by positivity) h32
  simp only [pow_zero,mul_one] at hs
  calc
    _≤(4/3)*highWeight t := hs
    _≤(4/3)*(24*Real.exp (-32)) :=
      mul_le_mul_of_nonneg_left (highWeight_start t ht) (by norm_num)
    _≤1/10^8 := by norm_num at he ⊢; linarith only [he]

#print axioms actual_row_coarseNorm
#print axioms omitted_high_sum

end
end Swarm.BBFM7.UnboundedCoarseTable
