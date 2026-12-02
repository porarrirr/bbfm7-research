import Swarm.Contributions.BBFM7LiteralRootArc
import Swarm.Contributions.BBFM7GaussianCutoffTail

/-!
Unconditional middle/high arc integration on the literal source.
The variable cutoff and variance are transported without an assumed
integral or a numerically sampled tilt. The exact Gaussian tail comes
from the independently audited #303.
-/

open Polynomial MeasureTheory Set
open scoped Interval
namespace Swarm.BBFM7.LiteralPolarTail

open LiteralRootArc
open OuterFourierDamping
open BBFM7GaussianCutoffTail
open SourcePathKernel.JointFourier

noncomputable section

theorem unitVar_large (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1/3) :
    (9/16)*z ≤ unitVar z := by
  unfold unitVar
  apply (le_div_iff₀ (show 0 < (1+z)^2 by positivity)).2
  have h := pow_le_pow_left₀ (show 0 ≤ 1+z by positivity)
    (show 1+z ≤ (4:ℝ)/3 by linarith) 2
  have hh := mul_le_mul_of_nonneg_right h hz
  nlinarith only [hh]

/-- The exact prefactor, rather than its coarser exponential absorption,
reduces the constant in the entire high arc to two. -/
theorem source_high_large (m k : ℕ) (z theta : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1/3) (ht : 1 ≤ theta) (htp : theta ≤ Real.pi) :
    |ExactFourier.phase (numB (2*m)) z k theta| ≤ 2*Real.exp (-(m:ℝ)*z/2) := by
  have hc := RetainedFourier.GoodPath.cosine_low (1:ℝ) (by norm_num)
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 1) htp ht
  have hM : (9/10:ℝ) ≤ 2*(1-Real.cos theta) := by
    norm_num at hc
    linarith only [hc,hcos]
  let v := unitVar z
  let b := 1-v*(9/10)
  have hv := unitVar_pos z hz
  have hv1 := unitVar_le z hz.le
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hpre : 2*b/(2-(9/10:ℝ)) ≤ 2 := by
    apply (div_le_iff₀ (by norm_num : 0 < (2:ℝ)-9/10)).2
    linarith only [hb1]
  have hbe : b ≤ Real.exp (-v*(9/10)) := by
    dsimp [b]
    linarith only [Real.add_one_le_exp (-v*(9/10))]
  have hp := pow_le_pow_left₀ hb hbe m
  rw [← Real.exp_nat_mul] at hp
  have hvN := mul_le_mul_of_nonneg_left (unitVar_large z hz.le hz1)
    (show 0 ≤ (m:ℝ) by positivity)
  have he : Real.exp ((-v*(9/10))*(m:ℝ)) ≤ Real.exp (-(m:ℝ)*z/2) := by
    apply Real.exp_le_exp.mpr
    dsimp [v]
    nlinarith only [hvN,mul_nonneg (show 0 ≤ (m:ℝ) by positivity) hz.le]
  have h := joint_phase_sharp (Nat.log 2 m) m k z theta (9/10) hz
    (by norm_num) (by norm_num) hM
  rw [jointPhase_eq _ m (Nat.lt_pow_succ_log_self (by norm_num) m) z hz.le] at h
  calc
    _ ≤ b^m*(2*b/(2-(9/10:ℝ))) := h
    _ ≤ Real.exp (-(m:ℝ)*z/2)*2 :=
      mul_le_mul (by
        rw [show ↑m*(-v*(9/10)) = -v*(9/10)*↑m by ring] at hp
        exact hp.trans he) hpre (by positivity) (Real.exp_pos _).le
    _ = _ := by ring

private lemma square_decay (N : ℝ) (hN : 49 ≤ N) :
    N^2*Real.exp (-N/2) ≤ (49:ℝ)^2*Real.exp (-49/2) := by
  have hd : 0 ≤ N-49 := sub_nonneg.mpr hN
  have h0 : 0 ≤ N/49 := by positivity
  have h1 : N/49 ≤ Real.exp ((N-49)/49) := by
    linarith only [Real.add_one_le_exp ((N-49)/49)]
  have h2 := pow_le_pow_left₀ h0 h1 2
  rw [← Real.exp_nat_mul] at h2
  rw [show ((2:ℕ):ℝ)*((N-49)/49) = ((N-49)/49)*((2:ℕ):ℝ) by ring] at h2
  have h2' : (N/49)^2 ≤ Real.exp (((N-49)/49)*(2:ℕ)) := h2
  have h3 : Real.exp (((N-49)/49)*(2:ℕ)) ≤ Real.exp ((N-49)/2) := by
    apply Real.exp_le_exp.mpr
    norm_num
    linarith only [hd]
  have hp := mul_le_mul_of_nonneg_right (h2'.trans h3) (Real.exp_pos (-N/2)).le
  rw [← Real.exp_add,show (N-49)/2+ -N/2= -49/2 by ring] at hp
  have hrew : N^2*Real.exp (-N/2) =
      (49:ℝ)^2*((N/49)^2*Real.exp (-N/2)) := by ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hp (by norm_num)

private lemma exp_neg_24 :
    Real.exp (-49/2 : ℝ) ≤ (3/8:ℝ)^24 := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le
    ReferenceVariance.exp_neg_one_upper 24
  rw [← Real.exp_nat_mul] at h
  rw [show ((24:ℕ):ℝ)*-1 = (-24:ℝ) by norm_num] at h
  exact (Real.exp_le_exp.mpr (by norm_num : (-49/2:ℝ) ≤ -24)).trans h

def absCurve (m k : ℕ) (z theta : ℝ) : ℝ :=
  2*(1-Real.cos theta)*|ExactFourier.phase (numB (2*m)) z k theta|

lemma absCurve_continuous (m k : ℕ) (z : ℝ) :
    Continuous (absCurve m k z) :=
  (continuous_const.mul (continuous_const.sub Real.continuous_cos)).mul
    (ExactFourier.phase_continuous (numB (2*m)) z k).abs

/-- Literal high-arc payment for every large tilt and every admissible count.
The improved bound uses sqrt(V)<=N (not sqrt(V)<=5N). -/
theorem high_arc_payment (m k : ℕ) (z V : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1/3)
    (hN : 49 ≤ (m:ℝ)*z) (hV : 0 ≤ V) (hVu : V ≤ 5*((m:ℝ)*z)) :
    V*Real.sqrt V*(∫ theta in (1:ℝ)..Real.pi, absCurve m k z theta) ≤ 1/50000 := by
  let N := (m:ℝ)*z
  have hN0 : 0 ≤ N := by linarith
  have hN2 : 5*N ≤ N^2 := by
    nlinarith only [mul_nonneg hN0 (show 0 ≤ N-5 by linarith)]
  have hVs : Real.sqrt V ≤ N := by
    have h := Real.sqrt_le_sqrt (hVu.trans hN2)
    rwa [Real.sqrt_sq hN0] at h
  have hnorm : V*Real.sqrt V ≤ 5*N^2 := by
    have h := mul_le_mul hVu hVs (Real.sqrt_nonneg V) (by positivity : 0 ≤ 5*N)
    nlinarith only [h]
  have hab : (1:ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have hp (theta : ℝ) (ht : theta ∈ Icc (1:ℝ) Real.pi) :
      absCurve m k z theta ≤ 8*Real.exp (-N/2) := by
    have h := source_high_large m k z theta hz hz1 ht.1 ht.2
    have hc : 2*(1-Real.cos theta) ≤ 4 := by linarith only [Real.neg_one_le_cos theta]
    unfold absCurve
    calc
      _ ≤ 4*(2*Real.exp (-N/2)) :=
        mul_le_mul hc (by simpa [N] using h) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hconst : Continuous fun _ : ℝ => 8*Real.exp (-N/2) := continuous_const
  have hi := intervalIntegral.integral_mono_on hab
    ((absCurve_continuous m k z).intervalIntegrable (μ:=volume) _ _)
    (hconst.intervalIntegrable (μ:=volume) _ _) hp
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  have hiv : (∫ theta in (1:ℝ)..Real.pi,absCurve m k z theta) ≤
      24*Real.exp (-N/2) := by
    have h := mul_le_mul_of_nonneg_right
      (show Real.pi-1 ≤ 3 by linarith only [Real.pi_lt_four])
      (show 0 ≤ 8*Real.exp (-N/2) by positivity)
    linarith only [hi,h]
  calc
    _ ≤ V*Real.sqrt V*(24*Real.exp (-N/2)) :=
      mul_le_mul_of_nonneg_left hiv (by positivity)
    _ ≤ (5*N^2)*(24*Real.exp (-N/2)) :=
      mul_le_mul_of_nonneg_right hnorm (by positivity)
    _ = 120*(N^2*Real.exp (-N/2)) := by ring
    _ ≤ 120*((49:ℝ)^2*Real.exp (-49/2)) :=
      mul_le_mul_of_nonneg_left (square_decay N hN) (by norm_num)
    _ ≤ 120*((49:ℝ)^2*(3/8)^24) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left exp_neg_24 (by norm_num))
        (by norm_num)
    _ ≤ _ := by norm_num

/-- Exact normalization identity for arbitrary finite frequency intervals. -/
theorem scale_quad (V a b : ℝ) (hV : 0 < V) (f : ℝ → ℝ) :
    V*Real.sqrt V*(∫ theta in a..b,theta^2*f (Real.sqrt V*theta)) =
      ∫ s in (Real.sqrt V*a)..(Real.sqrt V*b),s^2*f s := by
  have hs : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  let g : ℝ → ℝ := fun s => s^2*f s
  have hcomp := intervalIntegral.integral_comp_mul_left (a := a) (b := b)
    (c := Real.sqrt V) g
  have hinv : (∫ s in (Real.sqrt V*a)..(Real.sqrt V*b),g s) =
      Real.sqrt V*∫ theta in a..b,g (Real.sqrt V*theta) := by
    rw [hcomp hs.ne',smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  change _ = ∫ s in (Real.sqrt V*a)..(Real.sqrt V*b),g s
  rw [hinv,mul_comm V (Real.sqrt V),mul_assoc,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro theta _
  dsimp [g]
  rw [mul_pow,Real.sq_sqrt hV.le]
  ring

/-- A lower bound on the normalized rate and on the physical cutoff
suffices for the actual middle arc. No quadrature or assumed integral. -/
theorem middle_arc_payment (m k : ℕ) (z V d s0 : ℝ)
    (hz : 0 < z) (hV : 0 < V) (hd : 0 < d)
    (hs0 : 0 < s0) (hs0a : s0 ≤ Real.sqrt V/4)
    (hdec : d*V ≤ (9/10)*((m:ℝ)*unitVar z-1)) :
    V*Real.sqrt V*(∫ theta in (1/4:ℝ)..1, absCurve m k z theta) ≤
      tailMoment d s0 2 := by
  let g : ℝ → ℝ := fun s => Real.exp (-d*s^2)
  have hp (theta : ℝ) (ht : theta ∈ Icc (1/4:ℝ) 1) :
      absCurve m k z theta ≤ theta^2*g (Real.sqrt V*theta) := by
    have h := source_middle m k z theta hz (by linarith only [ht.1]) ht.2
    have he : Real.exp (-(9/10)*((m:ℝ)*unitVar z-1)*theta^2) ≤
        g (Real.sqrt V*theta) := by
      dsimp [g]
      rw [mul_pow,Real.sq_sqrt hV.le]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hdec (sq_nonneg theta)]
    have hc : 2*(1-Real.cos theta) ≤ theta^2 := by
      linarith only [Real.one_sub_sq_div_two_le_cos (x := theta)]
    unfold absCurve
    exact mul_le_mul hc (h.trans he) (abs_nonneg _) (sq_nonneg _)
  have hi := intervalIntegral.integral_mono_on (by norm_num : (1/4:ℝ) ≤ 1)
    ((absCurve_continuous m k z).intervalIntegrable (μ:=volume) _ _)
    ((by dsimp [g]; fun_prop :
      Continuous fun theta => theta^2*g (Real.sqrt V*theta)).intervalIntegrable (μ:=volume) _ _) hp
  have hscaled := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ V*Real.sqrt V)
  rw [scale_quad V (1/4) 1 hV g] at hscaled
  apply hscaled.trans
  have hs := Real.sqrt_nonneg V
  have horder : Real.sqrt V*(1/4:ℝ) ≤ Real.sqrt V*1 := by nlinarith
  rw [intervalIntegral.integral_of_le horder]
  unfold tailMoment integrand
  have hint := (gauss_moment_integrable hd 2).mono_set (Ioi_subset_Ioi hs0.le)
  exact setIntegral_mono_set hint (ae_of_all _ (fun s => by positivity))
    (Filter.Eventually.of_forall (fun s hs' => by
      exact lt_of_le_of_lt (by linarith only [hs0a]) hs'.1))

/-- Full normalized outer arc, with the same lattice multiplier as
the original source Fourier inversion. -/
theorem outside_arc_payment (m k : ℕ) (z V d s0 : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1/3) (hN : 49 ≤ (m:ℝ)*z)
    (hV : 0 < V) (hVu : V ≤ 5*((m:ℝ)*z))
    (hd : 0 < d) (hs0 : 0 < s0) (hs0a : s0 ≤ Real.sqrt V/4)
    (hdec : d*V ≤ (9/10)*((m:ℝ)*unitVar z-1)) :
    V*Real.sqrt V*(∫ theta in (1/4:ℝ)..Real.pi,absCurve m k z theta) ≤
      tailMoment d s0 2+1/50000 := by
  have hm := middle_arc_payment m k z V d s0 hz hV hd hs0 hs0a hdec
  have hh := high_arc_payment m k z V hz hz1 hN hV.le hVu
  have hcont := absCurve_continuous m k z
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (1/4) 1) (hcont.intervalIntegrable 1 Real.pi)]
  rw [mul_add]
  linarith only [hm,hh]

/-- Physical cell transport for the improved angular rate. This is
the direct expression used by the directed rational replay. -/
theorem cell_outside_arc_payment (m k : ℕ) (z V N0 vl vu root d s0 : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1/3) (hN : 49 ≤ (m:ℝ)*z)
    (hN0 : 0 < N0) (hNmin : N0 ≤ (m:ℝ)*z)
    (hV : 0 < V) (hVl : vl*((m:ℝ)*z) ≤ V)
    (hVu : V ≤ vu*((m:ℝ)*z)) (hvu : vu ≤ 5)
    (hr : root*z ≤ unitVar z) (hd : 0 < d)
    (hdcell : d*vu ≤ (9/10)*(root-1/N0))
    (hs0 : 0 < s0) (hs0a : 16*s0^2 ≤ vl*N0) (hvl : 0 ≤ vl) :
    V*Real.sqrt V*(∫ theta in (1/4:ℝ)..Real.pi,absCurve m k z theta) ≤
      tailMoment d s0 2+1/50000 := by
  let N := (m:ℝ)*z
  have hN0' : 0 ≤ N := by linarith
  have hv5 := hVu.trans (mul_le_mul_of_nonneg_right hvu hN0')
  have hVcut : 16*s0^2 ≤ V :=
    hs0a.trans ((mul_le_mul_of_nonneg_left hNmin hvl).trans hVl)
  have hcut : s0 ≤ Real.sqrt V/4 := by
    have hs := Real.sq_sqrt hV.le
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h)
      (show 0 < s0+Real.sqrt V/4 by positivity)
    nlinarith only [hp,hs,hVcut]
  have hroot := mul_le_mul_of_nonneg_left hr (show 0 ≤ (m:ℝ) by positivity)
  have hratio : 1 ≤ N/N0 := (le_div_iff₀ hN0).2 (by simpa using hNmin)
  have hdec : d*V ≤ (9/10)*((m:ℝ)*unitVar z-1) := by
    have h1 := mul_le_mul_of_nonneg_left hVu hd.le
    have h2 := mul_le_mul_of_nonneg_right hdcell hN0'
    have heq : ((9/10)*(root-1/N0))*N = (9/10)*(root*N-N/N0) := by ring
    rw [heq] at h2
    nlinarith only [h1,h2,hroot,hratio]
  exact outside_arc_payment m k z V d s0 hz hz1 hN hV hv5 hd hs0 hcut hdec

end
end Swarm.BBFM7.LiteralPolarTail

#print axioms Swarm.BBFM7.LiteralPolarTail.high_arc_payment
#print axioms Swarm.BBFM7.LiteralPolarTail.cell_outside_arc_payment
