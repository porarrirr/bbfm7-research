import Swarm.Contributions.BBFM7CentralAccepted

/-!
Conversion of the concrete accepted scalar checks to the actual #345
CoarseEnvelope, leaving exactly the signed coefficient envelope premise.
The geometric-window lemmas are independent of a particular source array.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.SourcePathKernel.JointMoments
open Swarm.BBFM7.SourcePathKernel.JointMoments.Exponential
open Swarm.BBFM7.SourcePathKernel.JointMoments.Exponential.Stopped
open Swarm.BBFM7.LiteralUniformClassification
open Swarm.BBFM7.AlgebraicCentralMoment
open Swarm.BBFM7.TiltedUniformLoss
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.CentralMomentPayment
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.CentralFineMoments
open Swarm.BBFM7.CentralUnconditionalCurvature
open scoped BigOperators

namespace Swarm.BBFM7.CentralAccepted

/-- Exact scalar conversion. The mode index is relative to the first
prefix M-32, not a polynomial coefficient index. -/
noncomputable def envelope_of_localCheck (M : ℕ) (w : Witness)
    (hM : 32 ≤ M) (h : localCheck M w = true)
    (henv : ∀ a, M - 32 ≤ a → a ≤ M → ∀ j : ℤ,
      polyMass (tiltedPoly (prefixNumerator M a) ((w.num : ℝ)/4096)) *
        ((w.B : ℝ)/2^60) * ((w.R2 : ℝ) -
          ((j : ℝ)-(mode w (a-(M-32)) : ℝ))^2) ≤
      second (coeffZ (tiltedPoly (prefixNumerator M a) ((w.num : ℝ)/4096))) j) :
    CoarseEnvelope M ((w.num : ℝ)/4096) := by
  unfold localCheck at h
  obtain ⟨hs, hmodes⟩ := Bool.and_eq_true_iff.mp h
  have hs' : 1536 ≤ w.num ∧ w.num ≤ 4096 ∧ 65536 ≤ w.B ∧
      w.B ≤ 2^60 ∧ w.R2 < 10^9 ∧ 4 ≤ w.h8 ∧ w.modes.length = 33 ∧
      16*budget4 M w ≤ w.u8^2 ∧
      (w.u8+w.h8+4)^2+576 ≤ 64*w.R2 := of_decide_eq_true hs
  obtain ⟨_, _, hB, _, hRmax, hh, _, hS, hR⟩ := hs'
  refine {
    B := (w.B : ℝ)/2^60
    R2 := (w.R2 : ℝ)
    gamma := (w.gamma : ℝ)
    h := (w.h8 : ℝ)/8
    Dminus := (w.dm : ℝ)
    Dplus := (w.dp : ℝ)
    xi := fun a => (mode w (a-(M-32)) : ℝ)
    hB := ?_
    hR0 := by positivity
    hRmax := by exact_mod_cast hRmax
    hh := ?_
    hgamma := by positivity
    hDm := by positivity
    hDp := by positivity
    henv := henv
    hxi := ?_
    hradius := ?_ }
  · have hb : (65536 : ℝ) ≤ (w.B : ℝ) := by exact_mod_cast hB
    rw [show (2 : ℝ)^(-44 : ℤ) = (65536 : ℝ)/2^60 by norm_num]
    exact div_le_div_of_nonneg_right hb (by positivity)
  · have hh' : (4 : ℝ) ≤ (w.h8 : ℝ) := by exact_mod_cast hh
    linarith only [hh']
  · intro a ha ham
    let i := a-(M-32)
    have hi : i < 33 := by dsimp [i]; omega
    have hmidx : M-(M-32) = 32 := by omega
    have hdiff : 32-i = M-a := by dsimp [i]; omega
    have hc : mode w i ≤ 2*center9 M ∧
        mode w i ≤ mode w 32+w.dm ∧
        mode w 32 ≤ mode w i+(32-i)+w.dp :=
      of_decide_eq_true (List.all_eq_true.mp hmodes i (List.mem_range.mpr hi))
    have hl : (mode w i : ℝ) ≤ (mode w 32 : ℝ)+(w.dm : ℝ) := by
      exact_mod_cast hc.2.1
    have hrn : mode w 32 ≤ mode w i+(M-a)+w.dp := by
      simpa only [hdiff] using hc.2.2
    have hr : (mode w 32 : ℝ) ≤
        (mode w i : ℝ)+((M-a : ℕ) : ℝ)+(w.dp : ℝ) := by exact_mod_cast hrn
    change -(w.dm : ℝ) ≤ (mode w (M-(M-32)) : ℝ)-(mode w i : ℝ) ∧
      (mode w (M-(M-32)) : ℝ)-(mode w i : ℝ) ≤
        ((M-a : ℕ) : ℝ)+(w.dp : ℝ)
    rw [hmidx]
    exact ⟨by linarith only [hl], by linarith only [hr]⟩
  · let S : ℝ := ((M : ℝ)+1)/2+1+((w.dm : ℝ)+(w.gamma : ℝ))^2+
        (5/2+max 0 ((w.dp : ℝ)+1/2-(w.gamma : ℝ)))^2
    have hsub : ((2*w.dp+1-2*w.gamma : ℕ) : ℝ) =
        2*max 0 ((w.dp : ℝ)+1/2-(w.gamma : ℝ)) := by
      by_cases ht : 2*w.gamma ≤ 2*w.dp+1
      · have ht' : 2*(w.gamma : ℝ) ≤ 2*(w.dp : ℝ)+1 := by exact_mod_cast ht
        rw [Nat.cast_sub ht, max_eq_right (by linarith only [ht'])]
        push_cast
        ring
      · have ht' : 2*(w.dp : ℝ)+1 ≤ 2*(w.gamma : ℝ) := by
          exact_mod_cast (show 2*w.dp+1 ≤ 2*w.gamma by omega)
        rw [Nat.sub_eq_zero_of_le (show 2*w.dp+1 ≤ 2*w.gamma by omega),
          Nat.cast_zero, max_eq_left (by linarith only [ht'])]
        ring
    have he : (budget4 M w : ℝ) = 4*S := by
      unfold budget4 S
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsub]
      ring
    have hSr : 16*(budget4 M w : ℝ) ≤ (w.u8 : ℝ)^2 := by exact_mod_cast hS
    rw [he] at hSr
    have hSle : S ≤ ((w.u8 : ℝ)/8)^2 := by nlinarith only [hSr]
    have hRr : ((w.u8 : ℝ)+(w.h8 : ℝ)+4)^2+576 ≤ 64*(w.R2 : ℝ) := by
      exact_mod_cast hR
    have hRle : ((w.u8 : ℝ)/8+(w.h8 : ℝ)/8+1/2)^2 ≤ (w.R2 : ℝ)-9 := by
      nlinarith only [hRr]
    exact radius_from_upper S ((w.u8 : ℝ)/8) ((w.h8 : ℝ)/8) (w.R2 : ℝ)
      (by dsimp [S]; positivity) (by positivity) (by positivity) hSle hRle

/-- An adjacent ratio bound propagates through any positive log-concave
sequence; the reversed sequence has the identical property. -/
theorem ratio_step (a b c r : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hlc : a*c ≤ b^2) (hratio : b ≤ r*a) : c ≤ r*b := by
  apply (mul_le_mul_iff_right₀ ha).mp
  have hh := mul_le_mul_of_nonneg_right hratio hb
  nlinarith only [hlc, hh]

/-- Certified geometric tail, using only the boundary value and a
uniform adjacent ratio. No floating point or infinite sum is needed. -/
theorem geometric_tail (r u : ℝ) (f : ℕ → ℝ) (n : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hu : 0 ≤ u)
    (hf : f 0 ≤ u) (hstep : ∀ i < n, f (i+1) ≤ r*f i) :
    (∑ i ∈ Finset.range n, f (i+1)) ≤ u*r/(1-r) := by
  have hpow : ∀ i ≤ n, f i ≤ u*r^i := by
    intro i hi
    induction i with
    | zero => simpa using hf
    | succ i ih =>
      calc
        f (i+1) ≤ r*f i := hstep i (by omega)
        _ ≤ r*(u*r^i) := mul_le_mul_of_nonneg_left (ih (by omega)) hr0
        _ = u*r^(i+1) := by rw [pow_succ]; ring
  have hgeom : ∀ k : ℕ, (∑ i ∈ Finset.range k, u*r^(i+1))*(1-r) =
      u*r-u*r^(k+1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ r (k+1)]
      ring
  have hs : (∑ i ∈ Finset.range n, f (i+1)) ≤
      ∑ i ∈ Finset.range n, u*r^(i+1) := by
    apply Finset.sum_le_sum
    intro i hi
    exact hpow (i+1) (by have := Finset.mem_range.mp hi; omega)
  apply (le_div_iff₀ (sub_pos.mpr hr1)).2
  calc
    _ ≤ (∑ i ∈ Finset.range n, u*r^(i+1))*(1-r) :=
      mul_le_mul_of_nonneg_right hs (by linarith)
    _ = u*r-u*r^(n+1) := hgeom n
    _ ≤ u*r := sub_le_self _ (mul_nonneg hu (pow_nonneg hr0 _))

/-- Signed cross-product acceptance uses an upper mass bound only for
nonnegative RHS, and a lower mass bound for negative RHS. -/
theorem normalized_from_cross (Z Zlo Zhi rhs dl actual : ℝ)
    (hZ : 0 < Z) (hlo : Zlo ≤ Z) (hhi : Z ≤ Zhi) (hdl : dl ≤ actual)
    (hpos : 0 ≤ rhs → rhs*Zhi ≤ dl)
    (hneg : rhs ≤ 0 → rhs*Zlo ≤ dl) :
    rhs ≤ actual/Z := by
  apply (le_div_iff₀ hZ).2
  by_cases h : 0 ≤ rhs
  · exact (mul_le_mul_of_nonneg_left hhi h).trans ((hpos h).trans hdl)
  · have hn : rhs ≤ 0 := le_of_lt (lt_of_not_ge h)
    exact (mul_le_mul_of_nonpos_left hlo hn).trans ((hneg hn).trans hdl)

/-- Once the boundary pays the adverse curvature of a monotone tail,
all farther indices are covered without inspecting their coefficients. -/
theorem tail_delta (B R d d0 p q c U Z : ℝ)
    (hB : 0 ≤ B) (hd0 : 0 ≤ d0) (hd : d0 ≤ d)
    (hZ : 0 < Z) (hc : 0 ≤ c) (hp : p ≤ U) (hq : q ≤ U)
    (hpay : 2*U ≤ B*(d0^2-R)*Z) :
    B*(R-d^2) ≤ (2*c-p-q)/Z := by
  apply (le_div_iff₀ hZ).2
  have hs : d0^2 ≤ d^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ d+d0 by linarith)]
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hs R) hB) hZ.le
  nlinarith only [hh, hpay, hc, hp, hq]

#print axioms envelope_of_localCheck
#print axioms ratio_step
#print axioms geometric_tail
#print axioms normalized_from_cross
#print axioms tail_delta

end Swarm.BBFM7.CentralAccepted
