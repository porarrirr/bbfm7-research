import Swarm.Contributions.BBFM7CentralUnconditionalCurvature
import Mathlib.Tactic

/-!
Reference-denominator scaling eliminates exact homogeneous source masses
from the central packed replay. Both transition coefficients are at most
one, including the odd-row carry correction. This is a candidate for
kernel verification, not the finite certificate acceptance theorem.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.TiltedUniformLoss
open Swarm.BBFM7.LiteralDeficiency
open Swarm.BBFM7.CentralUnconditionalCurvature

namespace Swarm.BBFM7.CentralReferenceReplay

set_option maxHeartbeats 1000000

noncomputable section

def refMass (m : ℕ) (z : ℝ) : ℝ :=
  (1+z)^(2*m) * mass z (tailFactor m 0)

lemma tailMass_pos (m a : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z) :
    0 < mass z (tailFactor m a) := by
  apply mass_positive_of_constant z hz _ (tailFactor_nonneg m a)
  rw [(tailFactor_low_coefficients m a ha).1]
  norm_num

lemma jumpMass_pos (m : ℕ) (z : ℝ) (hz : 0 ≤ z) : 0 < mass z (jump m) := by
  apply mass_positive_of_constant z hz _ (fun k => (jump_coeff_bounded m k).1)
  rw [jump_coeff_zero]
  norm_num

lemma refMass_pos (m : ℕ) (z : ℝ) (hz : 0 ≤ z) : 0 < refMass m z := by
  unfold refMass
  exact mul_pos (pow_pos (by linarith) _) (tailMass_pos m 0 (by omega) z hz)

lemma refMass_step (m : ℕ) (z : ℝ) :
    refMass (m+1) z = (1+z)^2 * mass z (jump m) * refMass m z := by
  unfold refMass
  rw [tailFactor_top_step m 0 (by omega), map_mul,
    show 2*(m+1)=2*m+2 by omega, pow_add]
  ring

lemma refMass_half (m : ℕ) (z : ℝ) :
    refMass m z = (1+z)^(2*m) * (1+z^2)^(m%2) * refMass (m/2) (z^2) := by
  unfold refMass
  rw [tail_split m 0 (by omega)]
  simp only [Nat.sub_zero, Nat.zero_div, map_mul, map_pow, map_add, map_one,
    SourcePathKernel.mass_X, mass_comp_square]
  have hp : (1+z^2)^m = (1+z^2)^(m%2) * (1+z^2)^(2*(m/2)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp]
  ring

def normPoly (P : ℤ[X]) (z : ℝ) : ℝ[X] :=
  C ((mass z P)⁻¹) * tiltedPoly P z

def normBern (z : ℝ) : ℝ[X] :=
  C ((1+z)⁻¹) * (1+C z*X)

def scaledRow (m : ℕ) (z : ℝ) : ℝ[X] :=
  C ((refMass m z)⁻¹) * tiltedPoly (numB (2*m)) z

def alpha (z : ℝ) : ℝ := ((1+z)^2)⁻¹
def beta (m : ℕ) (z : ℝ) : ℝ := ((1+z^2)^(m%2))⁻¹

lemma alpha_nonneg (z : ℝ) (hz : 0 ≤ z) : 0 ≤ alpha z := by
  unfold alpha
  positivity

lemma beta_nonneg (m : ℕ) (z : ℝ) : 0 ≤ beta m z := by
  unfold beta
  positivity

lemma normPoly_mass (P : ℤ[X]) (z : ℝ) (h : 0 < mass z P) :
    polyMass (normPoly P z) = 1 := by
  rw [normPoly, polyMass_mul, polyMass_tiltedPoly]
  simp [polyMass, h.ne']

lemma normBern_mass (z : ℝ) (hz : 0 ≤ z) : polyMass (normBern z) = 1 := by
  have h : 1+z ≠ 0 := by linarith
  simp [polyMass, normBern, h]

/-- The actual source recurrence, normalized by the denominator instead
of the numerator. In the odd case the extra stride-two reference factor
is paid by beta, not silently dropped. -/
theorem scaledRow_step (m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    scaledRow (m+1) z =
      C (alpha z) * (normPoly (jump m) z * scaledRow m z) +
      C (beta (m+1) z) *
        ((normBern z)^(2*(m+1)) * (scaledRow ((m+1)/2) (z^2)).comp (X^2)) := by
  have hz1 : 1+z ≠ 0 := by linarith
  have hz2 : 1+z^2 ≠ 0 := by positivity
  have hJ := (jumpMass_pos m z hz).ne'
  have hR := (refMass_pos m z hz).ne'
  have hH := (refMass_pos ((m+1)/2) (z^2) (sq_nonneg z)).ne'
  have hl : (refMass (m+1) z)⁻¹ =
      alpha z * (mass z (jump m))⁻¹ * (refMass m z)⁻¹ := by
    rw [refMass_step]
    unfold alpha
    field_simp [hz1, hJ, hR]
  have hr : (refMass (m+1) z)⁻¹ =
      beta (m+1) z * ((1+z)⁻¹)^(2*(m+1)) *
        (refMass ((m+1)/2) (z^2))⁻¹ := by
    rw [refMass_half]
    unfold beta
    rw [inv_pow]
    field_simp [hz1, hz2, hH]
  have hlC : C ((refMass (m+1) z)⁻¹) =
      C (alpha z) * C ((mass z (jump m))⁻¹) * C ((refMass m z)⁻¹) := by
    rw [← map_mul, ← map_mul, ← hl]
  have hrC : C ((refMass (m+1) z)⁻¹) =
      C (beta (m+1) z) * (C ((1+z)⁻¹))^(2*(m+1)) *
        C ((refMass ((m+1)/2) (z^2))⁻¹) := by
    rw [← map_pow, ← map_mul, ← map_mul, ← hr]
  have hsrc : numB (2*(m+1)) =
      jump m * numB (2*m) +
        (1+X)^(2*(m+1)) * (numB (m+1)).comp (X^2) := by
    simpa only [Nat.mul_add, Nat.mul_one] using numB_even_recurrence m
  unfold scaledRow normPoly normBern
  rw [hsrc, tiltedPoly_add, tiltedPoly_mul, tiltedPoly_mul,
    tiltedPoly_pow, tiltedPoly_one_add_X, numB_even_part (m+1), tiltedPoly_comp_X_sq]
  rw [mul_add]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, mul_pow]
  congr 1
  · rw [hlC]
    ring
  · rw [hrC]
    ring

lemma polyMass_add' (P Q : ℝ[X]) : polyMass (P+Q) = polyMass P+polyMass Q := by
  simp [polyMass]

lemma polyMass_C' (r : ℝ) : polyMass (C r) = r := by simp [polyMass]

lemma polyMass_pow' (P : ℝ[X]) (n : ℕ) : polyMass (P^n) = (polyMass P)^n := by
  simp [polyMass]

/-- Only bounded scalar operations are needed for the directed upper mass.
This equality is valid at every depth, not just the coarse rows. -/
theorem scaledMass_step (m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    polyMass (scaledRow (m+1) z) =
      alpha z * polyMass (scaledRow m z) +
      beta (m+1) z * polyMass (scaledRow ((m+1)/2) (z^2)) := by
  rw [scaledRow_step m z hz]
  simp only [polyMass_add', polyMass_mul, polyMass_C', polyMass_pow',
    polyMass_comp_X_pow, normPoly_mass _ _ (jumpMass_pos m z hz),
    normBern_mass z hz, one_pow, one_mul]

def scaledPrefix (m a : ℕ) (z : ℝ) : ℝ[X] :=
  C ((refMass a z * mass z (tailFactor m a))⁻¹) *
    tiltedPoly (prefixNumerator m a) z

/-- Every prefix uses the same row mass; the positive tail is normalized
separately. No prefix normalizer or homogeneous tilt powers are necessary. -/
theorem scaledPrefix_eq (m a : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z) :
    scaledPrefix m a z = normPoly (tailFactor m a) z * scaledRow a z := by
  have hT := (tailMass_pos m a ha z hz).ne'
  have hR := (refMass_pos a z hz).ne'
  have h : (refMass a z * mass z (tailFactor m a))⁻¹ =
      (mass z (tailFactor m a))⁻¹ * (refMass a z)⁻¹ := by
    field_simp [hT,hR]
  unfold scaledPrefix normPoly scaledRow prefixNumerator
  rw [tiltedPoly_mul, h, map_mul]
  ring

theorem scaledPrefix_mass (m a : ℕ) (ha : a ≤ m) (z : ℝ) (hz : 0 ≤ z) :
    polyMass (scaledPrefix m a z) = polyMass (scaledRow a z) := by
  rw [scaledPrefix_eq m a ha z hz, polyMass_mul,
    normPoly_mass _ _ (tailMass_pos m a ha z hz), one_mul]

/-- The precise curvature field required by #345; positive scaling cancels
without evaluating any homogeneous source mass. -/
theorem scaledPrefix_henv (M a : ℕ) (ha : a ≤ M) (z B R xi : ℝ)
    (hz : 0 ≤ z) (j : ℤ)
    (h : polyMass (scaledPrefix M a z)*B*(R-((j:ℝ)-xi)^2) ≤
      second (coeffZ (scaledPrefix M a z)) j) :
    polyMass (tiltedPoly (prefixNumerator M a) z)*B*(R-((j:ℝ)-xi)^2) ≤
      second (coeffZ (tiltedPoly (prefixNumerator M a) z)) j := by
  let c := (refMass a z * mass z (tailFactor M a))⁻¹
  let P := tiltedPoly (prefixNumerator M a) z
  have hc : 0 < c := inv_pos.mpr
    (mul_pos (refMass_pos a z hz) (tailMass_pos M a ha z hz))
  change polyMass (C c*P)*B*(R-((j:ℝ)-xi)^2) ≤ second (coeffZ (C c*P)) j at h
  rw [polyMass_mul, polyMass_C'] at h
  have he : coeffZ (C c*P) = fun i => c*coeffZ P i :=
    funext (CentralUnconditionalCurvature.coeffZ_C_mul c P)
  rw [he, second_smul] at h
  change polyMass P*B*(R-((j:ℝ)-xi)^2) ≤ second (coeffZ P) j
  apply (mul_le_mul_iff_of_pos_left hc).mp
  simpa [mul_assoc] using h

/-- Signed curvature with a global upper mass deficit. Here p and l are
in the same units; T is true mass, L the sum of lower digits, U an
outward upper mass. The sign of q need not be positive. -/
theorem signed_deficit_payment (p0 pm pp l0 lm lp T L U c q R A : ℝ)
    (h0 : l0 ≤ p0)
    (hT : L ≤ T) (hU : T ≤ U)
    (he : (pm-lm)+(pp-lp) ≤ U-L)
    (hc : 0 ≤ c) (hR : 0 ≤ R) (hq : q ≤ R) (hcR : c*R ≤ 1)
    (hA : A ≤ c*L) (hA' : c*L ≤ A+1)
    (hcheck : A*q+R+2*(U-L) ≤ 2*l0-lm-lp) :
    c*q*T ≤ 2*p0-pm-pp := by
  have hD : 0 ≤ T-L := sub_nonneg.mpr hT
  have hE : 0 ≤ U-L := sub_nonneg.mpr (hT.trans hU)
  have hq1 : c*q ≤ 1 := (mul_le_mul_of_nonneg_left hq hc).trans hcR
  have hmass : c*q*(T-L) ≤ U-L := by
    calc
      _ ≤ 1*(T-L) := mul_le_mul_of_nonneg_right hq1 hD
      _ ≤ _ := by linarith
  have hround : (c*L-A)*q ≤ R := by
    calc
      _ ≤ (c*L-A)*R := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hA)
      _ ≤ 1*R := mul_le_mul_of_nonneg_right (by linarith only [hA']) hR
      _ = _ := one_mul _
  nlinarith only [hmass,hround,hcheck,h0,he]

end

/-! Executable packed replay candidate. The two active companion digit
soundness and actual source-array invariants must still be verified.
All arithmetic is nonnegative integer except the signed final guard. -/

def precision : ℕ := 96
def width : ℕ := 256
def scale : ℕ := 2^precision
def radix : ℕ := 2^width
def guard : ℕ := radix/2

def sh (x j : ℕ) : ℕ := x <<< (width*j)
def rep (x n : ℕ) : ℕ := ((radix^n-1)/(radix-1))*x
def floorPack (D x : ℕ) : ℕ :=
  (x >>> precision) &&& rep (2^(width-precision)-1) (D+1)
def mulPack (D x y : ℕ) : ℕ := floorPack D (x*y)
def packMass (x : ℕ) : ℕ := x%(radix-1)
def ceilDiv (x y : ℕ) : ℕ := (x+y-1)/y
def bernPack (n q stride : ℕ) : ℕ :=
  scale*q/(n+q)+sh (scale*n/(n+q)) stride

def jumpPack (D n q stride t : ℕ) : ℕ :=
  (List.range t).foldl (fun a i =>
    let w := 2^(i+1)
    mulPack D a (bernPack (n^w) (q^w) (stride*w))) scale

/-- depth bounds the recursive child table; all rows within a level
are streamed once. Upper masses use only the two simple scalar factors. -/
def rows (D : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Array (ℕ × ℕ)
  | 0, _, _, _, _ => #[(scale,scale)]
  | d+1, M, n, q, stride =>
    let sub := rows D d (M/2) (n*n) (q*q) (2*stride)
    let js := ((List.range (d+1)).map (fun t => jumpPack D n q stride (t+1))).toArray
    let bit := bernPack n q stride
    let pair := mulPack D bit bit
    let a := scale*q*q/((n+q)^2)
    let au := ceilDiv (scale*q*q) ((n+q)^2)
    let b := scale*q*q/(n*n+q*q)
    let bu := ceilDiv (scale*q*q) (n*n+q*q)
    ((List.range M).foldl (fun (st : ℕ × Array (ℕ × ℕ)) i =>
      let m := i+1
      let bin := mulPack D st.1 pair
      let prev := st.2[i]?.getD (0,0)
      let child := sub[m/2]?.getD (0,0)
      let jump := js[padicValNat 2 m]?.getD 0
      let b0 := if m%2=0 then scale else b
      let b1 := if m%2=0 then scale else bu
      let p := mulPack D (mulPack D prev.1 jump) a +
        mulPack D (mulPack D bin child.1) b0
      let u := ceilDiv (au*prev.2) scale + ceilDiv (b1*child.2) scale
      (bin,st.2.push (p,u))) (scale,#[(scale,scale)])).2

def degree9 (M : ℕ) : ℕ :=
  (List.range 9).foldl (fun s i => s+2*(M/2^i)*2^i) 0

def moments (D : ℕ) : ℕ × ℕ × ℕ :=
  if D = 0 then (0,0,0) else
    let h := D/2
    let (g,s,t) := moments h
    let g' := g+sh g h
    let s' := s+sh (s+h*g) h
    let t' := t+sh (t+2*h*s+h*h*g) h
    if D%2 = 0 then (g',s',t') else
      let i := 2*h
      let v := sh 1 i
      (g'+v,s'+i*v,t'+i*i*v)
termination_by D
decreasing_by omega

def guardCheck (D p u xi R B : ℕ) : Bool :=
  let L := packMass p
  let E := u-L
  let A : ℕ := B*L/(2^60 : ℕ)
  let (g,s,t) := moments (D+3)
  let gg := guard*g
  let c : ℤ := (xi:ℤ)+1
  let d2 : ℤ := (t:ℤ)-2*c*s+c*c*g
  let v : ℤ := (gg:ℤ)-((radix:ℤ)-1)^2*p-(2*(E:ℤ)+R)*g-
    (A:ℤ)*((R:ℤ)*g-d2)
  decide (L≤u ∧ B*R≤2^60 ∧ xi≤D ∧
    4*L+2*E+R+A*(R+(D+2)^2)<guard ∧ 0≤v) &&
      ((v.toNat &&& gg) == gg)

def prefixChecks (M n R B : ℕ) (modes : List ℕ) : Bool :=
  let D := degree9 M
  let table := rows D 9 M n 4096 1
  ((List.range 33).foldl (fun (st : ℕ × Bool) i =>
    let a := M-i
    let row := table[a]?.getD (0,0)
    let p := mulPack D row.1 st.1
    let check := guardCheck D p row.2 (modes.getD (32-i) 0) R B
    let next := mulPack D st.1 (jumpPack D n 4096 1 (padicValNat 2 a+1))
    (next,st.2 && check)) (scale,true)).2

#print axioms scaledRow_step
#print axioms scaledMass_step
#print axioms scaledPrefix_mass
#print axioms scaledPrefix_henv
#print axioms signed_deficit_payment

end Swarm.BBFM7.CentralReferenceReplay
