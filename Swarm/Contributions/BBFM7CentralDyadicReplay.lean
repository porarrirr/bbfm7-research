import Swarm.Contributions.BBFM7CentralCachedSource
import Swarm.Contributions.BBFM7CentralConcreteBand

/-!
Absolute dyadic power floors with a common final scaling. Unlike the
homogeneous reference evaluator, the arithmetic never constructs q^D
at every point. Unlike floating mantissa alignment, the error invariant
is additive, with a single checked scale guard. The final signed check
is streamed over the exact source-linked digit list.
-/

open Finset BinaryResearch
open Swarm.BBFM7.CentralExactCertificate
open Swarm.BBFM7.PackedCentralSource
open Swarm.BBFM7.CentralCachedSource
open Swarm.BBFM7.CentralSourceEnvelope
open Swarm.BBFM7.CentralConcreteAssembly
open Swarm.BBFM7.CentralConcreteBand
open Swarm.BBFM7.CentralWitnessData
open scoped BigOperators

namespace Swarm.BBFM7.CentralDyadicReplay

def precision : ℕ := 2^2304

def powFloor (n H : ℕ) : ℕ → ℕ
  | 0 => H
  | j+1 => powFloor n H j * n / 4096

lemma powFloor_start (n H j : ℕ) :
    powFloor n (H*n/4096) j = powFloor n H (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [powFloor, ih]

lemma div_bounds (x q : ℕ) (hq : 0 < q) :
    ((x/q : ℕ) : ℝ) ≤ (x:ℝ)/(q:ℝ) ∧
      (x:ℝ)/(q:ℝ) ≤ ((x/q : ℕ):ℝ)+1 := by
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have he : (q:ℝ)*((x/q:ℕ):ℝ)+((x%q:ℕ):ℝ) = (x:ℝ) := by
    exact_mod_cast Nat.div_add_mod x q
  have hm : ((x%q:ℕ):ℝ) < (q:ℝ) := by exact_mod_cast Nat.mod_lt x hq
  have hn : 0 ≤ ((x%q:ℕ):ℝ) := by positivity
  constructor
  · apply (le_div_iff₀ hqR).2
    nlinarith only [he, hn]
  · apply (div_le_iff₀ hqR).2
    nlinarith only [he, hm]

/-- A floor at each power step loses at most one absolute unit. No relative
error or exponent alignment argument is needed. -/
theorem powFloor_bounds (n H j : ℕ) (hn : n ≤ 4096) :
    (powFloor n H j : ℝ) ≤ (H:ℝ)*((n:ℝ)/4096)^j ∧
    (H:ℝ)*((n:ℝ)/4096)^j ≤ (powFloor n H j:ℝ)+(j:ℝ) := by
  let y : ℝ := (n:ℝ)/4096
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy1 : y ≤ 1 := by
    dsimp [y]
    have hnR : (n:ℝ) ≤ 4096 := by exact_mod_cast hn
    linarith
  change (powFloor n H j:ℝ) ≤ (H:ℝ)*y^j ∧
    (H:ℝ)*y^j ≤ (powFloor n H j:ℝ)+(j:ℝ)
  induction j with
  | zero => simp [powFloor]
  | succ j ih =>
    have hf := div_bounds (powFloor n H j*n) 4096 (by decide)
    have he : ((powFloor n H j*n:ℕ):ℝ)/4096 =
        (powFloor n H j:ℝ)*y := by
      push_cast
      dsimp [y]
      ring
    have hl := mul_le_mul_of_nonneg_right ih.1 hy0
    have hu := mul_le_mul_of_nonneg_right ih.2 hy0
    have hj : (j:ℝ)*y ≤ (j:ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hy1 (show 0 ≤ (j:ℝ) by positivity)
    rw [powFloor, pow_succ, Nat.cast_succ]
    constructor <;> nlinarith only [hf.1, hf.2, hl, hu, hj, he]

/-- The single integer guard C*D ≤ S pays all of the power error, while
the final division pays one further unit. -/
theorem scaled_floor_bounds (c n H j S C D : ℕ)
    (hn : n ≤ 4096) (hS : 0 < S) (hc : c ≤ C) (hj : j ≤ D)
    (hguard : C*D ≤ S) :
    ((c*powFloor n H j/S:ℕ):ℝ) ≤
      (c:ℝ)*(H:ℝ)*((n:ℝ)/4096)^j/(S:ℝ) ∧
    (c:ℝ)*(H:ℝ)*((n:ℝ)/4096)^j/(S:ℝ) ≤
      ((c*powFloor n H j/S:ℕ):ℝ)+2 := by
  have hSR : 0 < (S:ℝ) := by exact_mod_cast hS
  have hcR : 0 ≤ (c:ℝ) := by positivity
  have hpow := powFloor_bounds n H j hn
  have hlow := mul_le_mul_of_nonneg_left hpow.1 hcR
  have hhigh := mul_le_mul_of_nonneg_left hpow.2 hcR
  have hpay : (c:ℝ)*(j:ℝ) ≤ (S:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul hc hj).trans hguard
  have hdiv := div_bounds (c*powFloor n H j) S hS
  push_cast at hdiv
  constructor
  · exact hdiv.1.trans (div_le_div_of_nonneg_right
      (show (c:ℝ)*(powFloor n H j:ℝ) ≤
        (c:ℝ)*(H:ℝ)*((n:ℝ)/4096)^j by nlinarith only [hlow]) hSR.le)
  · have hb : (c:ℝ)*(H:ℝ)*((n:ℝ)/4096)^j ≤
        (c:ℝ)*(powFloor n H j:ℝ)+(S:ℝ) := by nlinarith only [hhigh,hpay]
    have ht := div_le_div_of_nonneg_right hb hSR.le
    rw [add_div, div_self hSR.ne'] at ht
    linarith only [ht,hdiv.2]

/-- The unnormalized weight products are computed in one forward pass.
The powers are never recomputed from the start for a new coordinate. -/
def rawWeights (n p : ℕ) : List ℕ → List ℕ
  | [] => []
  | c::cs => c*p :: rawWeights n (p*n/4096) cs

lemma raw_length (n p : ℕ) (cs : List ℕ) :
    (rawWeights n p cs).length = cs.length := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => simp [rawWeights,ih]

theorem raw_get (n p : ℕ) (cs : List ℕ) (k : ℕ) (hk : k < cs.length) :
    (rawWeights n p cs).getD k 0 = cs.getD k 0 * powFloor n p k := by
  induction cs generalizing p k with
  | nil => simp at hk
  | cons c cs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (rawWeights n (p*n/4096) cs).getD k 0 =
        cs.getD k 0 * powFloor n p (k+1)
      rw [ih _ _ (by simpa using hk), powFloor_start]

lemma map_div_get (xs : List ℕ) (S k : ℕ) (hk : k < xs.length) :
    (xs.map (fun x => x/S)).getD k 0 = xs.getD k 0/S := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (by simpa using hk)

lemma getD_out (xs : List ℕ) (i : ℕ) (hi : xs.length ≤ i) :
    xs.getD i 0 = 0 := by
  induction xs generalizing i with
  | nil => simp [List.getD]
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ i => exact ih i (by simpa using hi)

lemma sum_getD (xs : List ℕ) :
    (∑ i ∈ Finset.range xs.length, xs.getD i 0) = xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    change (∑ i ∈ Finset.range xs.length, xs.getD i 0) + x = x + xs.sum
    rw [ih, Nat.add_comm]

def signedAt (rs : List ℕ) (D : ℕ) (j : ℤ) : ℤ :=
  if 0 ≤ j ∧ j ≤ (D:ℤ) then (rs.getD j.toNat 0:ℤ) else 0

lemma signed_nat (rs : List ℕ) (D i : ℕ) (hLen : rs.length = D+1) :
    (rs.getD i 0:ℤ) = signedAt rs D (i:ℤ) := by
  by_cases hi : i ≤ D
  · have hi' : (i:ℤ) ≤ (D:ℤ) := by exact_mod_cast hi
    simp [signedAt,hi']
  · have hcond : ¬ (0 ≤ (i:ℤ) ∧ (i:ℤ) ≤ (D:ℤ)) := by omega
    have hz : (rs.getD i 0 : ℤ) = 0 := by
      rw [getD_out rs i (by omega)]
      rfl
    unfold signedAt
    rw [ite_eq_right hcond]
    exact hz

def signedTarget (R U B R2 xi j : ℤ) : ℤ :=
  let H := B*(R2-(j-xi)^2)
  if 0 ≤ H then H*U else H*R

/-- Streaming signed checks. The three adjacent entries are carried as
a moving window, not looked up in a list for every comparison. -/
def scan (R U B R2 xi : ℤ) : ℤ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | j, p, c, n::ns =>
    decide (signedTarget R U B R2 xi j ≤
      (2^60:ℤ)*(2*(c:ℤ)-(p:ℤ)-(n:ℤ)-4)) &&
    scan R U B R2 xi (j+1) c n ns

theorem scan_get (R U B R2 xi j : ℤ) (p c : ℕ) (xs : List ℕ)
    (h : scan R U B R2 xi j p c xs = true) (i : ℕ) (hi : i < xs.length) :
    signedTarget R U B R2 xi (j+(i:ℤ)) ≤
      (2^60:ℤ)*(2*((c::xs).getD i 0:ℤ)-
        ((p::c::xs).getD i 0:ℤ)-(xs.getD i 0:ℤ)-4) := by
  induction xs generalizing j p c i with
  | nil => simp at hi
  | cons n ns ih =>
    have hh : decide (signedTarget R U B R2 xi j ≤
        (2^60:ℤ)*(2*(c:ℤ)-(p:ℤ)-(n:ℤ)-4)) = true ∧
        scan R U B R2 xi (j+1) c n ns = true := by
      exact Bool.and_eq_true_iff.mp h
    cases i with
    | zero =>
      simpa [List.getD] using (of_decide_eq_true hh.1)
    | succ i =>
      have h' := ih (j+1) c n hh.2 i (by simpa using hi)
      change signedTarget R U B R2 xi (j+((i+1:ℕ):ℤ)) ≤
        (2^60:ℤ)*(2*((n::ns).getD i 0:ℤ)-
          ((c::n::ns).getD i 0:ℤ)-(ns.getD i 0:ℤ)-4)
      rw [show j+((i+1:ℕ):ℤ)=(j+1)+(i:ℤ) by push_cast; ring]
      exact h'

lemma getD_append_zeros (rs : List ℕ) (i : ℕ) :
    (rs++([0,0] : List ℕ)).getD i 0 = rs.getD i 0 := by
  induction rs generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i => rfl
  | cons x rs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

lemma pad_right (rs : List ℕ) (D i : ℕ) (hLen : rs.length = D+1) :
    ((rs++([0,0] : List ℕ)).getD i 0:ℤ) = signedAt rs D (i:ℤ) := by
  rw [getD_append_zeros, signed_nat rs D i hLen]

lemma pad_middle (rs : List ℕ) (D i : ℕ) (hLen : rs.length = D+1) :
    ((0::(rs++([0,0] : List ℕ))).getD i 0:ℤ) = signedAt rs D ((i:ℤ)-1) := by
  cases i with
  | zero => norm_num [List.getD,signedAt]
  | succ i =>
    change ((rs++([0,0] : List ℕ)).getD i 0:ℤ) = _
    rw [pad_right rs D i hLen, show ((i+1:ℕ):ℤ)-1=(i:ℤ) by omega]

lemma pad_left (rs : List ℕ) (D i : ℕ) (hLen : rs.length = D+1) :
    ((0::0::(rs++([0,0] : List ℕ))).getD i 0:ℤ) = signedAt rs D ((i:ℤ)-2) := by
  cases i with
  | zero => simp [List.getD,signedAt]
  | succ i =>
    change ((0::(rs++([0,0] : List ℕ))).getD i 0:ℤ) = _
    rw [pad_middle rs D i hLen,
      show ((i+1:ℕ):ℤ)-2=(i:ℤ)-1 by omega]

theorem scan_window (rs : List ℕ) (D : ℕ) (R U B R2 xi : ℤ)
    (hLen : rs.length = D+1)
    (h : scan R U B R2 xi (-1) 0 0 (rs++([0,0] : List ℕ)) = true)
    (i : ℕ) (hi : i ∈ Finset.range (D+3)) :
    signedTarget R U B R2 xi ((i:ℤ)-1) ≤
      (2^60:ℤ)*(2*signedAt rs D ((i:ℤ)-1)-
        signedAt rs D ((i:ℤ)-2)-signedAt rs D (i:ℤ)-4) := by
  have hi' : i < (rs++([0,0] : List ℕ)).length := by
    simp [hLen]
    exact Finset.mem_range.mp hi
  have hh := scan_get R U B R2 xi (-1) 0 0 _ h i hi'
  rw [pad_left rs D i hLen, pad_middle rs D i hLen, pad_right rs D i hLen] at hh
  rw [show (-1:ℤ)+(i:ℤ)=(i:ℤ)-1 by ring] at hh
  exact hh

/-- Positive and negative curvature targets use opposite mass endpoints.
The two neighbor upper errors cost exactly four scaled integer units. -/
theorem signed_point (R U H r0 r1 r2 : ℤ) (T a0 a1 a2 : ℝ)
    (hlo : (R:ℝ) ≤ T) (hhi : T ≤ (U:ℝ))
    (hc : (r0:ℝ) ≤ a0) (hp : a1 ≤ (r1:ℝ)+2)
    (hn : a2 ≤ (r2:ℝ)+2)
    (hcheck : (if 0 ≤ H then H*U else H*R) ≤
      (2^60:ℤ)*(2*r0-r1-r2-4)) :
    (H:ℝ)*T ≤ (2:ℝ)^60*(2*a0-a1-a2) := by
  have hd : (2:ℝ)*(r0:ℝ)-(r1:ℝ)-(r2:ℝ)-4 ≤ 2*a0-a1-a2 := by
    linarith only [hc,hp,hn]
  have hscale : 0 ≤ (2:ℝ)^60 := by positivity
  have hs := mul_le_mul_of_nonneg_left hd hscale
  split_ifs at hcheck with h
  · have hR : 0 ≤ (H:ℝ) := by exact_mod_cast h
    have hh := mul_le_mul_of_nonneg_left hhi hR
    have hi : (H:ℝ)*(U:ℝ) ≤
        (2:ℝ)^60*(2*(r0:ℝ)-(r1:ℝ)-(r2:ℝ)-4) := by exact_mod_cast hcheck
    exact hh.trans (hi.trans hs)
  · have hR : (H:ℝ) ≤ 0 := by exact_mod_cast (show H ≤ 0 by omega)
    have hh := mul_le_mul_of_nonpos_left hlo hR
    have hi : (H:ℝ)*(R:ℝ) ≤
        (2:ℝ)^60*(2*(r0:ℝ)-(r1:ℝ)-(r2:ℝ)-4) := by exact_mod_cast hcheck
    exact hh.trans (hi.trans hs)

lemma list_sum_cast_map (rs : List ℕ) :
    (List.map (Int.cast : ℤ → ℝ) (List.map (Nat.cast : ℕ → ℤ) rs)).sum =
      (List.map (Nat.cast : ℕ → ℝ) rs).sum := by
  induction rs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    congr 1

lemma list_sum_nat_cast (rs : List ℕ) :
    (rs.sum:ℝ) = (rs.map (Nat.cast : ℕ → ℝ)).sum := by
  induction rs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons, Nat.cast_add]
    congr 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
set_option exponentiation.threshold 4096 in
/-- A check using a list of rounded source weights implies the original
exact source integer certificate. The common positive scale cancels. -/
theorem reference_of_scan (a d n B R2 xi S : ℕ) (rs : List ℕ)
    (ha : a+d ≤ 511) (hn : n ≤ 4096) (hB : 0 < B)
    (hxi : xi ≤ prefixDegree a d)
    (hS : 0 < S) (hguard : radix*prefixDegree a d ≤ S)
    (hLen : rs.length = prefixDegree a d+1)
    (hr : ∀ k ≤ prefixDegree a d, rs.getD k 0 =
      packedCoeff a d k * powFloor n precision k / S)
    (hR : 0 < rs.sum)
    (hscan : scan (rs.sum:ℤ) ((rs.sum+2*(prefixDegree a d+1):ℕ):ℤ)
      (B:ℤ) (R2:ℤ) (xi:ℤ) (-1) 0 0 (rs++([0,0] : List ℕ)) = true) :
    referenceCheck a d n B R2 xi = true := by
  let D := prefixDegree a d
  let w := tiltWeight (packedCoeff a d) D n 4096
  let r := signedAt rs D
  let F : ℝ := (precision:ℝ)/((4096:ℝ)^D*(S:ℝ))
  have hSR : 0 < (S:ℝ) := by exact_mod_cast hS
  have hprec : 0 < (precision:ℝ) := by
    change 0 < ((2^2304:ℕ):ℝ)
    exact_mod_cast pow_pos (by decide : 0 < 2) 2304
  have hF : 0 < F := by
    dsimp [F]
    exact div_pos hprec (mul_pos (pow_pos (by norm_num : 0 < (4096:ℝ)) _) hSR)
  have hpoint (j : ℤ) : (r j:ℝ) ≤ F*(w j:ℝ) ∧ F*(w j:ℝ) ≤ (r j:ℝ)+2 := by
    by_cases hj : 0 ≤ j ∧ j ≤ (D:ℤ)
    · have hjD : j.toNat ≤ D := by omega
      have hc : packedCoeff a d j.toNat ≤ radix := by
        unfold packedCoeff
        have hb : 0 < packedBase a d := by unfold packedBase; omega
        have hbase : packedBase a d ≤ radix := by
          unfold packedBase
          exact prefix_radix_bound a d ha
        exact (Nat.mod_lt _ hb).le.trans hbase
      have hh := scaled_floor_bounds (packedCoeff a d j.toNat) n precision j.toNat
        S radix D hn hS hc hjD hguard
      have hw := tiltWeight_at (packedCoeff a d) D n 4096 j.toNat hjD (by decide)
      rw [Int.toNat_of_nonneg hj.1] at hw
      have he : F*(w j:ℝ) =
          (packedCoeff a d j.toNat:ℝ)*(precision:ℝ)*
            ((n:ℝ)/4096)^j.toNat/(S:ℝ) := by
        change F*(tiltWeight (packedCoeff a d) D n 4096 j:ℝ) = _
        rw [hw]
        dsimp [F]
        field_simp [hSR.ne', show (4096:ℝ)^D ≠ 0 by positivity]
      rw [he]
      have hrjR : (r j:ℝ) = (packedCoeff a d j.toNat * powFloor n precision j.toNat / S : ℕ) := by
        dsimp [r,signedAt]
        rw [ite_eq_left hj]
        simpa using congrArg (fun x : ℕ => (x:ℝ)) (hr j.toNat hjD)
      rw [hrjR]
      exact hh
    · have hw : w j = 0 := tiltWeight_zero _ _ _ _ _ (by omega)
      simp [r,signedAt,hj,hw]
  have hsR : (∑ i ∈ Finset.range (D+1), (r (i:ℤ):ℝ)) = (rs.sum:ℝ) := by
    have h := sum_getD rs
    rw [hLen] at h
    rw [← h]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    exact_mod_cast (signed_nat rs D i hLen).symm
  have hsW : (∑ i ∈ Finset.range (D+1), F*(w (i:ℤ):ℝ)) = F*(mass D w:ℝ) := by
    unfold mass
    push_cast
    rw [Finset.mul_sum]
  have hl := Finset.sum_le_sum (s := Finset.range (D+1))
    (fun i _ => (hpoint (i:ℤ)).1)
  have hu := Finset.sum_le_sum (s := Finset.range (D+1))
    (fun i _ => (hpoint (i:ℤ)).2)
  rw [hsR,hsW] at hl
  rw [hsW,Finset.sum_add_distrib,hsR] at hu
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] at hu
  have hu' : F*(mass D w:ℝ) ≤ (rs.sum:ℝ)+2*(D+1) := by
    linarith only [hu]
  have hcast : ((rs.sum+2*(D+1):ℕ):ℝ) = (rs.sum:ℝ)+2*(D+1) := by
    push_cast
    ring
  have hhi : F*(mass D w:ℝ) ≤ ((rs.sum+2*(D+1):ℕ):ℝ) := by
    rw [hcast]
    exact hu'
  have hmass : 0 < mass D w := by
    have hpos : (0:ℝ) < (rs.sum:ℝ) := by exact_mod_cast hR
    have hp := hpos.trans_le hl
    have hm : 0 < (mass D w:ℝ) := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hF.le hn)) hp
    exact_mod_cast hm
  have hc : WeightCheck D w (2^60) (B:ℤ) (R2:ℤ) (xi:ℤ) := by
    refine ⟨by positivity,by exact_mod_cast hB,hmass,by positivity,
      by exact_mod_cast hxi,?_⟩
    intro i hi
    let j : ℤ := (i:ℤ)-1
    have hscan' := scan_window rs D (rs.sum:ℤ) ((rs.sum+2*(D+1):ℕ):ℤ)
      B R2 xi hLen hscan i hi
    have he1 : j-1=(i:ℤ)-2 := by dsimp [j]; ring
    have he2 : j+1=(i:ℤ) := by dsimp [j]; ring
    have hcheck : (if 0 ≤ (B:ℤ)*((R2:ℤ)-(j-(xi:ℤ))^2)
        then (B:ℤ)*((R2:ℤ)-(j-(xi:ℤ))^2)*((rs.sum+2*(D+1):ℕ):ℤ)
        else (B:ℤ)*((R2:ℤ)-(j-(xi:ℤ))^2)*(rs.sum:ℤ)) ≤
        (2^60:ℤ)*(2*r j-r (j-1)-r (j+1)-4) := by
      rw [he1,he2]
      exact hscan'
    have hp := signed_point (rs.sum:ℤ) ((rs.sum+2*(D+1):ℕ):ℤ)
      ((B:ℤ)*((R2:ℤ)-(j-(xi:ℤ))^2)) (r j) (r (j-1)) (r (j+1))
      (F*(mass D w:ℝ)) (F*(w j:ℝ)) (F*(w (j-1):ℝ)) (F*(w (j+1):ℝ))
      (by
        push_cast
        rw [list_sum_cast_map rs, ← list_sum_nat_cast rs]
        exact hl)
      (by
        push_cast
        rw [list_sum_cast_map rs, ← list_sum_nat_cast rs]
        exact hu')
      (hpoint j).1 (hpoint (j-1)).2 (hpoint (j+1)).2 hcheck
    push_cast at hp
    have hreal : (B:ℝ)*((R2:ℝ)-((j:ℝ)-(xi:ℝ))^2)*(mass D w:ℝ) ≤
        (2:ℝ)^60*(2*(w j:ℝ)-(w (j-1):ℝ)-(w (j+1):ℝ)) := by
      apply (mul_le_mul_iff_of_pos_left hF).mp
      calc
        F * ((B:ℝ) * ((R2:ℝ) - ((j:ℝ) - (xi:ℝ)) ^ 2) * (mass D w:ℝ)) =
          (B:ℝ) * ((R2:ℝ) - ((j:ℝ) - (xi:ℝ)) ^ 2) * (F * (mass D w:ℝ)) := by ring
        _ ≤ (2:ℝ) ^ 60 * (2 * (F * (w j:ℝ)) - F * (w (j - 1):ℝ) - F * (w (j + 1):ℝ)) := hp
        _ = F * ((2:ℝ) ^ 60 * (2 * (w j:ℝ) - (w (j - 1):ℝ) - (w (j + 1):ℝ))) := by ring
    change (B:ℤ)*((R2:ℤ)-(j-(xi:ℤ))^2)*mass D w ≤
      (2^60:ℤ)*delta w j
    unfold delta
    exact_mod_cast hreal
  change decide (WeightCheck D w (2^60) (B:ℤ) (R2:ℤ) (xi:ℤ)) = true
  exact decide_eq_true hc

/-- One common dyadic divisor selected from the raw integer mass. The
guard is checked, so correctness does not require a log2 theorem. -/
def commonScale (raw : List ℕ) : ℕ := 2^(Nat.log2 raw.sum-99)

def checkDigits (D n B R2 xi : ℕ) (cs : List ℕ) : Bool :=
  let raw := rawWeights n precision cs
  let S := commonScale raw
  let rs := raw.map (fun x => x/S)
  let R := rs.sum
  decide (n ≤ 4096 ∧ 0 < B ∧ xi ≤ D ∧ radix*D ≤ S ∧ 0 < R) &&
    scan (R:ℤ) ((R+2*(D+1):ℕ):ℤ) B R2 xi (-1) 0 0 (rs++([0,0] : List ℕ))

theorem check_source_sound (M d n B R2 xi : ℕ)
    (hM : M ≤ 511) (hd : d ≤ M)
    (h : checkDigits (prefixDegree (M-d) d) n B R2 xi (sourceDigits M d) = true) :
    referenceCheck (M-d) d n B R2 xi = true := by
  let D := prefixDegree (M-d) d
  let cs := sourceDigits M d
  let raw := rawWeights n precision cs
  let S := commonScale raw
  let rs := raw.map (fun x => x/S)
  let R := rs.sum
  have h' : decide (n ≤ 4096 ∧ 0 < B ∧ xi ≤ D ∧ radix*D ≤ S ∧ 0 < R) = true ∧
      scan (R:ℤ) ((R+2*(D+1):ℕ):ℤ) B R2 xi (-1) 0 0 (rs++([0,0] : List ℕ)) = true :=
    Bool.and_eq_true_iff.mp h
  obtain ⟨hn,hB,hxi,hguard,hR⟩ := of_decide_eq_true h'.1
  have hS : 0 < S := by dsimp [S,commonScale]; positivity
  have hcs : cs.length = D+1 := sourceDigits_length M d
  have hraw : raw.length = D+1 := by rw [raw_length,hcs]
  have hrs : rs.length = D+1 := by simp [rs,hraw]
  apply reference_of_scan (M-d) d n B R2 xi S rs (by omega)
    hn hB hxi hS hguard hrs _ hR h'.2
  intro k hk
  have hkraw : k < raw.length := by omega
  have hkcs : k < cs.length := by omega
  change (raw.map (fun x => x/S)).getD k 0 = _
  rw [map_div_get _ _ _ hkraw, raw_get _ _ _ _ hkcs,
    sourceDigits_packedCoeff M d k hM hd hk]

/-- Share the exact packed table across all thirty-three prefixes of a
coarse row, and share the digit lists across its accepted tilts. -/
def rowSources (M : ℕ) : List (List ℕ) :=
  let t := table 9 M radix
  List.ofFn (fun i : Fin 33 =>
    let d := 32-i.val
    let a := M-d
    balancedDigits radix (prefixDegree a d+1)
      (extendPacked a radix d (t.getD (M-a) 0)))

lemma rowSources_get (M : ℕ) (i : Fin 33) :
    (rowSources M).getD i.val [] = sourceDigits M (32-i.val) := by
  unfold rowSources
  change ((List.ofFn (fun i : Fin 33 =>
      balancedDigits radix (prefixDegree (M-(32-i.val)) (32-i.val)+1)
        (extendPacked (M-(32-i.val)) radix (32-i.val)
          ((table 9 M radix).getD (M-(M-(32-i.val))) 0))))[i.val]?.getD []) =
    sourceDigits M (32-i.val)
  rw [List.getElem?_ofFn]
  simp [sourceDigits,cachedPrefix,i.isLt]

def fastRow (M : ℕ) (xs : List Witness) : Bool :=
  let cs := rowSources M
  decide (∀ i : Fin xs.length, ∀ j : Fin 33,
    let w := atWitness xs i.val
    checkDigits (prefixDegree (M-(32-j.val)) (32-j.val)) w.n w.B w.R2
      (w.modeAt j.val) (cs.getD j.val []) = true)

theorem fastRow_sound (M : ℕ) (xs : List Witness)
    (hlo : 256 ≤ M) (hhi : M ≤ 511) (h : fastRow M xs = true) :
    replayCheck M xs = true := by
  have hh : ∀ i : Fin xs.length, ∀ j : Fin 33,
      let w := atWitness xs i.val
      checkDigits (prefixDegree (M-(32-j.val)) (32-j.val)) w.n w.B w.R2
        (w.modeAt j.val) ((rowSources M).getD j.val []) = true :=
    of_decide_eq_true h
  unfold replayCheck
  apply decide_eq_true
  intro i j
  have hj := hh i j
  dsimp only at hj
  rw [rowSources_get M j] at hj
  exact check_source_sound M (32-j.val) _ _ _ _ hhi (by omega) hj

def fastFullReplay : Bool :=
  (List.range 256).all (fun i => fastRow (256+i) (concreteRow (256+i)))

/-- Direct connection to the existing terminal finite premise. No
unverified external array or rounding accuracy is an argument. -/
theorem fastFullReplay_sound (h : fastFullReplay = true) : fullReplay = true := by
  unfold fullReplay
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  exact fastRow_sound _ _ (by omega) (by omega) (List.all_eq_true.mp h i hi)

#print axioms powFloor_bounds
#print axioms scaled_floor_bounds
#print axioms scan_window
#print axioms reference_of_scan
#print axioms check_source_sound
#print axioms fastFullReplay_sound

end Swarm.BBFM7.CentralDyadicReplay
