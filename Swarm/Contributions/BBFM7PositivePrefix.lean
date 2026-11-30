import Swarm.Contributions.BBFM7LinearCore
import BBFM.Binary.GeometricCentral

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7.LinearBand
noncomputable section

/-- Strict version of antisymmetric_progression_nonneg. A progression
    of length at most the half-width retains a whole unit of lower slope. -/
theorem strict_progression (delta : ℤ → ℤ) (C K : ℤ) (q : ℕ)
    (hanti : ∀ z, delta (2*C-z) = -delta z)
    (hpos : ∀ z, z ≤ C → 0 ≤ delta z)
    (hstrict : ∀ z, 0 ≤ z → z < C → 1 ≤ delta z)
    (hq : 1 ≤ q) (hqc : (q:ℤ) ≤ C)
    (hK0 : 0 ≤ K) (hK : K < C+q-1) :
    1 ≤ ∑ i ∈ range q, delta (K-2*i) := by
  by_cases hk : K < C
  · have hterm : 1 ≤ delta (K-2*(0:ℕ)) := by
      simpa using hstrict K hK0 hk
    have hsum := single_le_sum (f := fun i : ℕ => delta (K-2*i))
      (fun i _ => hpos _ (by omega)) (mem_range.mpr (by omega : 0 < q))
    exact hterm.trans hsum
  · let T := (K-C).toNat
    have hT : (T:ℤ) = K-C := by dsimp [T]; omega
    have hTq : T+1 < q := by omega
    have hzero : (∑ i ∈ range (T+1), delta (K-2*i)) = 0 := by
      have href := sum_range_reflect (fun i : ℕ => delta (K-2*i)) (T+1)
      have hneg : (∑ i ∈ range (T+1),
          delta (K-2*((T+1-1-i : ℕ):ℤ))) =
          -(∑ i ∈ range (T+1), delta (K-2*i)) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro i hi
        have hiT : i ≤ T := by have := mem_range.mp hi; omega
        have he : K-2*((T+1-1-i : ℕ):ℤ) = 2*C-(K-2*i) := by
          simp only [Nat.add_sub_cancel, Nat.cast_sub hiT]
          omega
        rw [he,hanti]
      linarith only [href,hneg]
    rw [← sum_range_add_sum_Ico (fun i : ℕ => delta (K-2*i)) hTq.le,
      hzero,zero_add]
    have hterm : 1 ≤ delta (K-2*((T+1:ℕ):ℤ)) := by
      apply hstrict <;> omega
    have hsum := single_le_sum (f := fun i : ℕ => delta (K-2*i))
      (fun i hi => hpos _ (by have := mem_Ico.mp hi; omega))
      (mem_Ico.mpr ⟨le_rfl,hTq⟩)
    exact hterm.trans hsum

lemma firstDifference_evenGeom (P : ℤ[X]) (q : ℕ) (k : ℤ) :
    firstDifference (P*evenGeometric q) k =
      ∑ i ∈ range q, firstDifference P (k-2*i) := by
  unfold firstDifference
  rw [intCoeff_mul_evenGeometric,intCoeff_mul_evenGeometric,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [show k-1-2*(i:ℤ)=k-2*i-1 by ring]

/-- Strict lower differences survive any individual jump no wider than
    the input half-width. The bound is absolute, not a relative estimate. -/
theorem strict_odd_jump (P : ℤ[X]) (r q : ℕ) (hr : 0 < r)
    (hq : 1 ≤ q) (hqr : q ≤ r) (hs : HasShape P (2*r-1))
    (hstrict : ∀ k : ℤ, 0 ≤ k → k < r → 1 ≤ firstDifference P k)
    (k : ℤ) (hk0 : 0 ≤ k) (hk : k < (r:ℤ)+q-1) :
    1 ≤ firstDifference (P*evenGeometric q) k := by
  rw [firstDifference_evenGeom]
  apply strict_progression (firstDifference P) (r:ℤ) k q
    (hq := hq) (hqc := by omega) (hK0 := hk0) (hK := hk)
  · intro z
    have hh := firstDifference_reflect P (2*r-1) hs z
    rw [show ((2*r-1:ℕ):ℤ)-z+1=2*(r:ℤ)-z by omega] at hh
    exact hh
  · exact firstDifference_lower_nonneg P r hr hs
  · exact hstrict

/-- All remaining jumps can be included without decreasing the minimum
    strict slope; the half-width only grows. -/
theorem strict_odd_jumps (P : ℤ[X]) (r : ℕ) (hr : 0 < r)
    (hs : HasShape P (2*r-1))
    (hstrict : ∀ k : ℤ, 0 ≤ k → k < r → 1 ≤ firstDifference P k)
    (I : Finset ℕ) (hq : ∀ i ∈ I, jumpLength i ≤ r) :
    let R := r+∑ i ∈ I, (jumpLength i-1)
    let Q := P*∏ i ∈ I, jump i
    HasShape Q (2*R-1) ∧
      ∀ k : ℤ, 0 ≤ k → k < R → 1 ≤ firstDifference Q k := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using And.intro hs hstrict
  | @insert i I hi ih =>
    let R := r+∑ a ∈ I, (jumpLength a-1)
    let Q := P*∏ a ∈ I, jump a
    have hR : 0 < R := by dsimp [R]; omega
    have hh := ih (fun a ha => hq a (mem_insert_of_mem ha))
    change HasShape Q (2*R-1) ∧
      (∀ k : ℤ, 0 ≤ k → k < R → 1 ≤ firstDifference Q k) at hh
    have hqi := jumpLength_pos i
    have hqR : jumpLength i ≤ R := (hq i (mem_insert_self i I)).trans (by dsimp [R]; omega)
    have hshape := hh.1
    rw [show 2*R-1=2*(R-1)+1 by omega] at hshape
    have hshape' := odd_geom_shape Q (R-1) (jumpLength i) (by omega) hshape
    have hjump : evenGeometric (jumpLength i) = jump i := by rw [evenGeometric,jump_geometric]
    rw [hjump] at hshape'
    have he : P*∏ a ∈ insert i I, jump a = Q*jump i := by
      rw [prod_insert hi]
      dsimp [Q]
      ring
    dsimp only
    rw [he,sum_insert hi]
    have hd : r+(jumpLength i-1+∑ a ∈ I, (jumpLength a-1)) =
        R+jumpLength i-1 := by dsimp [R]; omega
    rw [hd]
    constructor
    · convert hshape' using 1
      omega
    · intro k hk0 hk
      rw [← hjump]
      exact strict_odd_jump Q R (jumpLength i) hR (by omega) hqR
        hh.1 hh.2 k hk0 (by omega)

lemma scale_shape (P : ℤ[X]) (d : ℕ) (A : ℤ) (hA : 0 ≤ A)
    (hs : HasShape P d) : HasShape (C A*P) d := by
  constructor
  · intro k hk
    rw [coeff_C_mul,hs.support k hk,mul_zero]
  · intro k hk
    rw [coeff_C_mul,coeff_C_mul,hs.symm k hk]
  · intro k
    rw [coeff_C_mul]
    exact mul_nonneg hA (hs.nonneg k)
  · intro k hk
    rw [coeff_C_mul,coeff_C_mul]
    exact mul_le_mul_of_nonneg_left (hs.mono k hk) hA

/-- The exact local algebra of positive prefix absorption. Unlike the
    zero-path reduction, this allows the *entire* prefix into the cone,
    including its nonzero evaluation at -1. The two shape hypotheses are
    proved mathematically by the explicit template in the accompanying
    note; this lemma separates their Lean formalization from the algebra. -/
theorem absorb_prefix (m a L l b : ℕ) (ha : a < m)
    (hc : 0 < center (2*a)) (hL1 : L ≤ 2*jumpLength a)
    (hL2 : L ≤ l) (hl : 0 < l) (hlD : l ≤ 2*center (2*m)+1)
    (V S : ℤ[X])
    (hquot : (1+X)*S =
      X^b*uniform l*V-C ((-1:ℤ)^center (2*a))*X^center (2*a))
    (hR : HasShape (residual (2*a)-C (amplitude (2*a))*S) (2*center (2*a)-1))
    (hV : HasShape (X^b*tailFactor m a*V) (2*center (2*m)+1-l)) :
    Wide L (2*center (2*m)) (tailFactor m a*numB (2*a)) := by
  classical
  let I := (Ico a m).erase a
  let R := residual (2*a)-C (amplitude (2*a))*S
  let Q := R*∏ i ∈ I, jump i
  let D := 2*(center (2*a)-1+∑ i ∈ I, (jumpLength i-1))+1
  let A := amplitude (2*a)
  have hA : 0 ≤ A := (amplitude_bounds _).1.le
  have hq := jumpLength_pos a
  have ham : a ∈ Ico a m := mem_Ico.mpr ⟨le_rfl,ha⟩
  have hprod : tailFactor m a=(∏ i ∈ I, jump i)*jump a := by
    unfold tailFactor I
    exact (prod_erase_mul _ _ ham).symm
  have hsum := sum_erase_add (Ico a m) (fun i => jumpLength i-1) ham
  have halign := tail_center m a ha.le
  have hd : D+2*jumpLength a=2*center (2*m)+1 := by
    dsimp [D,I]
    omega
  have hR' : HasShape R (2*(center (2*a)-1)+1) := by
    convert hR using 1
    omega
  have hQ : HasShape Q D := odd_jump_product_shape R _ hR' I
  have hw1 := Wide.term (L := L) (d := 2*center (2*m))
    (2*jumpLength a) D Q hL1 (by omega) hd hQ
  have hv := scale_shape _ _ A hA hV
  have hw2 := Wide.term (L := L) (d := 2*center (2*m)) l
    (2*center (2*m)+1-l) (C A*(X^b*tailFactor m a*V))
    hL2 hl (by omega) hv
  have hW : X^b*uniform l*V =
      (1+X)*S+C ((-1:ℤ)^center (2*a))*X^center (2*a) := by
    rw [hquot]
    ring
  have he : tailFactor m a*numB (2*a) =
      uniform (2*jumpLength a)*Q +
        uniform l*(C A*(X^b*tailFactor m a*V)) := by
    calc
      _ = uniform (2*jumpLength a)*Q +
          C A*(tailFactor m a*(X^b*uniform l*V)) := by
        rw [hW,numB_reconstruction,← jump_uniform,hprod]
        dsimp [Q,R,A]
        simp only [map_mul]
        ring
      _ = _ := by ring
  rw [he]
  exact Wide.add hw1 hw2

/-- The only remaining local certificate needed by the dyadic induction.
    Its explicit witnesses are constructed in the mathematical note:
    V is a large odd triangular residual smoothed by 1+x, plus a unit
    signed central monomial; S is the exact corrected quotient. -/
def PositivePrefixCertificate (h m : ℕ) : Prop :=
  let p := 2^h
  let a := p*(m/p)-1
  let q := jumpLength a
  let l := 2*p+1
  let b := center (2*a)-(q+p)
  ∃ V S : ℤ[X],
    (1+X)*S = X^b*uniform l*V-C ((-1:ℤ)^center (2*a))*X^center (2*a) ∧
    HasShape (residual (2*a)-C (amplitude (2*a))*S) (2*center (2*a)-1) ∧
    HasShape (X^b*tailFactor m a*V) (2*center (2*m)+1-l)

/-- Once the explicit local template certificates are kernel-checked,
    this lifts them through all upper blocks at every binary scale. -/
theorem full_wide_of_certificates
    (hcert : ∀ h m : ℕ, 64*2^h ≤ m → PositivePrefixCertificate h m)
    (h n : ℕ) (hn : 64*2^h ≤ n) :
    Wide (2^h) (2*center n) (numB n) := by
  induction h generalizing n with
  | zero =>
    have hs := numB_shape n (by simp at hn; omega)
    have hw := Wide.term (L := 1) (d := 2*center n) 1 (2*center n) (numB n)
      (by decide) (by decide) (by omega) hs
    simpa [uniform] using hw
  | succ h ih =>
    let p := 2^h
    let m := n/2
    let t := p*(m/p)
    let a := t-1
    have hp : 0 < p := by dsimp [p]; positivity
    have hm : 64*p ≤ m := by dsimp [m,p]; rw [pow_succ] at hn; omega
    have hdiv : 64 ≤ m/p := (Nat.le_div_iff_mul_le hp).2 (by simpa [mul_comm] using hm)
    have ht : 64*p ≤ t := by
      dsimp [t]
      have hh := Nat.mul_le_mul_left p hdiv
      simpa [mul_comm] using hh
    have htm : t ≤ m := by
      dsimp [t]
      have hh := Nat.div_add_mod m p
      omega
    have htp : 0 < t := by omega
    have ha : a < m := by dsimp [a]; omega
    have hpa : 2^h ∣ a+1 := by
      have he : a+1=t := by dsimp [a]; omega
      rw [he]
      exact ⟨m/p,rfl⟩
    have hv := (padicValNat_dvd_iff_le_of_ne_one (p:=2) (n:=h)
      (by decide) (by omega : a+1 ≠ 0)).mp hpa
    have hq : 2^(h+1) ≤ jumpLength a := by
      unfold jumpLength
      exact pow_le_pow_right₀ (by decide) (by omega)
    have hcenter := center_even_part n
    change center n=center (2*m) at hcenter
    obtain ⟨V,S,hquot,hR,hV⟩ := hcert h m (by simpa [p] using hm)
    change (1+X)*S = X^(center (2*a)-(jumpLength a+p))*uniform (2*p+1)*V-
      C ((-1:ℤ)^center (2*a))*X^center (2*a) at hquot
    change HasShape (residual (2*a)-C (amplitude (2*a))*S) (2*center (2*a)-1) at hR
    change HasShape (X^(center (2*a)-(jumpLength a+p))*tailFactor m a*V)
      (2*center (2*m)+1-(2*p+1)) at hV
    have hc0 : 0 < center (2*a) := by
      rw [center_double]
      dsimp [a] at *
      omega
    have hc1 := center_double m
    have hpre := absorb_prefix m a (2*p) (2*p+1)
      (center (2*a)-(jumpLength a+p)) ha hc0
      (by dsimp [p]; rw [← pow_succ']; omega) (by omega) (by omega)
      (by omega) V S hquot hR hV
    have hupper : Wide (2*p) (2*center (2*m))
        (∑ j ∈ Ico t (m+1), sourceBlock m j) := by
      apply wide_sum
      intro j hj
      have hmem := mem_Ico.mp hj
      have hjp : 64*2^h ≤ j := by simpa [p] using (ht.trans hmem.1)
      have hh := wide_lift (ih j hjp) j (by omega) (Ico j m)
      have halign := tail_center m j (by omega)
      have hcd := center_double j
      have he : 2*(2*center j)+2*j+2*(∑ i ∈ Ico j m, (jumpLength i-1)) =
          2*center (2*m) := by omega
      rw [he] at hh
      exact hh
    have hsplit : numB n =
        tailFactor m a*numB (2*a)+∑ j ∈ Ico t (m+1), sourceBlock m j := by
      conv_lhs => rw [numB_even_part n,numB_unrolled]
      rw [← sum_range_add_sum_Ico (sourceBlock m) (show t ≤ m+1 by omega),
        show t=a+1 by dsimp [a]; omega, sourceBlock_prefix m a (by omega)]
    rw [hsplit,hcenter]
    simpa only [pow_succ',p] using Wide.add hpre hupper

theorem linear_band_of_certificates
    (hcert : ∀ h m : ℕ, 64*2^h ≤ m → PositivePrefixCertificate h m)
    (h n : ℕ) (s : ℤ) (hn : 64*2^h ≤ n)
    (hs : -(2^h : ℤ) ≤ 2*s) (hs' : 2*s ≤ (2^h : ℤ)) :
    0 ≤ curvature (numB n) ((center n:ℤ)+s) := by
  apply wide_curvature (full_wide_of_certificates hcert h n hn) <;> push_cast <;> omega

end
end Swarm.BBFM7.LinearBand
