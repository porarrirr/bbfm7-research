import Swarm.Contributions.BBFM7ReverseGapGrowth
import Swarm.Contributions.BBFM7CubicEdge

open Polynomial Finset BinaryResearch BinaryShape
namespace Swarm.BBFM7.ReverseGapGrowth
open Swarm.BBFM7.ReverseBernoulli
open Swarm.BBFM7.BinomialMoments
open Swarm.BBFM7.UniformEdge

noncomputable section
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

lemma moment_upper_step (m r : ℕ) (w : ℕ → ℚ) (hw : ∀ j, 0≤w j) :
    ((r:ℚ)+1)*binomialMoment m (r+1) w≤(m:ℚ)*binomialMoment m r w := by
  unfold binomialMoment
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  have hjm : (j:ℚ)≤m := by
    exact_mod_cast (show j≤m by have := mem_range.mp hj; omega)
  have hstep : ((r:ℚ)+1)*chooseQ j (r+1)≤(m:ℚ)*chooseQ j r := by
    by_cases hr : r≤j
    · have he := choose_step_cast j r hr
      unfold chooseQ
      have h0 : 0≤(j.choose r:ℚ) := by positivity
      have hq := mul_le_mul_of_nonneg_left
        (show (j:ℚ)-r≤m by linarith [show 0≤(r:ℚ) by positivity]) h0
      nlinarith only [he,hq]
    · have hr' : j<r := by omega
      simp [chooseQ,Nat.choose_eq_zero_of_lt hr',
        Nat.choose_eq_zero_of_lt (show j<r+1 by omega)]
  calc
    _ = (((r:ℚ)+1)*chooseQ j (r+1))*w j := by ring
    _ ≤ ((m:ℚ)*chooseQ j r)*w j := mul_le_mul_of_nonneg_right hstep (hw j)
    _ = _ := by ring

lemma scaled_upper_step (m r : ℕ) (w : ℕ → ℚ) (hw : ∀ j,0≤w j) :
    ((r:ℚ)+1)*scaledMoment m (r+1) w≤2*(m:ℚ)*scaledMoment m r w := by
  have h := mul_le_mul_of_nonneg_left (moment_upper_step m r w hw)
    (show 0≤2*(2:ℚ)^r by positivity)
  unfold scaledMoment
  rw [pow_succ]
  nlinarith only [h]

lemma scaled_lower_step (m r : ℕ) (w : ℕ → ℚ) (hr : r<m)
    (hw : Monotone w) (hw0 : 0≤w 0) :
    2*((m:ℚ)-r)*scaledMoment m r w≤((r:ℚ)+2)*scaledMoment m (r+1) w := by
  have h := mul_le_mul_of_nonneg_left (binomialMoment_ratio_step m r w hr hw hw0)
    (show 0≤2*(2:ℚ)^r by positivity)
  unfold scaledMoment
  rw [pow_succ]
  nlinarith only [h]

/-- The precise loss from a relative moment envelope to the ratios needed for
reverse Bernoulli. No source-specific hypothesis is hidden here. -/
theorem ratios_of_envelope (n K q a b c A B C : ℝ)
    (hK : 3≤K) (hn : 1024*K^3≤n)
    (hq : 1-1/(32*K)≤q)
    (ha : 0<a) (hb : 0<b) (hc : 0≤c) (hB : 0≤B)
    (haq : q*a≤A) (hbB : B≤b) (hcq : q*c≤C)
    (hL : (n-2*K+6)*A≤(K-1)*B)
    (hR : (K-1)*C≤n*B)
    (hM : K*A*C≤(K-1)*B^2) :
    128*K^2≤n ∧ a/b≤2*K/n ∧ a/b≤1/64 ∧
      1+c/b≤(33/32)*n/(K-1) ∧ 15/(16*K)≤1-(a/b)*(c/b) := by
  have hK0 : 0<K := by linarith
  have hK1 : 0<K-1 := by linarith
  have hK2 : 0≤K^2 := sq_nonneg _
  have hn2 : 128*K^2≤n := by
    nlinarith only [hn,mul_nonneg hK2 (show 0≤1024*K-128 by linarith)]
  have hn1 : 128*K≤n := by
    nlinarith only [hn2,mul_nonneg hK0.le (show 0≤K-1 by linarith)]
  have hn0 : 0<n := by linarith
  have hsmall : 1/(32*K)≤1/65 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith
  have hq64 : 64/65≤q := by linarith only [hsmall,hq]
  have hq34 : 3/4≤q := by linarith
  have hq0 : 0<q := by linarith
  have hA : 0≤A := (mul_nonneg hq0.le ha.le).trans haq
  have hC : 0≤C := (mul_nonneg hq0.le hc).trans hcq
  have hD : 0≤n-2*K+6 := by linarith
  have hcoef : n/2≤q*(n-2*K+6) := by
    have h := mul_le_mul_of_nonneg_right hq34 hD
    linarith only [h,hn1,hK]
  have hleft : (n/2)*a≤(K-1)*b := by
    calc
      _ ≤ (q*(n-2*K+6))*a := mul_le_mul_of_nonneg_right hcoef ha.le
      _ = (n-2*K+6)*(q*a) := by ring
      _ ≤ (n-2*K+6)*A := mul_le_mul_of_nonneg_left haq hD
      _ ≤ (K-1)*B := hL
      _ ≤ _ := mul_le_mul_of_nonneg_left hbB hK1.le
  have hu : a/b≤2*K/n := by
    apply (div_le_div_iff₀ hb hn0).mpr
    nlinarith only [hleft,hb]
  have hu64 : a/b≤1/64 := by
    apply hu.trans
    apply (div_le_div_iff₀ hn0 (by norm_num)).mpr
    linarith
  have hright : (64/65)*(K-1)*c≤n*b := by
    calc
      _ = (K-1)*((64/65)*c) := by ring
      _ ≤ (K-1)*(q*c) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq64 hc) hK1.le
      _ ≤ (K-1)*C := mul_le_mul_of_nonneg_left hcq hK1.le
      _ ≤ n*B := hR
      _ ≤ _ := mul_le_mul_of_nonneg_left hbB hn0.le
  have hv : c/b≤(65/64)*n/(K-1) := by
    apply (div_le_div_iff₀ hb hK1).mpr
    nlinarith only [hright]
  have hone : 1≤(1/64)*n/(K-1) := by
    apply (le_div_iff₀ hK1).mpr
    linarith
  have hv' : 1+c/b≤(33/32)*n/(K-1) := by
    calc
      _ ≤ (1/64)*n/(K-1)+(65/64)*n/(K-1) := add_le_add hone hv
      _ = _ := by ring
  have hqsq : 1-1/(16*K)≤q^2 := by
    have he : 1/(16*K)=2*(1/(32*K)) := by
      field_simp [ne_of_gt hK0] <;> ring
    rw [he]
    nlinarith only [hq,sq_nonneg (q-1)]
  have hfactor : K-1≤(K-15/16)*q^2 := by
    have h := mul_le_mul_of_nonneg_left hqsq
      (show 0≤K-15/16 by linarith)
    have he : (K-15/16)*(1-1/(16*K))=K-1+15/(256*K) := by
      field_simp [ne_of_gt hK0] <;> ring
    rw [he] at h
    linarith only [h,show 0≤15/(256*K) by positivity]
  have hprod : q^2*(K*a*c)≤(K-1)*b^2 := by
    calc
      _ = K*((q*a)*(q*c)) := by ring
      _ ≤ K*(A*C) := mul_le_mul_of_nonneg_left
        (mul_le_mul haq hcq (mul_nonneg hq0.le hc) hA) hK0.le
      _ = K*A*C := by ring
      _ ≤ (K-1)*B^2 := hM
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by nlinarith only [mul_nonneg (sub_nonneg.mpr hbB) (add_nonneg hB hb.le)])
        hK1.le
  have hcomp : q^2*(K*a*c)≤q^2*((K-15/16)*b^2) := by
    calc
      _ ≤ (K-1)*b^2 := hprod
      _ ≤ ((K-15/16)*q^2)*b^2 := mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)
      _ = _ := by ring
  have hfinal : K*a*c≤(K-15/16)*b^2 := by
    by_contra! hbad
    have hlt := mul_lt_mul_of_pos_left hbad (pow_pos hq0 2)
    linarith only [hlt,hcomp]
  have hdiv : a*c/b^2≤(K-15/16)/K := by
    apply (div_le_div_iff₀ (pow_pos hb 2) hK0).mpr
    nlinarith only [hfinal]
  have hratio : (a/b)*(c/b)=a*c/b^2 := by ring
  have he : 1-(K-15/16)/K=15/(16*K) := by
    field_simp [ne_of_gt hK0] <;> ring
  refine ⟨hn2,hu,hu64,hv',?_⟩
  rw [hratio,←he]
  linarith only [hdiv]

def src (m i : ℕ) : ℝ := (numB (2*m)).coeff i
def mom (m i : ℕ) : ℝ := (sourceMoment m i : ℝ)

lemma cubic_index_bound (m k : ℕ) (hm : 512*(k+2)^3≤m) : k+2≤m := by
  have hp : k+2≤(k+2)^3 := by
    calc
      k+2 = (k+2)*1 := by simp
      _ ≤ (k+2)*(k+2)^2 := Nat.mul_le_mul_left _
        (Nat.succ_le_of_lt (pow_pos (by omega : 0<k+2) 2))
      _ = _ := by ring
  omega

lemma src_pos (m i : ℕ) (hm : 1≤m) (hi : i≤m) : 0<src m i := by
  have hc : m≤center (2*m) := by rw [center_double]; omega
  unfold src
  exact_mod_cast numB_coeff_pos (2*m) (by omega) i (by omega)

/-- The cubic source envelope, with its explicit moment margin, gives
a uniform sufficient triple condition for inversion rather than merely LC. -/
theorem source_ratios (m k : ℕ) (hk : 1≤k)
    (hm : 512*(k+2)^3≤m) :
    let n : ℝ := 2*(m:ℝ)
    let K : ℝ := (k+2:ℕ)
    128*K^2≤n ∧ src m (k-1)/src m k≤2*K/n ∧
      src m (k-1)/src m k≤1/64 ∧
      1+src m (k+1)/src m k≤(33/32)*n/(K-1) ∧
      15/(16*K)≤1-(src m (k-1)/src m k)*(src m (k+1)/src m k) := by
  dsimp only
  let n : ℝ := 2*(m:ℝ)
  let K : ℝ := (k+2:ℕ)
  let q : ℝ := 1-3*K^2/(m:ℝ)
  have hKval : K=(k:ℝ)+2 := by dsimp [K]; push_cast; ring
  have hK : 3≤K := by
    dsimp [K]
    exact_mod_cast (show 3≤k+2 by omega)
  have hK0 : 0<K := by linarith
  have hkm := cubic_index_bound m k hm
  have hm0 : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hmR : 512*K^3≤(m:ℝ) := by dsimp [K]; exact_mod_cast hm
  have hn : 1024*K^3≤n := by dsimp [n]; linarith only [hmR]
  have hq : 1-1/(32*K)≤q := by
    have h : 3*K^2/(m:ℝ)≤1/(32*K) := by
      apply (div_le_div_iff₀ hm0 (by positivity)).mpr
      nlinarith only [hmR,show 0≤K^3 by positivity]
    dsimp [q]
    linarith only [h]
  have henv (i : ℕ) (hi : i≤k+1) :
      mom m i≤src m i ∧ q*src m i≤mom m i := by
    have h := cubicEnvelope_all m k hk (by omega) i hi
    unfold sourceCoeff at h
    dsimp [mom,src,q,K]
    constructor
    · exact_mod_cast h.1
    · have h2 := ((Rat.cast_le (K := ℝ)).mpr h.2)
      push_cast at h2
      simpa [mom,src,q,K] using h2
  have hleft := scaled_lower_step m (k-1) sourceWeight (by omega)
    sourceWeight_mono (sourceWeight_nonneg 0)
  have hright := scaled_upper_step m k sourceWeight sourceWeight_nonneg
  have hmargin := scaledMoment_margin m (k-1) sourceWeight (by omega)
    sourceWeight_mono (sourceWeight_nonneg 0)
  rw [show k-1+1=k by omega,Nat.cast_sub hk] at hleft
  rw [show k-1+1=k by omega,show k-1+2=k+1 by omega,Nat.cast_sub hk] at hmargin
  have hL₀ : 2*((m:ℝ)-((k:ℝ)-1))*mom m (k-1)≤
      ((k:ℝ)-1+2)*mom m k := by
    dsimp [mom,sourceMoment]
    exact_mod_cast hleft
  have hR₀ : ((k:ℝ)+1)*mom m (k+1)≤2*(m:ℝ)*mom m k := by
    dsimp [mom,sourceMoment]
    exact_mod_cast hright
  have hM₀ : ((k:ℝ)-1+3)*mom m (k-1)*mom m (k+1)≤
      ((k:ℝ)-1+2)*(mom m k)^2 := by
    dsimp [mom,sourceMoment]
    exact_mod_cast hmargin
  have hL : (n-2*K+6)*mom m (k-1)≤(K-1)*mom m k := by
    dsimp [n]
    rw [hKval]
    nlinarith only [hL₀]
  have hR : (K-1)*mom m (k+1)≤n*mom m k := by
    dsimp [n]
    rw [hKval]
    nlinarith only [hR₀]
  have hM : K*mom m (k-1)*mom m (k+1)≤(K-1)*(mom m k)^2 := by
    rw [hKval]
    nlinarith only [hM₀]
  have hB : 0≤mom m k := by
    dsimp [mom,sourceMoment]
    exact_mod_cast scaledMoment_nonneg m k sourceWeight sourceWeight_nonneg
  exact ratios_of_envelope n K q _ _ _ _ _ _ hK hn hq
    (src_pos m _ (by omega) (by omega)) (src_pos m _ (by omega) (by omega))
    (src_pos m _ (by omega) (by omega)).le hB
    (henv _ (by omega)).2 (henv _ (by omega)).1 (henv _ (by omega)).2 hL hR hM

/-- Source-specific candidate certificate: the corrected first-residual
variation budget holds on an unbounded cubic edge region. -/
theorem corrected_variation_budget_cubic (m k : ℕ) (hk : 1≤k)
    (hm : 512*(k+2)^3≤m) :
    VariationBudget (4*(m:ℤ)+2) ((1+X)*residual (2*m)) k := by
  let n : ℝ := 2*(m:ℝ)
  let P : ℤ[X] := (1+X)*residual (2*m)
  let r : ℕ→ℝ := fun i => (P.coeff i : ℝ)
  have hkm := cubic_index_bound m k hm
  have hcenter : m≤center (2*m) := by rw [center_double]; omega
  have hn : 1≤n := by
    have h : (1:ℝ)≤m := by exact_mod_cast (show 1≤m by omega)
    dsimp [n]; linarith
  have hrEq (i : ℕ) (hi : i≤k+1) : r i=src m i := by
    dsimp [r,P,src]
    rw [←numB_coeff_off_center (2*m) i (by omega)]
  have hrPos (i : ℕ) (hi : i≤k+1) : 0<r i := by
    rw [hrEq i hi]
    exact src_pos m i (by omega) (by omega)
  have hstep : r 1≤n*r 0 := by
    rw [hrEq 1 (by omega),hrEq 0 (by omega)]
    have hs := first_balance_even m
    have hsum : 0≤∑ j ∈ range (2*m), b j := sum_nonneg (fun j _ => b_nonneg j)
    have h : (numB (2*m)).coeff 1≤(2*(m:ℤ))*b (2*m) := by linarith only [hs,hsum]
    dsimp [src,n]
    rw [numB_coeff_zero]
    exact_mod_cast h
  have hbase : 0≤gap (2*n+2) r 0 := by
    rw [gap_as_local,back]
    exact localGap_zero_nonneg n _ _ hn (hrPos _ (by omega))
      (hrPos _ (by omega)).le hstep
  have hd (j : ℕ) (hj : j<k) :
      2*gap (2*n+2) r j≤gap (2*n+2) r (j+1) := by
    have hm' : 512*(j+1+2)^3≤m := by
      calc
        _ ≤ 512*(k+2)^3 := by gcongr <;> omega
        _ ≤ _ := hm
    have h := source_ratios m (j+1) (by omega) hm'
    dsimp only at h
    rw [show j+1-1=j by omega] at h
    rw [←hrEq j (by omega),←hrEq (j+1) (by omega),
      ←hrEq (j+1+1) (by omega)] at h
    obtain ⟨hlarge,hu,hu64,hv,hmargin⟩ := h
    have hw : 0≤back r j := by
      cases j with
      | zero => simp [back]
      | succ t => exact (hrPos t (by omega)).le
    have hK : (3:ℝ)≤(↑(j+1+2):ℝ) := by
      exact_mod_cast (show 3≤j+1+2 by omega)
    rw [gap_as_local _ _ j,gap_as_local _ _ (j+1)]
    change 2*localGap (2*n+2) (back r j) (r j) (r (j+1))≤
      localGap (2*n+2) (r j) (r (j+1)) (r (j+1+1))
    exact localGap_doubles n (↑(j+1+2):ℝ) _ _ _ _ (by linarith) hK hlarge
      hw (hrPos _ (by omega)) (hrPos _ (by omega)) (hrPos _ (by omega)).le
      hu hu64 hv hmargin
  have hv := variation_le_of_doubling (gap (2*n+2) r) k hbase hd
  have hp : ((4*(m:ℤ)+2:ℤ):ℝ)=2*n+2 := by dsimp [n]; push_cast; ring
  unfold VariationBudget polyGap
  rw [hp]
  exact hv

theorem residual_pc_cubic (m k : ℕ) (hk : 1≤k)
    (hm : 512*(k+2)^3≤m) :
    PowerConcaveAt (4*(m:ℤ)+2) (intCoeff (residual (2*m)) ((k:ℤ)-1))
      (intCoeff (residual (2*m)) k) (intCoeff (residual (2*m)) ((k:ℤ)+1)) := by
  have hkm := cubic_index_bound m k hm
  have hc : m≤center (2*m) := by rw [center_double]; omega
  apply polynomial_quotient_pc_at _ _ _ rfl k (by omega)
  · rw [←numB_coeff_off_center _ _ (by omega)]
    exact numB_coeff_pos (2*m) (by omega) k (by omega)
  · rw [←numB_coeff_off_center _ _ (by omega)]
    exact numB_nonneg (2*m) (k+1)
  · exact corrected_variation_budget_cubic m k hk hm

#print axioms corrected_variation_budget_cubic
#print axioms residual_pc_cubic
end
end Swarm.BBFM7.ReverseGapGrowth
