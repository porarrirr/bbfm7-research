import Swarm.Contributions.BBFM7ThirdResidualBounds
import BBFM.Binary.Unimodality.Bases.N096

open Polynomial Finset BinaryShape BinaryResearch
namespace Swarm.BBFM7.ThirdResidual

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

lemma shape_of_reflection_mono (P : ℤ[X]) (d : ℕ) (hd : P.natDegree ≤ d)
    (hr : P.reflect d=P) (h0 : 0 ≤ P.coeff 0)
    (hm : ∀ k, 2*k<d → P.coeff k≤P.coeff (k+1)) : HasShape P d := by
  have hs (k : ℕ) (hk : k≤d) : P.coeff k=P.coeff (d-k) := by
    have h := congrArg (fun Q : ℤ[X] => Q.coeff k) hr
    rw [coeff_reflect,revAt_le hk] at h
    exact h.symm
  have hl (k : ℕ) (hk : 2*k≤d) : 0 ≤ P.coeff k := by
    induction k with
    | zero => exact h0
    | succ k ih => exact (ih (by omega)).trans (hm k (by omega))
  refine ⟨fun k hk => coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk),hs,?_,hm⟩
  intro k
  by_cases hk : d<k
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk)]
  · by_cases hhalf : 2*k≤d
    · exact hl k hhalf
    · rw [hs k (by omega)]
      exact hl _ (by omega)

lemma third_smoothing_shape (m : ℕ) (hm : 1 ≤ m) :
    HasShape ((1+X)^(2*m-1)*(numB (m+1)).comp (X^2))
      (2*center (2*m+2)-3) := by
  have h := binomial_comp_square_shape (numB (m+1)) (2*center (m+1)) (2*m-1)
    (by omega) (numB_shape _ (by omega))
  have hc : center (2*m+2)=m+1+2*center (m+1) := by
    rw [show 2*m+2=2*(m+1) by omega,center_double]
  have he : 2*(2*center (m+1))+(2*m-1)=2*center (2*m+2)-3 := by omega
  rwa [he] at h

/-- With two fewer Bernoulli factors than the usual residual smoothing, the
existing wide-triangle estimate still supplies an exponential slope. -/
theorem third_smoothing_slope (m : ℕ) (hm : 48 ≤ m) (k : ℕ)
    (hklo : center (2*m+2)-1-(2*m+2) ≤ k)
    (hkhi : k < center (2*m+2)-1) :
    (3 : ℤ)^(2*m) ≤
      ((1+X)^(2*m-1)*(numB (m+1)).comp (X^2)).coeff k -
      ((1+X)^(2*m-1)*(numB (m+1)).comp (X^2)).coeff (k-1) := by
  let e := 2*((m+1)/2)
  have he : 48 ≤ e := by dsimp [e]; omega
  have hem : m≤e := by dsimp [e]; omega
  have hshape : HasShape (numB e) (2*center e) := numB_shape _ (by omega)
  have hs := (strong_even ((m+1)/2) (by omega)).slopes
  change ∀ k, center e-(e+2)≤k → k≤center e →
    (3 : ℤ)^e ≤ (numB e).coeff k-(numB e).coeff (k-1) at hs
  have hc : center (2*m+2)-1=m+2*center e := by
    rw [show 2*m+2=2*(m+1) by omega,center_double,center_even_part (m+1)]
    dsimp [e]
    omega
  have hn : numB (m+1)=numB e := numB_even_part _
  have ht := central_slope_transfer (numB e) (center e) (e+2) m ((3 : ℤ)^e)
    (by omega) (center_window e he) (by omega) (by positivity) hshape hs k
    (by omega) (by omega)
  rw [← hn] at ht
  have hbase : (3 : ℤ)^(2*m)+2^(2*m+2) ≤
      3^(m-1)*((2*m-3).choose (m-2) : ℤ) := by
    exact_mod_cast central_smoothing_budget_four m hm
  have hpow : (3 : ℤ)^(m-1)≤3^e :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hmul := mul_le_mul_of_nonneg_right hpow
    (show 0 ≤ ((2*m-3).choose (m-2) : ℤ) by positivity)
  have hnneg : 0≤(2 : ℤ)^(2*m+2) := by positivity
  nlinarith only [ht,hbase,hmul,hnneg]

lemma third_geometric_difference (m : ℕ) (hm : 48 ≤ m)
    (h : HasShape (thirdResidual (2*m)) (2*center (2*m)-3))
    (k : ℕ) (hk0 : 1≤k) (hk : k<center (2*m+2)-1) :
    0 ≤ (jump m*thirdResidual (2*m)).coeff k -
      (jump m*thirdResidual (2*m)).coeff (k-1) := by
  have hc := center_window (2*m) (by omega)
  have hn := center_step m
  have hd : 2*(center (2*m)-2)+1=2*center (2*m)-3 := by omega
  have hmono := polynomial_odd_geometric_lower_mono (thirdResidual (2*m))
    (center (2*m)-2) (jumpLength m)
    (by simpa only [hd] using h.support)
    (by simpa only [hd] using h.symm)
    h.nonneg (by simpa only [hd] using h.mono) (k-1) (by omega)
  have hmono' : (jump m*thirdResidual (2*m)).coeff (k-1) ≤
      (jump m*thirdResidual (2*m)).coeff k := by
    simpa only [jump_geometric,evenGeometric,mul_comm,
      show k-1+1=k by omega] using hmono
  exact sub_nonneg.mpr hmono'

lemma thirdResidual_recurrence_perturbation (m : ℕ) (hm : 1≤m) :
    thirdResidual (2*m+2)=jump m*thirdResidual (2*m)+
      (1+X)^(2*m-1)*(numB (m+1)).comp (X^2)+thirdPerturbation m := by
  rw [thirdResidual_recurrence m hm,thirdPerturbation]
  ring

lemma thirdPerturbation_exponential_bound (m : ℕ) (hm : 1≤m) (k : ℕ) :
    |(thirdPerturbation m).coeff k| ≤ 128*((m : ℤ)+1)^3*2^(2*m+2) := by
  have h := thirdPerturbation_bound m hm k
  have ha := (amplitude_bounds (2*m+2)).2
  exact h.trans (mul_le_mul_of_nonneg_left ha (by positivity))

/-- All lower-half first differences of the third residual are nonnegative.
In the entire correction window, they have a large explicit margin.
The only inductive input is the previous odd residual's shape. -/
theorem thirdResidual_shape_step (m : ℕ) (hm : 48≤m)
    (hprev : HasShape (thirdResidual (2*m)) (2*center (2*m)-3)) :
    HasShape (thirdResidual (2*m+2)) (2*center (2*m+2)-3) ∧
    (∀ k, center (2*m+2)-1-(2*m+2)≤k → k<center (2*m+2)-1 →
      (512 : ℤ)*((m : ℤ)+1)^3*2^(2*m+2) ≤
        (thirdResidual (2*m+2)).coeff k -
        (thirdResidual (2*m+2)).coeff (k-1)) := by
  have hc := center_window (2*m) (by omega)
  have hn := center_window (2*m+2) (by omega)
  have halign := center_step m
  have hq := jumpLength_le m
  have hshape := third_smoothing_shape m (by omega)
  have hstrong (k : ℕ) (hklo : center (2*m+2)-1-(2*m+2)≤k)
      (hkhi : k<center (2*m+2)-1) :
      (512 : ℤ)*((m : ℤ)+1)^3*2^(2*m+2) ≤
        (thirdResidual (2*m+2)).coeff k -
        (thirdResidual (2*m+2)).coeff (k-1) := by
    have hg := third_geometric_difference m hm hprev k (by omega) hkhi
    have hs := third_smoothing_slope m hm k hklo hkhi
    have hb := third_smoothing_budget m hm
    have h1 := abs_le.mp (thirdPerturbation_exponential_bound m (by omega) k)
    have h2 := abs_le.mp (thirdPerturbation_exponential_bound m (by omega) (k-1))
    have hpos : 0 ≤ ((m : ℤ)+1)^3*2^(2*m+2) := by positivity
    rw [thirdResidual_recurrence_perturbation m (by omega),coeff_add,coeff_add,
      coeff_add,coeff_add]
    nlinarith only [hg,hs,hb,h1.1,h2.2,hpos]
  have hmono (k : ℕ) (hk : 2*k<2*center (2*m+2)-3) :
      (thirdResidual (2*m+2)).coeff k ≤ (thirdResidual (2*m+2)).coeff (k+1) := by
    by_cases hmid : k+1=center (2*m+2)-1
    · have hr := congrArg (fun P : ℤ[X] => P.coeff k)
        (thirdResidual_reflect (2*m+2) (by omega))
      rw [coeff_reflect,revAt_le (by omega),
        show 2*center (2*m+2)-3-k=k+1 by omega] at hr
      exact hr.symm.le
    · have hkhi : k+1<center (2*m+2)-1 := by omega
      by_cases hklo : center (2*m+2)-1-(2*m+2)≤k+1
      · have hh := hstrong (k+1) hklo hkhi
        rw [Nat.add_sub_cancel] at hh
        have hp : 0 ≤ (512 : ℤ)*((m : ℤ)+1)^3*2^(2*m+2) := by positivity
        linarith
      · have hlo : k+1<center (2*m)-1 := by omega
        have hg := third_geometric_difference m hm hprev (k+1) (by omega) hkhi
        rw [Nat.add_sub_cancel] at hg
        have hs := hshape.mono k hk
        rw [thirdResidual_recurrence_perturbation m (by omega),coeff_add,coeff_add,
          coeff_add,coeff_add,thirdPerturbation_low m k (by omega),
          thirdPerturbation_low m (k+1) hlo]
        linarith
  refine ⟨shape_of_reflection_mono _ _ (thirdResidual_degree _)
    (thirdResidual_reflect _ (by omega)) ?_ hmono,hstrong⟩
  rw [thirdResidual_coeff_zero _ (by omega)]
  exact b_nonneg _

open BinaryCertificate in
/-- Compute quotient coefficients only for the existing finite base certificate.
The separate residualCheck_identity theorem certifies the output. -/
def quotientList : List ℕ → ℕ → ℤ → ℤ → List ℕ
  | [], _, _, _ => []
  | a::xs, c, A, prev =>
    let b := (a : ℤ)-prev-(if c=0 then A else 0)
    if xs.isEmpty then [] else
      b.toNat :: quotientList xs (c-1) (if c=0 then 0 else A) b

def second96 : List ℕ := quotientList BinaryCertificate.Bases.r096 0 0 0

def third96 : List ℕ := quotientList second96 (center 96-1)
  ((-1 : ℤ)^(center 96-1)*BinaryCertificate.alternating second96) 0

lemma second96_eq : BinaryCertificate.listPoly second96=secondResidual 96 := by
  have h := BinaryCertificate.residualCheck_identity BinaryCertificate.Bases.r096 second96
    0 0 0 (by decide +kernel)
  have hc : 0<center 96 := by have := center_window 96 (by omega); omega
  apply mul_left_cancel₀ one_add_X_ne_zero
  rw [secondResidual_identity _ hc,← BinaryCertificate.Bases.residual096,h]
  simp

lemma third96_eq : BinaryCertificate.listPoly third96=thirdResidual 96 := by
  have h := BinaryCertificate.residualCheck_identity second96 third96 (center 96-1)
    ((-1 : ℤ)^(center 96-1)*BinaryCertificate.alternating second96) 0
    (by decide +kernel)
  have hb : secondAmplitude 96=BinaryCertificate.alternating second96 := by
    rw [secondAmplitude,← second96_eq,BinaryCertificate.listPoly_eval_neg_one]
  apply mul_left_cancel₀ one_add_X_ne_zero
  rw [thirdResidual_identity,hb,← second96_eq,h]
  simp

theorem second96_shape : HasShape (secondResidual 96) (2*center 96-2) := by
  rw [← second96_eq]
  exact BinaryCertificate.listPoly_shape second96 _ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem third96_shape : HasShape (thirdResidual 96) (2*center 96-3) := by
  rw [← third96_eq]
  exact BinaryCertificate.listPoly_shape third96 _ (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem thirdResidual_shape_even (m : ℕ) (hm : 48≤m) :
    HasShape (thirdResidual (2*m)) (2*center (2*m)-3) := by
  induction m, hm using Nat.le_induction with
  | base => exact third96_shape
  | succ m hm ih =>
    rw [show 2*(m+1)=2*m+2 by omega]
    exact (thirdResidual_shape_step m hm ih).1

lemma secondResidual_reconstruction (n : ℕ) :
    secondResidual n=(1+X)*thirdResidual n+
      C ((-1 : ℤ)^(center n-1)*secondAmplitude n)*X^(center n-1) := by
  rw [thirdResidual_identity]
  ring

/-- An odd positive shape gives an even shape after reinstating the center,
as soon as the last lower-half slope pays the absolute central perturbation. -/
theorem secondResidual_shape_of_third (n : ℕ) (hc : 2<center n)
    (h : HasShape (thirdResidual n) (2*center n-3))
    (hs : |secondAmplitude n| ≤
      (thirdResidual n).coeff (center n-2)-(thirdResidual n).coeff (center n-3)) :
    HasShape (secondResidual n) (2*center n-2) := by
  let c := center n-1
  let U := thirdResidual n
  let T := secondResidual n
  let B := secondAmplitude n
  have hc2 : 2≤c := by dsimp [c]; omega
  have hU : HasShape U (2*c-1) := by
    dsimp [U,c]
    convert h using 1
    omega
  have hr : T=(1+X)*U+C ((-1 : ℤ)^c*B)*X^c := secondResidual_reconstruction n
  have hcoeff (j : ℕ) (hj : j≠c) : T.coeff j=((1+X)*U).coeff j := by
    rw [hr,coeff_add,coeff_C_mul,coeff_X_pow,ite_eq_right hj]
    ring
  have hbin := one_add_X_mul_shape U (2*c-1) hU
  have hbincoef (j : ℕ) (hj : 1≤j) :
      ((1+X)*U).coeff j=U.coeff j+U.coeff (j-1) := by
    rw [add_mul,one_mul,coeff_add]
    have h := coeff_X_pow_mul' U 1 j
    simpa only [pow_one,ite_eq_left hj] using congrArg (fun x : ℤ => U.coeff j+x) h
  have hlast : T.coeff c-T.coeff (c-1) =
      U.coeff (c-1)-U.coeff (c-2)+(-1 : ℤ)^c*B := by
    have hsym := hU.symm c (by omega)
    rw [show 2*c-1-c=c-1 by omega] at hsym
    rw [hcoeff (c-1) (by omega)]
    conv_lhs => rw [hr,coeff_add,coeff_C_mul,coeff_X_pow,ite_eq_left rfl,mul_one]
    rw [hbincoef c (by omega),hbincoef (c-1) (by omega),hsym,
      show c-1-1=c-2 by omega]
    ring
  have hpay : |B|≤U.coeff (c-1)-U.coeff (c-2) := by
    dsimp [B,U,c]
    rw [show center n-1-1=center n-2 by omega,
      show center n-1-2=center n-3 by omega]
    exact hs
  have hsign : -|B|≤(-1 : ℤ)^c*B := by
    have h := abs_le.mp (le_refl |B|)
    rcases neg_one_pow_eq_or ℤ c with hs | hs
    · rw [hs]
      linarith
    · rw [hs]
      linarith
  have hm (k : ℕ) (hk : 2*k<2*c) : T.coeff k≤T.coeff (k+1) := by
    by_cases hmid : k+1=c
    · rw [hmid,show k=c-1 by omega]
      linarith
    · rw [hcoeff k (by omega),hcoeff (k+1) hmid]
      exact hbin.mono k (by omega)
  have hd : T.natDegree≤2*c := by
    dsimp [T,c]; have := secondResidual_degree n; omega
  have hR : T.reflect (2*c)=T := by
    dsimp [T,c]
    rw [show 2*(center n-1)=2*center n-2 by omega]
    exact secondResidual_reflect n (by omega)
  have hz : 0≤T.coeff 0 := by
    dsimp [T]; rw [secondResidual_coeff_zero n (by omega)]; exact b_nonneg _
  have hout := shape_of_reflection_mono T (2*c) hd hR hz hm
  dsimp [T,c] at hout
  convert hout using 1
  omega

/-- Unconditional second-residual shape for all large even parameters,
including the whole range used by the residual-power-concavity induction. -/
theorem secondResidual_shape_even (m : ℕ) (hm : 48≤m) :
    HasShape (secondResidual (2*m)) (2*center (2*m)-2) := by
  by_cases he : m=48
  · subst m; exact second96_shape
  have hm' : 48≤m-1 := by omega
  have hp := thirdResidual_shape_even (m-1) hm'
  have h := thirdResidual_shape_step (m-1) hm' hp
  rw [show 2*(m-1)+2=2*m by omega] at h
  have hc := center_window (2*m) (by omega)
  have hs := h.2 (center (2*m)-2) (by omega) (by omega)
  have ha := secondAmplitude_bound m (by omega)
  have hab := (amplitude_bounds (2*m)).2
  have hmc : ((m-1 : ℕ) : ℤ)+1=m := by omega
  rw [hmc,show center (2*m)-2-1=center (2*m)-3 by omega] at hs
  have hh := mul_le_mul_of_nonneg_left hab
    (show 0≤16*(m : ℤ)^3 by positivity)
  have hn : 0≤(m : ℤ)^3*2^(2*m) := by positivity
  apply secondResidual_shape_of_third _ (by omega) h.1
  nlinarith only [hs,ha,hh,hn]

#print axioms thirdResidual_shape_even
#print axioms secondResidual_shape_even

end Swarm.BBFM7.ThirdResidual
