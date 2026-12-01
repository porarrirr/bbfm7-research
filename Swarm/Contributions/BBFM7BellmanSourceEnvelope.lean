import Swarm.Contributions.BBFM7SignedCarryBellman
import Swarm.Contributions.BBFM7BellmanCountMesh

/-! Transport the count mesh to the literal source-weighted second moment.
The first six dyadic strides are explicit; every deeper stride is paid
by a summable analytic tail. No bound on m or the depth is imposed. -/
namespace Swarm.BBFM7.BellmanSource
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open SignedCarryBellman BellmanCount
noncomputable section

def polarQ (z : ℝ) : ℝ := 1/(1-(1-rho z)/32)
def qAt (w : ℕ) (z : ℝ) : ℝ := if w=1 then polarQ z else 1
def fac (w : ℕ) : ℝ := if w=1 then 32/31 else 1

lemma two_prob (z : ℝ) (hz : 0 < z) :
    2*probability z=(1-rho z)*(1+z) := by
  unfold probability rho
  field_simp [show 1+z ≠ 0 by positivity]
  ring

lemma root_den (z : ℝ) (_hz : 0 < z) :
    1-rho z*polarQ z=(31/32:ℝ)*(1-rho z)/(1-(1-rho z)/32) := by
  have hd : 0 < 1-(1-rho z)/32 := by linarith [rho_nonneg z]
  rw [eq_div_iff hd.ne']
  unfold polarQ
  rw [one_div,sub_mul,one_mul,mul_assoc,inv_mul_cancel₀ hd.ne',mul_one]
  ring

lemma q_valid (w : ℕ) (z : ℝ) (hz : 0 < z) :
    1 ≤ qAt w z ∧ rho z*qAt w z < 1 := by
  by_cases hw : w=1
  · have hρ := rho_lt_one z hz
    have hd : 0 < 1-(1-rho z)/32 := by linarith [rho_nonneg z]
    have hp : 0 < 1-rho z*polarQ z := by
      rw [root_den z hz]
      exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hρ)) hd
    unfold qAt
    rw [ite_eq_left hw]
    exact ⟨(le_div_iff₀ hd).2 (by linarith),by linarith only [hp]⟩
  · simp only [qAt,ite_eq_right hw]
    exact ⟨le_rfl,by simpa using rho_lt_one z hz⟩

lemma root_mass_ratio (z : ℝ) (hz : 0 < z) :
    (1-rho z)/(1-rho z*polarQ z) ≤ 32/31 := by
  have hρ := rho_lt_one z hz
  have hd : 0 < 1-(1-rho z)/32 := by linarith [rho_nonneg z]
  have hpos : 0 < 1-rho z := sub_pos.mpr hρ
  rw [root_den z hz]
  calc
    _ = (32/31:ℝ)*(1-(1-rho z)/32) := by
      field_simp [hd.ne',hpos.ne']
    _ ≤ _ := by linarith only [hρ]

lemma saturating_ratio (w : ℕ) (z : ℝ) (hz : 0 < z) :
    2*probability z/(1-rho z*qAt w z) ≤ fac w*(1+z) := by
  by_cases hw : w=1
  · simp only [qAt,fac,ite_eq_left hw]
    calc
      _ = (1+z)*((1-rho z)/(1-rho z*polarQ z)) := by rw [two_prob z hz]; ring
      _ ≤ (32/31)*(1+z) := by
        have h := mul_le_mul_of_nonneg_left (root_mass_ratio z hz) (show 0 ≤ 1+z by positivity)
        linarith only [h]
  · simp only [qAt,fac,ite_eq_right hw,mul_one,one_mul]
    have hd : 1-rho z ≠ 0 := sub_ne_zero.mpr (ne_of_gt (rho_lt_one z hz))
    rw [two_prob z hz]
    field_simp [hd]
    norm_num

lemma prob_le_z (z : ℝ) (hz : 0 ≤ z) : probability z ≤ z := by
  unfold probability
  apply (div_le_iff₀ (by positivity : 0<1+z)).2
  nlinarith only [sq_nonneg z]
lemma coeff_le_prob (d : ℕ) (z : ℝ) (hz : 0 < z) :
    carryCoeff d z ≤ 2*probability z := by
  unfold carryCoeff
  rw [levelTilt_pow]
  linarith only [(probability_bounds (z^(2^d:ℕ)) (pow_nonneg hz.le _)).1]

def sourceRow (d m w : ℕ) (z : ℝ) : RRow :=
  ⟨(w:ℝ)*stepU d m z (qAt w z),
   (w:ℝ)*stepV d m z (qAt w z),
   (w:ℝ)*carryCoeff d (z^2)⟩

lemma sourceRow_good (d m w : ℕ) (z : ℝ) (hz : 0<z) (hz1 : z≤1) :
    good (sourceRow d m w z) := by
  have hq := q_valid w z hz
  have hzz : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1),hz1]
  have hB := carryCoeff_nonneg d (z^2) (sq_pos_of_pos hz) hzz
  have hA := carryCoeff_nonneg (d+1) z hz hz1
  have hV : 0 ≤ capRelative m (rho z*qAt w z) :=
    le_min (Nat.cast_nonneg _) (div_nonneg (by
      linarith only [mul_nonneg (rho_nonneg z) (show 0≤qAt w z by linarith [hq.1])])
      (sub_nonneg.mpr hq.2.le))
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (stepU_nonneg d m z _ hz hz1 (by linarith [hq.1]) hq.2),
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hA hV) (by positivity)),
    mul_nonneg (Nat.cast_nonneg _) hB⟩

/-- Local physical row cap, retaining finite capacity and geometric
saturation separately. This is the source-to-cell inequality. -/
theorem sourceRow_le (d m M w : ℕ) (z : ℝ) (Z : ℚ)
    (hw : 1≤w) (hm : m*w≤M) (hz : 0<z) (hZ : z≤(Z:ℝ))
    (hZ1 : (Z:ℝ)≤1/3) :
    rowLE (sourceRow d m w (z^w)) (realRow (capRow Z w) ((M:ℝ)*z)) := by
  let x := z^w
  let A := carryCoeff (d+1) x
  let B := carryCoeff d (x^2)
  let R := rho x*qAt w x
  have hz1 : z≤1 := by linarith
  have hx : 0<x := pow_pos hz _
  have hx1 : x≤1 := by
    dsimp [x]
    exact pow_le_one₀ hz.le hz1
  have hZ0 : 0≤(Z:ℝ) := hz.le.trans hZ
  have hXZ : x≤(Z:ℝ)^w := pow_le_pow_left₀ hz.le hZ _
  have hX2 : x^2≤(Z:ℝ)^(2*w) := by
    rw [mul_comm 2 w,pow_mul]
    exact pow_le_pow_left₀ hx.le hXZ 2
  have hB : 0≤B := carryCoeff_nonneg d (x^2) (sq_pos_of_pos hx) (by
    nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hx1),hx1])
  have hA : 0≤A := carryCoeff_nonneg (d+1) x hx hx1
  have hAp : A≤2*probability x := coeff_le_prob (d+1) x hx
  have hAx : A≤2*x := by linarith only [hAp,prob_le_z x hx.le]
  have hBx : B≤2*(Z:ℝ)^(2*w) := by
    linarith only [coeff_le_prob d (x^2) (sq_pos_of_pos hx),prob_le_z (x^2) (sq_nonneg x),hX2]
  have hq := q_valid w x hx
  have hr0 : 0≤R := mul_nonneg (rho_nonneg x) (by linarith [hq.1])
  have hr1 : R<1 := hq.2
  have hden : 0<1-R := sub_pos.mpr hr1
  have hsat : 2*probability x/(1-R)≤fac w*(1+x) := saturating_ratio w x hx
  have hf : 0≤fac w := by unfold fac; split <;> norm_num
  have hsat' : A/(1-R)≤fac w*(1+(Z:ℝ)^w) :=
    (div_le_div_of_nonneg_right hAp hden.le).trans
      (hsat.trans (mul_le_mul_of_nonneg_left (by linarith only [hXZ]) hf))
  have h1 : A*(R/(1-R))≤fac w*(1+(Z:ℝ)^w) := by
    have h := mul_le_mul_of_nonneg_left hr1.le (div_nonneg hA hden.le)
    have he : A*(R/(1-R))=(A/(1-R))*R := by ring
    rw [he]
    linarith only [h,hsat']
  have h2 : A*((1+R)/(1-R))≤2*fac w*(1+(Z:ℝ)^w) := by
    have h := mul_le_mul_of_nonneg_left (show 1+R≤2 by linarith)
      (div_nonneg hA hden.le)
    have he : A*((1+R)/(1-R))=(A/(1-R))*(1+R) := by ring
    rw [he]
    linarith only [h,hsat']
  have hmR : (m:ℝ)*(w:ℝ)≤(M:ℝ) := by exact_mod_cast hm
  have hzpow : x≤z*(Z:ℝ)^(w-1) := by
    calc
      x = z*z^(w-1) := by
        dsimp [x]
        rw [← pow_succ',Nat.sub_add_cancel hw]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hZ _) hz.le
  have hcap : (w:ℝ)*A*(m:ℝ)≤((M:ℝ)*z)*(2*(Z:ℝ)^(w-1)) := by
    have h := mul_le_mul_of_nonneg_left hAx (show 0≤(w:ℝ)*(m:ℝ) by positivity)
    have hh := mul_le_mul_of_nonneg_right hmR hx.le
    have hz' := mul_le_mul_of_nonneg_left hzpow (show 0≤(M:ℝ) by positivity)
    nlinarith only [h,hh,hz']
  have hm1 : (w:ℝ)*A*capMean m R ≤ min ((w:ℝ)*fac w*(1+(Z:ℝ)^w))
      (((M:ℝ)*z)*(2*(Z:ℝ)^(w-1))) := by
    apply le_min
    · unfold capMean
      have h := mul_le_mul_of_nonneg_left (min_le_right (m:ℝ) (R/(1-R)))
        (mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) hA)
      have hh := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) w)
      nlinarith only [h,hh]
    · unfold capMean
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) hA)).trans hcap
  have hm2 : (w:ℝ)*A*capRelative m R ≤ min (2*(w:ℝ)*fac w*(1+(Z:ℝ)^w))
      (((M:ℝ)*z)*(2*(Z:ℝ)^(w-1))) := by
    apply le_min
    · unfold capRelative
      have h := mul_le_mul_of_nonneg_left (min_le_right (m:ℝ) ((1+R)/(1-R)))
        (mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) hA)
      have hh := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) w)
      nlinarith only [h,hh]
    · unfold capRelative
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) hA)).trans hcap
  have hb := mul_le_mul_of_nonneg_left hBx (Nat.cast_nonneg (α:=ℝ) w)
  unfold fac at hm1 hm2
  unfold rowLE sourceRow realRow capRow
  push_cast
  have hfac : (↑(if w=1 then (32/31:ℚ) else 1):ℝ) =
      if w=1 then (32/31:ℝ) else 1 := by split <;> norm_num
  rw [hfac]
  change (w:ℝ)*stepU d m x (qAt w x)≤_ ∧
    (w:ℝ)*stepV d m x (qAt w x)≤_ ∧ (w:ℝ)*B≤_
  unfold stepU stepV
  change (w:ℝ)*(A*capMean m R+B)≤_ ∧
    (w:ℝ)*(A*capRelative m R+2*B)≤_ ∧ _
  exact ⟨by nlinarith only [hm1,hb],by nlinarith only [hm2,hb],by nlinarith only [hb]⟩

/-- Enumerate the true signed Bellman rows, with the original row floors. -/
def literalRows : ℕ → ℕ → ℝ → ℕ → List RRow
  | 0,_,_,_ => []
  | d+1,m,z,w => sourceRow d m w (z^w)::literalRows d (m/2) z (2*w)

lemma literal_good (d m w : ℕ) (z : ℝ) (hz : 0<z) (hz1 : z≤1) :
    goodRows (literalRows d m z w) := by
  induction d generalizing m w with
  | zero => simp [literalRows,goodRows]
  | succ d ih =>
    intro r hr
    rcases List.mem_cons.mp hr with he|ht
    · subst r
      exact sourceRow_good d m w (z^w) (pow_pos hz _) (pow_le_one₀ hz.le hz1)
    · exact ih (m/2) (2*w) r ht

lemma tilt_next (z : ℝ) (w : ℕ) : z^(2*w)=(z^w)^2 := by
  rw [mul_comm 2 w,pow_mul]
lemma q_child (w : ℕ) (z : ℝ) (_hw : 1≤w) : qAt (2*w) z=1 := by
  simp [qAt,show 2*w≠1 by omega]

lemma literal_sumU (d m w : ℕ) (z : ℝ) (hw : 2≤w) :
    sumU (literalRows d m z w)=(w:ℝ)*meanCap d m (z^w) := by
  induction d generalizing m w with
  | zero => simp [literalRows,sumU,meanCap]
  | succ d ih =>
    simp only [literalRows,sumU,sourceRow,meanCap]
    rw [ih (m/2) (2*w) (by omega),tilt_next,
      show qAt w (z^w)=1 by simp [qAt,show w≠1 by omega]]
    push_cast
    ring

private lemma scale_max (w x : ℝ) (hw : 0≤w) :
    max 0 (w*x)=w*max 0 x := by
  by_cases hx : x≤0
  · rw [max_eq_left hx,max_eq_left (mul_nonpos_of_nonneg_of_nonpos hw hx),mul_zero]
  · have hx' := le_of_not_ge hx
    rw [max_eq_right hx',max_eq_right (mul_nonneg hw hx')]

/-- Exact unrolling of the signed Bellman recursion. -/
theorem literal_score (d m w : ℕ) (z S : ℝ) (hw : 1≤w) :
    score (literalRows d m z w) ((w:ℝ)*S)=
      (w:ℝ)^2*extra d m (z^w) (qAt w (z^w)) S := by
  induction d generalizing m w S with
  | zero => simp [literalRows,score,extra]
  | succ d ih =>
    simp only [literalRows,score,sourceRow,extra]
    rw [literal_sumU d (m/2) (2*w) z (by omega),tilt_next]
    have h := ih (m/2) (2*w) (S/2) (by omega)
    rw [tilt_next,q_child w _ hw] at h
    have he : ((2*w:ℕ):ℝ)*(S/2)=(w:ℝ)*S := by push_cast; ring
    rw [← he,h]
    push_cast
    have hh : (w:ℝ)*stepV d m (z^w) (qAt w (z^w))+
        2*(2*(w:ℝ)*meanCap d (m/2) ((z^w)^2))-2*(2*(w:ℝ)*(S/2)) =
        (w:ℝ)*(stepV d m (z^w) (qAt w (z^w))+4*meanCap d (m/2) ((z^w)^2)-2*S) := by ring
    rw [hh,scale_max _ _ (Nat.cast_nonneg _)]
    ring

lemma correction_nonneg (d m : ℕ) (z : ℝ) (hz : 0<z) (hz1 : z≤1) :
    0≤correction d m z := by
  induction d generalizing m z with
  | zero => simp [correction]
  | succ d ih =>
    have hzz : z^2≤1 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1),hz1]
    exact add_nonneg (mul_nonneg (by norm_num) (ih (m/2) (z^2) (sq_pos_of_pos hz) hzz))
      (mul_nonneg (carryCoeff_nonneg d (z^2) (sq_pos_of_pos hz) hzz) (Nat.cast_nonneg _))

theorem correction_le_rows (d m w : ℕ) (z : ℝ) (hz : 0<z) (hz1 : z≤1) :
    (w:ℝ)*correction d m (z^w)≤sumB (literalRows d m z w) := by
  induction d generalizing m w with
  | zero => simp [correction,literalRows,sumB]
  | succ d ih =>
    have ht := ih (m/2) (2*w)
    rw [tilt_next] at ht
    have hB := carryCoeff_nonneg d ((z^w)^2) (sq_pos_of_pos (pow_pos hz _))
      (pow_le_one₀ (pow_nonneg hz.le _) (pow_le_one₀ hz.le hz1))
    have hp : ((m%2:ℕ):ℝ)≤1 := by exact_mod_cast (show m%2≤1 by omega)
    have hmul := mul_le_mul_of_nonneg_right hp (mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) hB)
    simp only [correction,literalRows,sumB,sourceRow]
    push_cast at ht
    nlinarith only [ht,hmul]

def prefixRows : ℕ → ℕ → ℕ → ℝ → ℕ → List RRow
  | 0,_,_,_,_ => []
  | k+1,d,m,z,w => sourceRow (d+k) m w (z^w)::prefixRows k d (m/2) z (2*w)
def capList (Z : ℚ) : ℕ → ℕ → List QRow
  | 0,_ => []
  | k+1,w => capRow Z w::capList Z k (2*w)

theorem literal_split (k d m w : ℕ) (z : ℝ) :
    literalRows (d+k) m z w =
      prefixRows k d m z w++literalRows d (m/2^k) z (2^k*w) := by
  induction k generalizing m w with
  | zero => simp [prefixRows]
  | succ k ih =>
    rw [show d+(k+1)=d+k+1 by omega]
    simp only [literalRows,prefixRows,List.cons_append]
    rw [ih (m/2) (2*w)]
    simp [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm,Nat.mul_assoc]

theorem prefix_dom (k d m M w : ℕ) (z : ℝ) (Z : ℚ)
    (hw : 1≤w) (hm : m*w≤M) (hz : 0<z) (hZ : z≤(Z:ℝ)) (hZ1 : (Z:ℝ)≤1/3) :
    List.Forall₂ rowLE (prefixRows k d m z w)
      ((capList Z k w).map (fun r => realRow r ((M:ℝ)*z))) := by
  induction k generalizing m w with
  | zero => exact .nil
  | succ k ih =>
    have hh : (m/2)*(2*w)≤M := by
      calc
        _ = (m/2*2)*w := by ring
        _ ≤ m*w := Nat.mul_le_mul_right _ (by omega)
        _ ≤ M := hm
    exact .cons (sourceRow_le (d+k) m M w z Z hw hm hz hZ hZ1)
      (ih (m/2) (2*w) (by omega) hh)

lemma prefix_good (k d m w : ℕ) (z : ℝ) (hz : 0<z) (hz1 : z≤1) :
    goodRows (prefixRows k d m z w) := by
  induction k generalizing m w with
  | zero => simp [prefixRows,goodRows]
  | succ k ih =>
    intro r hr
    rcases List.mem_cons.mp hr with he|ht
    · subst r
      exact sourceRow_good (d+k) m w (z^w) (pow_pos hz _) (pow_le_one₀ hz.le hz1)
    · exact ih (m/2) (2*w) r ht

def tailPay (w : ℕ) : ℝ := (w:ℝ)*(1/3:ℝ)^(w/2)
lemma tailPay_nonneg (w : ℕ) : 0≤tailPay w := by
  unfold tailPay
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num : (0:ℝ)≤1/3) _)
lemma min_sq_le (x y : ℝ) (hx : 0≤x) (hy : 0≤y) : (min x y)^2≤x*y := by
  by_cases h : x≤y
  · rw [min_eq_left h]
    nlinarith only [mul_le_mul_of_nonneg_left h hx]
  · have h' := le_of_not_ge h
    rw [min_eq_right h']
    nlinarith only [mul_le_mul_of_nonneg_right h' hy]

/-- Local tail payment using min(a,b)^2<=ab. This retains the finite
capacity even when the number of nonempty dyadic layers is unbounded. -/
theorem tail_row (w : ℕ) (T : ℝ) (hw : 64≤w) (he : w%2=0) (hT : 7≤T) :
    let r := realRow (capRow (1/3) w) (T^2)
    r.u≤3*tailPay w*T ∧ r.v≤5*tailPay w*T ∧ r.b≤2*tailPay w := by
  let R : ℝ := 1/3
  let P := R^(w/2)
  have hR0 : 0≤R := by norm_num [R]
  have hR1 : R≤1 := by norm_num [R]
  have hP : 0≤P := pow_nonneg hR0 _
  have hP1 : P≤1 := pow_le_one₀ hR0 hR1
  have hpow : R^w=P^2 := by
    dsimp [P]
    rw [← pow_mul,show w/2*2=w by omega]
  have hprev : R^(w-1)=3*P^2 := by
    have h : R^w=R^(w-1)*R := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤w)]
    rw [hpow] at h
    dsimp [R] at h ⊢
    linarith only [h]
  have hpow2 : R^(2*w)≤P := by
    dsimp [P]
    exact pow_le_pow_of_le_one hR0 hR1 (by omega)
  have hwR : (64:ℝ)≤w := by exact_mod_cast hw
  have hS : (w:ℝ)*(1+R^w)≤2*(w:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ hR0 hR1 (n:=w)) (Nat.cast_nonneg (α:=ℝ) w)]
  let A := (w:ℝ)*(1+R^w)
  let B := T^2*(2*R^(w-1))
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hp1 : A*B≤(2*(w:ℝ)*P*T)^2 := by
    have h := mul_le_mul_of_nonneg_right hS hB
    have hsq : 3*(w:ℝ)≤(w:ℝ)^2 := by
      nlinarith only [mul_nonneg (show 0≤(w:ℝ) by positivity) (show 0≤(w:ℝ)-3 by linarith)]
    have hh := mul_le_mul_of_nonneg_right hsq (show 0≤4*P^2*T^2 by positivity)
    dsimp [A,B] at h ⊢
    rw [hprev] at h ⊢
    nlinarith only [h,hh]
  have hp2 : (2*A)*B≤(3*(w:ℝ)*P*T)^2 := by
    have h := mul_le_mul_of_nonneg_right hS hB
    have hsq : 24*(w:ℝ)≤9*(w:ℝ)^2 := by
      nlinarith only [mul_nonneg (show 0≤(w:ℝ) by positivity) (show 0≤9*(w:ℝ)-24 by linarith)]
    have hh := mul_le_mul_of_nonneg_right hsq (show 0≤P^2*T^2 by positivity)
    dsimp [A,B] at h ⊢
    rw [hprev] at h ⊢
    nlinarith only [h,hh]
  have hu : min A B≤2*(w:ℝ)*P*T :=
    (sq_le_sq₀ (le_min hA hB) (by positivity)).mp ((min_sq_le A B hA hB).trans hp1)
  have hv : min (2*A) B≤3*(w:ℝ)*P*T :=
    (sq_le_sq₀ (le_min (by positivity) hB) (by positivity)).mp
      ((min_sq_le (2*A) B (by positivity) hB).trans hp2)
  have hb : 2*(w:ℝ)*R^(2*w)≤2*tailPay w := by
    simpa [tailPay,P,R,mul_assoc] using mul_le_mul_of_nonneg_left hpow2 (show 0≤2*(w:ℝ) by positivity)
  have hh : 2*tailPay w≤tailPay w*T := by
    have h := mul_le_mul_of_nonneg_left (show (2:ℝ)≤T by linarith) (show 0≤tailPay w by
      unfold tailPay
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num : (0:ℝ)≤1/3) _))
    linarith only [h]
  simp only [realRow,capRow,ite_eq_right (show w≠1 by omega),mul_one]
  push_cast
  dsimp [A,B,R] at hu hv
  change min ((w:ℝ)*(1+(1/3:ℝ)^w)) (T^2*(2*(1/3:ℝ)^(w-1)))+2*(w:ℝ)*(1/3:ℝ)^(2*w)≤_ ∧
    min (2*(w:ℝ)*(1+(1/3:ℝ)^w)) (T^2*(2*(1/3:ℝ)^(w-1)))+2*(2*(w:ℝ)*(1/3:ℝ)^(2*w))≤_ ∧ _
  exact ⟨by dsimp [tailPay,P,R] at hu hh hb ⊢; linarith only [hu,hh,hb],
    by
      dsimp [tailPay,P,R] at hv hh hb ⊢
      have hb2 := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤2)
      have hh2 := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)
      rw [show 2*((w:ℝ)*(1+(1/3:ℝ)^w))=2*(w:ℝ)*(1+(1/3:ℝ)^w) by ring] at hv
      have hadd := hb2.trans hh2
      exact (add_le_add hv hadd).trans_eq (by ring),hb⟩

lemma tailPay_contract (w : ℕ) (hw : 64≤w) (he : w%2=0) :
    tailPay (2*w)≤tailPay w/2 := by
  let P : ℝ := (1/3:ℝ)^(w/2)
  have hp : 0≤P := by positivity
  have hp4 : P≤1/4 := by
    have h : P≤(1/3:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at h
    linarith
  have hpow : (1/3:ℝ)^w=P^2 := by
    dsimp [P]
    rw [←pow_mul,show w/2*2=w by omega]
  unfold tailPay
  rw [show 2*w/2=w by omega,hpow]
  push_cast
  have h := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) hp) (sub_nonneg.mpr hp4)
  nlinarith only [h]

theorem tail_sums (d m M w : ℕ) (z T : ℝ)
    (hw : 64≤w) (he : w%2=0) (hm : m*w≤M)
    (hz : 0<z) (hz1 : z≤1/3) (hT : 7≤T) (hN : (M:ℝ)*z=T^2) :
    sumU (literalRows d m z w)≤6*tailPay w*T ∧
    sumV (literalRows d m z w)≤10*tailPay w*T ∧
    sumB (literalRows d m z w)≤4*tailPay w := by
  induction d generalizing m w with
  | zero =>
    simp only [literalRows,sumU,sumV,sumB]
    have hp := tailPay_nonneg w
    exact ⟨mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤6) hp) (show 0≤T by linarith),
      mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤10) hp) (show 0≤T by linarith),
      mul_nonneg (by norm_num : (0:ℝ)≤4) hp⟩
  | succ d ih =>
    have hcap : (m/2)*(2*w)≤M := by
      calc
        _ = (m/2*2)*w := by ring
        _ ≤ m*w := Nat.mul_le_mul_right _ (by omega)
        _ ≤ M := hm
    have hi := ih (m/2) (2*w) (by omega) (by omega) hcap
    have hrow := sourceRow_le d m M w z (1/3) (by omega) hm hz (by simpa using hz1) (by norm_num)
    rw [hN] at hrow
    have ht := tail_row w T hw he hT
    have hc := tailPay_contract w hw he
    have hct := mul_le_mul_of_nonneg_right hc (show 0≤T by linarith)
    simp only [literalRows,sumU,sumV,sumB]
    exact ⟨by linarith only [hrow.1,ht.1,hi.1,hct],
      by linarith only [hrow.2.1,ht.2.1,hi.2.1,hct],
      by linarith only [hrow.2.2,ht.2.2,hi.2.2,hc]⟩

lemma six_tail (d m : ℕ) (z T : ℝ) (hz : 0<z) (hz1 : z≤1/3)
    (hT : 7≤T) (hN : (m:ℝ)*z=T^2) :
    sumU (literalRows d (m/64) z 64)≤T/10^12 ∧
    sumV (literalRows d (m/64) z 64)≤T/10^12 ∧
    sumB (literalRows d (m/64) z 64)≤1/10^12 := by
  have h := tail_sums d (m/64) m 64 z T (by decide) (by decide) (by omega) hz hz1 hT hN
  have h1 : 6*tailPay 64≤(1:ℝ)/10^12 := by norm_num [tailPay]
  have h2 : 10*tailPay 64≤(1:ℝ)/10^12 := by norm_num [tailPay]
  have h3 : 4*tailPay 64≤(1:ℝ)/10^12 := by norm_num [tailPay]
  exact ⟨h.1.trans (by linarith only [mul_le_mul_of_nonneg_right h1 (show 0≤T by linarith)]),
    h.2.1.trans (by linarith only [mul_le_mul_of_nonneg_right h2 (show 0≤T by linarith)]),
    h.2.2.trans h3⟩

lemma sumB_cast (rs : List QRow) (N : ℝ) :
    sumB (rs.map (fun r => realRow r N))=(((rs.map QRow.b).sum:ℚ):ℝ) := by
  induction rs with
  | nil => simp [sumB]
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,sumB,Rat.cast_add]
    rw [ih]
    rfl

lemma capU_le (Z : ℚ) (w : ℕ) (N : ℝ) (hw : 1≤w)
    (hZ : 0≤(Z:ℝ)) (hZ1 : (Z:ℝ)≤1/3) :
    (realRow (capRow Z w) N).u≤3*(w:ℝ) := by
  have hpow : (Z:ℝ)^w≤1 := pow_le_one₀ hZ (by linarith)
  have hpow2 : (Z:ℝ)^(2*w)≤1/9 := by
    calc
      _ ≤ (Z:ℝ)^2 := pow_le_pow_of_le_one hZ (by linarith) (by omega)
      _ ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hZ hZ1 _
      _ = _ := by norm_num
  have hf : ((if w=1 then (32/31:ℚ) else 1):ℝ)≤32/31 := by split <;> norm_num
  have hf0 : 0≤((if w=1 then (32/31:ℚ) else 1):ℝ) := by split <;> norm_num
  simp only [realRow,capRow]
  push_cast
  have hfcast : (↑(if w=1 then (32/31:ℚ) else 1):ℝ) =
      if w=1 then (32/31:ℝ) else 1 := by split <;> norm_num
  rw [hfcast]
  have h := min_le_left ((w:ℝ)*((if w=1 then (32/31:ℚ) else 1):ℝ)*(1+(Z:ℝ)^w))
    (N*(2*(Z:ℝ)^(w-1)))
  have hh := mul_le_mul hf (show 1+(Z:ℝ)^w≤2 by linarith) (by positivity) (by norm_num : (0:ℝ)≤32/31)
  have hhh := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) w)
  have h4 := mul_le_mul_of_nonneg_left hpow2 (show 0≤2*(w:ℝ) by positivity)
  nlinarith only [h,hhh,h4]
lemma sixU (Z : ℚ) (N : ℝ) (hZ : 0≤(Z:ℝ)) (hZ1 : (Z:ℝ)≤1/3) :
    sumU ((rows Z).map (fun r => realRow r N))≤189 := by
  have h1 := capU_le Z 1 N (by decide) hZ hZ1
  have h2 := capU_le Z 2 N (by decide) hZ hZ1
  have h4 := capU_le Z 4 N (by decide) hZ hZ1
  have h8 := capU_le Z 8 N (by decide) hZ hZ1
  have h16 := capU_le Z 16 N (by decide) hZ hZ1
  have h32 := capU_le Z 32 N (by decide) hZ hZ1
  simp only [rows,strides,List.map_cons,List.map_nil,sumU]
  norm_num at h1 h2 h4 h8 h16 h32
  linarith only [h1,h2,h4,h8,h16,h32]

/-- All-depth source Bellman cap on a physical tilt cell. The only
hypotheses are the actual domain conditions. -/
theorem actual_cell_square (d m j : ℕ) (z : ℝ)
    (hm : 2048≤m) (hj : j<32)
    (hz : 0<z) (hl : (j:ℝ)/96≤z) (hu : z≤((j+1:ℕ):ℝ)/96)
    (hN : 49≤(m:ℝ)*z) :
    jointExpect (d+6) m m 0 z
      (fun l => polarQ z^(l 0)*(meanLoss (d+6) z l-1)^2) ≤
      (32/31:ℝ)*(squaredBudget j:ℝ)*((m:ℝ)*z) := by
  let Z := right j
  let N := (m:ℝ)*z
  let T := Real.sqrt N
  let xs := prefixRows 6 d m z 1
  let ys := literalRows d (m/64) z 64
  let cap := (rows Z).map (fun r => realRow r N)
  let S := 1+correction (d+6) m z
  have hZ : z≤(Z:ℝ) := by simpa [Z,right] using hu
  have hZ1 : (Z:ℝ)≤1/3 := by
    unfold Z right
    push_cast
    have hj' : (j:ℝ)+1≤32 := by exact_mod_cast (show j+1≤32 by omega)
    calc
      _ ≤ (32:ℝ)/96 := div_le_div_of_nonneg_right hj' (by norm_num)
      _ = 1/3 := by norm_num
  have hz1 : z≤1/3 := hZ.trans hZ1
  have hZ0 : 0≤(Z:ℝ) := hz.le.trans hZ
  have hN0 : 0<N := by dsimp [N]; linarith
  have hTsq : T^2=N := Real.sq_sqrt hN0.le
  have hT : 7≤T := by
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0<7+T by dsimp [T]; positivity)
    dsimp [N] at hTsq
    nlinarith only [hh,hTsq,hN]
  have hs := literal_split 6 d m 1 z
  change literalRows (d+6) m z 1=xs++ys at hs
  have hdom := prefix_dom 6 d m m 1 z Z (by decide) (by simp) hz hZ hZ1
  change List.Forall₂ rowLE xs cap at hdom
  have hx : goodRows xs := prefix_good 6 d m 1 z hz (by linarith)
  have hy : goodRows ys := literal_good d (m/64) 64 z hz (by linarith)
  have htail := six_tail d m z T hz hz1 hT hTsq.symm
  have hU : sumU xs≤40*T := by
    have hh := (sumU_mono hdom).trans (sixU Z N hZ0 hZ1)
    linarith only [hh,hT]
  have hC := correction_le_rows (d+6) m 1 z hz (by linarith)
  simp only [Nat.cast_one,pow_one,one_mul,hs,sumB_append] at hC
  have hB := sumB_mono hdom
  have hS : 1≤S := by dsimp [S]; linarith only [correction_nonneg (d+6) m z hz (by linarith)]
  have hC' : S≤1+(correctionCap Z:ℝ) := by
    rw [sumB_cast] at hB
    unfold correctionCap
    rw [Rat.cast_add]
    dsimp [S]
    linarith only [hB,hC,htail.2.2]
  have hpay := tail_payment xs ys S (correctionCap Z:ℝ) T hx hy hS hC' hT hU htail.1 htail.2.1
  have hscore := literal_score (d+6) m 1 z S (by decide)
  simp only [Nat.cast_one,pow_one,one_mul,one_pow,hs,qAt,ite_true] at hscore
  have hsm := score_mono hdom hx 1 1 le_rfl
  have hbase : (countBase j:ℝ)≤N := by
    unfold countBase
    push_cast
    apply max_le
    · exact hN
    · have hmR : (2048:ℝ)≤m := by exact_mod_cast hm
      have h1 := mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ)≤2048)
      have h2 := mul_le_mul_of_nonneg_right hmR hz.le
      dsimp [N]
      linarith only [h1,h2]
  have hmesh := physical_mesh j N hbase
  have hmesh' := (div_le_iff₀ hN0).mp (show
    realNum (correctionCap Z) N (rows Z)/N≤(squaredBudget j:ℝ)-1/10^9 by
      dsimp [Z] at *
      linarith only [hmesh])
  have htotal : S^2+extra (d+6) m z (polarQ z) S≤(squaredBudget j:ℝ)*N := by
    rw [←hscore]
    unfold realNum at hmesh'
    change (1+(correctionCap Z:ℝ))^2+score cap 1≤_ at hmesh'
    nlinarith only [hpay,hsm,hmesh',hTsq]
  have hq := q_valid 1 z hz
  simp only [qAt,ite_true] at hq
  have h := actual_root_weighted_square (d+5) m z (polarQ z) 1 hz (by linarith)
    (by linarith [hq.1]) hq.2
  change _≤rootMass m m 0 z (polarQ z)*(S^2+extra (d+6) m z (polarQ z) S) at h
  have hmass := (rootMass_le m m 0 z (polarQ z) le_rfl hz hq.1 hq.2).trans (root_mass_ratio z hz)
  have hmass0 : 0≤rootMass m m 0 z (polarQ z) := by
    unfold rootMass
    apply div_nonneg
    · unfold weighted
      apply Finset.sum_nonneg
      intro i _
      exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith [hq.1]) _) (excessWeight_nonneg m m 0 z hz.le i)) (by norm_num)
    · exact (normalizer_pos m m 0 le_rfl z hz.le).le
  have hsq0 : 0≤S^2+extra (d+6) m z (polarQ z) S := by
    rw [←hscore]
    have hg := literal_good (d+6) m 1 z hz (by linarith)
    rw [hs] at hg
    exact add_nonneg (sq_nonneg _) (score_nonneg _ _ hg)
  have hB0 : 0≤(squaredBudget j:ℝ)*N := hsq0.trans htotal
  have hh := mul_le_mul hmass htotal hsq0 (by norm_num : (0:ℝ)≤32/31)
  dsimp [N] at hh
  nlinarith only [h,hh]

end
end Swarm.BBFM7.BellmanSource
