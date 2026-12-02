import Swarm.Contributions.BBFM7SignedCarryBellman
import Swarm.Contributions.BBFM7BellmanSourceCountCore

/-! Actual source rows and summable dyadic tail from #480,
without its count mesh or hardwired tilt cells. -/
namespace Swarm.BBFM7.BellmanSourceCore
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open SignedCarryBellman BellmanSourceCountCore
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
  unfold polarQ
  let D := 1-(1-rho z)/32
  change 1-rho z*(1/D)=(31/32:ℝ)*(1-rho z)/D
  calc
    1-rho z*(1/D)=(D-rho z)/D := by
      have hdD : D≠0 := hd.ne'
      rw [eq_div_iff hdD]
      ring_nf
      rw [mul_inv_cancel_right₀ hdD (rho z)]
    _=(31/32:ℝ)*(1-rho z)/D := by congr 1; dsimp [D]; ring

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
  · simpa [qAt,hw] using rho_lt_one z hz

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
    rw [two_prob z hz]
    field_simp [sub_ne_zero.mpr (ne_of_gt (rho_lt_one z hz))]
    linarith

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

lemma sourceRow_good (d m w : ℕ) (z : ℝ) (hz : 0<z) (hz1 : z ≤ 1) :
    good (sourceRow d m w z) := by
  have hq := q_valid w z hz
  have hzz : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1),hz1]
  have hB := carryCoeff_nonneg d (z^2) (sq_pos_of_pos hz) hzz
  have hA := carryCoeff_nonneg (d+1) z hz hz1
  have hV : 0 ≤ capRelative m (rho z*qAt w z) :=
    le_min (Nat.cast_nonneg _) (div_nonneg (by
      linarith only [mul_nonneg (rho_nonneg z) (show 0 ≤ qAt w z by linarith [hq.1])])
      (sub_nonneg.mpr hq.2.le))
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (stepU_nonneg d m z _ hz hz1 (by linarith [hq.1]) hq.2),
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hA hV) (by positivity)),
    mul_nonneg (Nat.cast_nonneg _) hB⟩

/-- Local physical row cap, retaining finite capacity and geometric
saturation separately. This is the source-to-cell inequality. -/
theorem sourceRow_le (d m M w : ℕ) (z : ℝ) (Z : ℚ)
    (hw : 1 ≤ w) (hm : m*w ≤ M) (hz : 0<z) (hZ : z ≤ (Z:ℝ))
    (hZ1 : (Z:ℝ) ≤ 1/3) :
    rowLE (sourceRow d m w (z^w)) (realRow (capRow Z w) ((M:ℝ)*z)) := by
  let x := z^w
  let A := carryCoeff (d+1) x
  let B := carryCoeff d (x^2)
  let R := rho x*qAt w x
  have hz1 : z ≤ 1 := by linarith
  have hx : 0<x := pow_pos hz _
  have hx1 : x ≤ 1 := by
    dsimp [x]
    exact pow_le_one₀ hz.le hz1
  have hZ0 : 0 ≤ (Z:ℝ) := hz.le.trans hZ
  have hXZ : x ≤ (Z:ℝ)^w := pow_le_pow_left₀ hz.le hZ _
  have hX2 : x^2 ≤ (Z:ℝ)^(2*w) := by
    rw [mul_comm 2 w,pow_mul]
    exact pow_le_pow_left₀ hx.le hXZ 2
  have hB : 0 ≤ B := carryCoeff_nonneg d (x^2) (sq_pos_of_pos hx) (by
    nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hx1),hx1])
  have hA : 0 ≤ A := carryCoeff_nonneg (d+1) x hx hx1
  have hAp : A ≤ 2*probability x := coeff_le_prob (d+1) x hx
  have hAx : A ≤ 2*x := by linarith only [hAp,prob_le_z x hx.le]
  have hBx : B ≤ 2*(Z:ℝ)^(2*w) := by
    linarith only [coeff_le_prob d (x^2) (sq_pos_of_pos hx),prob_le_z (x^2) (sq_nonneg x),hX2]
  have hq := q_valid w x hx
  have hr0 : 0 ≤ R := mul_nonneg (rho_nonneg x) (by linarith [hq.1])
  have hr1 : R<1 := hq.2
  have hden : 0<1-R := sub_pos.mpr hr1
  have hsat : 2*probability x/(1-R) ≤ fac w*(1+x) := saturating_ratio w x hx
  have hf : 0 ≤ fac w := by unfold fac; split <;> norm_num
  have hsat' : A/(1-R) ≤ fac w*(1+(Z:ℝ)^w) :=
    (div_le_div_of_nonneg_right hAp hden.le).trans
      (hsat.trans (mul_le_mul_of_nonneg_left (by linarith only [hXZ]) hf))
  have h1 : A*(R/(1-R)) ≤ fac w*(1+(Z:ℝ)^w) := by
    have h := mul_le_mul_of_nonneg_left hr1.le (div_nonneg hA hden.le)
    have he : A*(R/(1-R))=(A/(1-R))*R := by ring
    rw [he]
    linarith only [h,hsat']
  have h2 : A*((1+R)/(1-R)) ≤ 2*fac w*(1+(Z:ℝ)^w) := by
    have h := mul_le_mul_of_nonneg_left (show 1+R ≤ 2 by linarith)
      (div_nonneg hA hden.le)
    have he : A*((1+R)/(1-R))=(A/(1-R))*(1+R) := by ring
    rw [he]
    linarith only [h,hsat']
  have hmR : (m:ℝ)*(w:ℝ) ≤ (M:ℝ) := by exact_mod_cast hm
  have hzpow : x ≤ z*(Z:ℝ)^(w-1) := by
    calc
      x = z*z^(w-1) := by
        dsimp [x]
        rw [← pow_succ',Nat.sub_add_cancel hw]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hZ _) hz.le
  have hcap : (w:ℝ)*A*(m:ℝ) ≤ ((M:ℝ)*z)*(2*(Z:ℝ)^(w-1)) := by
    have h := mul_le_mul_of_nonneg_left hAx (show 0 ≤ (w:ℝ)*(m:ℝ) by positivity)
    have hh := mul_le_mul_of_nonneg_right hmR hx.le
    have hz' := mul_le_mul_of_nonneg_left hzpow (show 0 ≤ (M:ℝ) by positivity)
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
      have hm := mul_le_mul_of_nonneg_left (min_le_left (m:ℝ) (R/(1-R))) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) hA)
      nlinarith only [hm,hcap]
  have hm2 : (w:ℝ)*A*capRelative m R ≤ min (2*(w:ℝ)*fac w*(1+(Z:ℝ)^w))
      (((M:ℝ)*z)*(2*(Z:ℝ)^(w-1))) := by
    apply le_min
    · unfold capRelative
      have h := mul_le_mul_of_nonneg_left (min_le_right (m:ℝ) ((1+R)/(1-R)))
        (mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) hA)
      have hh := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) w)
      nlinarith only [h,hh]
    · unfold capRelative
      have hm := mul_le_mul_of_nonneg_left (min_le_left (m:ℝ) ((1+R)/(1-R))) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) w) hA)
      nlinarith only [hm,hcap]
  have hb := mul_le_mul_of_nonneg_left hBx (Nat.cast_nonneg (α:=ℝ) w)
  have hfac : (((if w=1 then (32/31:ℚ) else (1:ℚ)) : ℚ) : ℝ)=fac w := by
    unfold fac
    split <;> norm_num
  unfold rowLE sourceRow realRow capRow
  push_cast
  rw [hfac]
  change (w:ℝ)*stepU d m x (qAt w x) ≤ _ ∧
    (w:ℝ)*stepV d m x (qAt w x) ≤ _ ∧ (w:ℝ)*B ≤ _
  unfold stepU stepV
  change (w:ℝ)*(A*capMean m R+B) ≤ _ ∧
    (w:ℝ)*(A*capRelative m R+2*B) ≤ _ ∧ _
  exact ⟨by nlinarith only [hm1,hb],by nlinarith only [hm2,hb],by nlinarith only [hb]⟩

/-- Enumerate the true signed Bellman rows, with the original row floors. -/
def literalRows : ℕ → ℕ → ℝ → ℕ → List RRow
  | 0,_,_,_ => []
  | d+1,m,z,w => sourceRow d m w (z^w)::literalRows d (m/2) z (2*w)

lemma literal_good (d m w : ℕ) (z : ℝ) (hz : 0<z) (hz1 : z ≤ 1) :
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
lemma q_child (w : ℕ) (z : ℝ) (_hw : 1 ≤ w) : qAt (2*w) z=1 := by
  simp [qAt,show 2*w≠1 by omega]

lemma literal_sumU (d m w : ℕ) (z : ℝ) (hw : 2 ≤ w) :
    sumU (literalRows d m z w)=(w:ℝ)*meanCap d m (z^w) := by
  induction d generalizing m w with
  | zero => simp [literalRows,sumU,meanCap]
  | succ d ih =>
    simp only [literalRows,sumU,sourceRow,meanCap]
    rw [ih (m/2) (2*w) (by omega),tilt_next,
      show qAt w (z^w)=1 by simp [qAt,show w≠1 by omega]]
    push_cast
    ring

private lemma scale_max (w x : ℝ) (hw : 0 ≤ w) :
    max 0 (w*x)=w*max 0 x := by
  by_cases hx : x ≤ 0
  · rw [max_eq_left hx,max_eq_left (mul_nonpos_of_nonneg_of_nonpos hw hx),mul_zero]
  · have hx' := le_of_not_ge hx
    rw [max_eq_right hx',max_eq_right (mul_nonneg hw hx')]

/-- Exact unrolling of the signed Bellman recursion. -/
theorem literal_score (d m w : ℕ) (z S : ℝ) (hw : 1 ≤ w) :
    score (literalRows d m z w) ((w:ℝ)*S)=
      (w:ℝ)^2*extra d m (z^w) (qAt w (z^w)) S := by
  induction d generalizing m w S with
  | zero => simp [literalRows,score,extra]
  | succ d ih =>
    simp only [literalRows,score,sourceRow,extra]
    rw [literal_sumU d (m/2) (2*w) z (by omega),tilt_next]
    have h := ih (m/2) (2*w) (S/2) (by omega)
    rw [tilt_next,q_child w _ hw] at h
    have he : (2*(w:ℝ))*(S/2)=(w:ℝ)*S := by ring
    push_cast at h
    rw [← he,h]
    push_cast
    rw [he]
    have hh : (w:ℝ)*stepV d m (z^w) (qAt w (z^w))+
        2*(2*(w:ℝ)*meanCap d (m/2) ((z^w)^2))-2*((w:ℝ)*S) =
        (w:ℝ)*(stepV d m (z^w) (qAt w (z^w))+4*meanCap d (m/2) ((z^w)^2)-2*S) := by ring
    rw [hh,scale_max _ _ (Nat.cast_nonneg _)]
    ring

lemma correction_nonneg (d m : ℕ) (z : ℝ) (hz : 0<z) (hz1 : z ≤ 1) :
    0 ≤ correction d m z := by
  induction d generalizing m z with
  | zero => simp [correction]
  | succ d ih =>
    have hzz : z^2 ≤ 1 := by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hz1),hz1]
    exact add_nonneg (mul_nonneg (by norm_num) (ih (m/2) (z^2) (sq_pos_of_pos hz) hzz))
      (mul_nonneg (carryCoeff_nonneg d (z^2) (sq_pos_of_pos hz) hzz) (Nat.cast_nonneg _))

theorem correction_le_rows (d m w : ℕ) (z : ℝ) (hz : 0<z) (hz1 : z ≤ 1) :
    (w:ℝ)*correction d m (z^w) ≤ sumB (literalRows d m z w) := by
  induction d generalizing m w with
  | zero => simp [correction,literalRows,sumB]
  | succ d ih =>
    have ht := ih (m/2) (2*w)
    rw [tilt_next] at ht
    have hB := carryCoeff_nonneg d ((z^w)^2) (sq_pos_of_pos (pow_pos hz _))
      (pow_le_one₀ (pow_nonneg hz.le _) (pow_le_one₀ hz.le hz1))
    have hp : ((m%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show m%2 ≤ 1 by omega)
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
    simp only [Nat.add_eq,Nat.add_succ,literalRows,prefixRows,List.cons_append,ih]
    have hdiv : m/2/2^k=m/2^(k+1) := by
      rw [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm 2 (2^k)]
    have hmul : 2^k*(2*w)=2^(k+1)*w := by
      rw [pow_succ,Nat.mul_assoc]
    rw [hdiv,hmul]

theorem prefix_dom (k d m M w : ℕ) (z : ℝ) (Z : ℚ)
    (hw : 1 ≤ w) (hm : m*w ≤ M) (hz : 0<z) (hZ : z ≤ (Z:ℝ)) (hZ1 : (Z:ℝ) ≤ 1/3) :
    List.Forall₂ rowLE (prefixRows k d m z w)
      ((capList Z k w).map (fun r => realRow r ((M:ℝ)*z))) := by
  induction k generalizing m w with
  | zero => exact .nil
  | succ k ih =>
    have hh : (m/2)*(2*w) ≤ M := by
      calc
        _ = (m/2*2)*w := by ring
        _ ≤ m*w := Nat.mul_le_mul_right _ (by omega)
        _ ≤ M := hm
    exact .cons (sourceRow_le (d+k) m M w z Z hw hm hz hZ hZ1)
      (ih (m/2) (2*w) (by omega) hh)

lemma prefix_good (k d m w : ℕ) (z : ℝ) (hz : 0<z) (hz1 : z ≤ 1) :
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
lemma min_sq_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : (min x y)^2 ≤ x*y := by
  by_cases h : x ≤ y
  · rw [min_eq_left h]
    nlinarith only [mul_le_mul_of_nonneg_left h hx]
  · have h' := le_of_not_ge h
    rw [min_eq_right h']
    nlinarith only [mul_le_mul_of_nonneg_right h' hy]

/-- Local tail payment using min(a,b)^2<=ab. This retains the finite
capacity even when the number of nonempty dyadic layers is unbounded. -/
theorem tail_row (w : ℕ) (T : ℝ) (hw : 64 ≤ w) (he : w%2=0) (hT : 7 ≤ T) :
    let r := realRow (capRow (1/3) w) (T^2)
    r.u ≤ 3*tailPay w*T ∧ r.v ≤ 5*tailPay w*T ∧ r.b ≤ 2*tailPay w := by
  let R : ℝ := 1/3
  let P := R^(w/2)
  have hR0 : 0 ≤ R := by norm_num [R]
  have hR1 : R ≤ 1 := by norm_num [R]
  have hP : 0 ≤ P := pow_nonneg hR0 _
  have hP1 : P ≤ 1 := pow_le_one₀ hR0 hR1
  have hpow : R^w=P^2 := by
    dsimp [P]
    rw [← pow_mul,show w/2*2=w by omega]
  have hprev : R^(w-1)=3*P^2 := by
    have h : R^w=R^(w-1)*R := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ w)]
    rw [hpow] at h
    dsimp [R] at h ⊢
    linarith only [h]
  have hpow2 : R^(2*w) ≤ P := by
    dsimp [P]
    exact pow_le_pow_of_le_one hR0 hR1 (by omega)
  have hwR : (64:ℝ) ≤ w := by exact_mod_cast hw
  have hS : (w:ℝ)*(1+R^w) ≤ 2*(w:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_one₀ hR0 hR1 (n:=w)) (Nat.cast_nonneg (α:=ℝ) w)]
  let A := (w:ℝ)*(1+R^w)
  let B := T^2*(2*R^(w-1))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hp1 : A*B ≤ (2*(w:ℝ)*P*T)^2 := by
    have h := mul_le_mul_of_nonneg_right hS hB
    have hsq : 3*(w:ℝ) ≤ (w:ℝ)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ (w:ℝ) by positivity) (show 0 ≤ (w:ℝ)-3 by linarith)]
    have hh := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 4*P^2*T^2 by positivity)
    dsimp [A,B] at h ⊢
    rw [hprev] at h ⊢
    nlinarith only [h,hh]
  have hp2 : (2*A)*B ≤ (3*(w:ℝ)*P*T)^2 := by
    have h := mul_le_mul_of_nonneg_right hS hB
    have hsq : 24*(w:ℝ) ≤ 9*(w:ℝ)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ (w:ℝ) by positivity) (show 0 ≤ 9*(w:ℝ)-24 by linarith)]
    have hh := mul_le_mul_of_nonneg_right hsq (show 0 ≤ P^2*T^2 by positivity)
    dsimp [A,B] at h ⊢
    rw [hprev] at h ⊢
    nlinarith only [h,hh]
  have hu : min A B ≤ 2*(w:ℝ)*P*T :=
    (sq_le_sq₀ (le_min hA hB) (by positivity)).mp ((min_sq_le A B hA hB).trans hp1)
  have hv : min (2*A) B ≤ 3*(w:ℝ)*P*T :=
    (sq_le_sq₀ (le_min (by positivity) hB) (by positivity)).mp
      ((min_sq_le (2*A) B (by positivity) hB).trans hp2)
  have hb : 2*(w:ℝ)*R^(2*w) ≤ 2*tailPay w := by
    have hb0 := mul_le_mul_of_nonneg_left hpow2 (show 0 ≤ 2*(w:ℝ) by positivity)
    calc
      2*(w:ℝ)*R^(2*w) ≤ (2*(w:ℝ))*P := hb0
      _ = 2*tailPay w := by dsimp [tailPay,P]; ring
  have hh : 2*tailPay w ≤ tailPay w*T := by
    have htp : 0 ≤ tailPay w := by dsimp [tailPay]; positivity
    have h := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ T by linarith) htp
    linarith only [h]
  simp only [realRow,capRow,ite_eq_right (show w≠1 by omega),mul_one]
  push_cast
  exact ⟨by dsimp [tailPay,P,R,A,B] at hu hh hb ⊢; linarith only [hu,hh,hb],
    by dsimp [tailPay,P,R,A,B] at hv hh hb ⊢; ring_nf at hv hb hh ⊢; linarith only [hv,hh,hb],hb⟩

lemma tailPay_contract (w : ℕ) (hw : 64 ≤ w) (he : w%2=0) :
    tailPay (2*w) ≤ tailPay w/2 := by
  let P : ℝ := (1/3:ℝ)^(w/2)
  have hp : 0 ≤ P := by positivity
  have hp4 : P ≤ 1/4 := by
    have h : P ≤ (1/3:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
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
    (hw : 64 ≤ w) (he : w%2=0) (hm : m*w ≤ M)
    (hz : 0<z) (hz1 : z ≤ 1/3) (hT : 7 ≤ T) (hN : (M:ℝ)*z=T^2) :
    sumU (literalRows d m z w) ≤ 6*tailPay w*T ∧
    sumV (literalRows d m z w) ≤ 10*tailPay w*T ∧
    sumB (literalRows d m z w) ≤ 4*tailPay w := by
  induction d generalizing m w with
  | zero =>
    simp only [literalRows,sumU,sumV,sumB]
    have hp : 0 ≤ tailPay w := by dsimp [tailPay]; positivity
    have hT0 : 0 ≤ T := by linarith
    exact ⟨mul_nonneg (mul_nonneg (by norm_num) hp) hT0,
      mul_nonneg (mul_nonneg (by norm_num) hp) hT0,mul_nonneg (by norm_num) hp⟩
  | succ d ih =>
    have hcap : (m/2)*(2*w) ≤ M := by
      calc
        _ = (m/2*2)*w := by ring
        _ ≤ m*w := Nat.mul_le_mul_right _ (by omega)
        _ ≤ M := hm
    have hi := ih (m/2) (2*w) (by omega) (by omega) hcap
    have hrow := sourceRow_le d m M w z (1/3) (by omega) hm hz (by simpa using hz1) (by norm_num)
    rw [hN] at hrow
    have ht := tail_row w T hw he hT
    have hc := tailPay_contract w hw he
    have hct := mul_le_mul_of_nonneg_right hc (show 0 ≤ T by linarith)
    simp only [literalRows,sumU,sumV,sumB]
    exact ⟨by linarith only [hrow.1,ht.1,hi.1,hct],
      by linarith only [hrow.2.1,ht.2.1,hi.2.1,hct],
      by linarith only [hrow.2.2,ht.2.2,hi.2.2,hc]⟩

lemma six_tail (d m : ℕ) (z T : ℝ) (hz : 0<z) (hz1 : z ≤ 1/3)
    (hT : 7 ≤ T) (hN : (m:ℝ)*z=T^2) :
    sumU (literalRows d (m/64) z 64) ≤ T/10^12 ∧
    sumV (literalRows d (m/64) z 64) ≤ T/10^12 ∧
    sumB (literalRows d (m/64) z 64) ≤ 1/10^12 := by
  have h := tail_sums d (m/64) m 64 z T (by decide) (by decide) (by omega) hz hz1 hT hN
  have h1 : 6*tailPay 64 ≤ (1:ℝ)/10^12 := by norm_num [tailPay]
  have h2 : 10*tailPay 64 ≤ (1:ℝ)/10^12 := by norm_num [tailPay]
  have h3 : 4*tailPay 64 ≤ (1:ℝ)/10^12 := by norm_num [tailPay]
  exact ⟨h.1.trans (by linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ T by linarith)]),
    h.2.1.trans (by linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ T by linarith)]),
    h.2.2.trans h3⟩

lemma sumB_cast (rs : List QRow) (N : ℝ) :
    sumB (rs.map (fun r => realRow r N))=(((rs.map QRow.b).sum:ℚ):ℝ) := by
  induction rs with
  | nil => simp [sumB]
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,sumB,realRow,Rat.cast_add]
    rw [← ih]
    rfl

lemma capU_le (Z : ℚ) (w : ℕ) (N : ℝ) (hw : 1 ≤ w)
    (hZ : 0 ≤ (Z:ℝ)) (hZ1 : (Z:ℝ) ≤ 1/3) :
    (realRow (capRow Z w) N).u ≤ 3*(w:ℝ) := by
  have hpow : (Z:ℝ)^w ≤ 1 := pow_le_one₀ hZ (by linarith)
  have hpow2 : (Z:ℝ)^(2*w) ≤ 1/9 := by
    calc
      _ ≤ (Z:ℝ)^2 := pow_le_pow_of_le_one hZ (by linarith) (by omega)
      _ ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hZ hZ1 _
      _ = _ := by norm_num
  have hf : (((if w=1 then (32/31:ℚ) else (1:ℚ)) : ℚ) : ℝ) ≤ 32/31 := by split <;> norm_num
  have hf0 : 0 ≤ (((if w=1 then (32/31:ℚ) else (1:ℚ)) : ℚ) : ℝ) := by split <;> norm_num
  simp only [realRow,capRow]
  push_cast
  have h := min_le_left ((w:ℝ)*(((if w=1 then (32/31:ℚ) else (1:ℚ)) : ℚ) : ℝ)*(1+(Z:ℝ)^w))
    (N*(2*(Z:ℝ)^(w-1)))
  have hh := mul_le_mul hf (show 1+(Z:ℝ)^w ≤ 2 by linarith) (by positivity) (by norm_num : (0:ℝ) ≤ 32/31)
  have hhh := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) w)
  have h4 := mul_le_mul_of_nonneg_left hpow2 (show 0 ≤ 2*(w:ℝ) by positivity)
  have hrewrite : ((w:ℝ)*(((if w=1 then (32/31:ℚ) else (1:ℚ)) : ℚ) : ℝ))*(1+(Z:ℝ)^w) =
      (w:ℝ)*((((if w=1 then (32/31:ℚ) else (1:ℚ)) : ℚ) : ℝ)*(1+(Z:ℝ)^w)) := by ring
  rw [← hrewrite] at hhh
  have hfirst := h.trans hhh
  have hwR : 0 ≤ (w:ℝ) := by positivity
  nlinarith only [hfirst,h4,hwR]
lemma sixU (Z : ℚ) (N : ℝ) (hZ : 0 ≤ (Z:ℝ)) (hZ1 : (Z:ℝ) ≤ 1/3) :
    sumU ((rows Z).map (fun r => realRow r N)) ≤ 189 := by
  have h1 := capU_le Z 1 N (by decide) hZ hZ1
  have h2 := capU_le Z 2 N (by decide) hZ hZ1
  have h4 := capU_le Z 4 N (by decide) hZ hZ1
  have h8 := capU_le Z 8 N (by decide) hZ hZ1
  have h16 := capU_le Z 16 N (by decide) hZ hZ1
  have h32 := capU_le Z 32 N (by decide) hZ hZ1
  simp only [rows,strides,List.map_cons,List.map_nil,sumU]
  norm_num at h1 h2 h4 h8 h16 h32
  linarith only [h1,h2,h4,h8,h16,h32]


end
end Swarm.BBFM7.BellmanSourceCore
