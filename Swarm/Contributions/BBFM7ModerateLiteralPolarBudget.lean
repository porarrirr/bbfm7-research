import Swarm.Contributions.BBFM7ModerateLedgerPolarRows
import Swarm.Contributions.BBFM7ModerateNormalizedSuffix

/-! Literal finite-layer transport of the directed scalar bounds.
No distributional assumption is used: each supported carry path satisfies
the same cubic bound and the zero-carry reference satisfies the quartic bound. -/
open Finset
open scoped BigOperators
namespace Swarm.BBFM7.ModerateLiteralPolarBudget
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.GoodPath
open ModerateLedgerPolarRows SingleGeometricLedger
noncomputable section
set_option maxHeartbeats 4000000

def phaseCost (p t : ℝ) : ℝ := cubic p t * t^3/6
def amplitudeCost (p t : ℝ) : ℝ := quartic p t * t^4/2

def Qbudget (lo hi a : ℚ) : ℝ := ∑ i ∈ range 9, (Qrow a (row lo hi i):ℝ)
def Jbudget (lo hi a : ℚ) : ℝ := ∑ i ∈ range 9, (Jrow a (row lo hi i):ℝ)

/-- A literal unmerged reference term, including the floor capacity. -/
private theorem reference_layer (m w : ℕ) (q Q theta : ℝ)
    (hq : 0 ≤ q) (hQ : (w:ℝ)^3*q ≤ Q) :
    (2*(m/w):ℕ)*(q*((w:ℝ)*theta)^4/2) ≤ (m:ℝ)*Q*theta^4 := by
  have hn : ((m/w:ℕ):ℝ)*(w:ℝ) ≤ (m:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self m w
  calc
    _ = ((m/w:ℕ):ℝ)*(w:ℝ)*((w:ℝ)^3*q)*theta^4 := by push_cast; ring
    _ ≤ (m:ℝ)*((w:ℝ)^3*q)*theta^4 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by positivity)) (by positivity)

/-- The actual two multiplicities are 2(cap-lag) and lag.  Their
combined cubic coefficient is bounded by the same cap times the
maximum of the two costs; no independent lag law is introduced. -/
private theorem phase_layer (m w l : ℕ) (p q J theta : ℝ)
    (hl : l ≤ m/w) (hp : 0 ≤ p) (_hq : 0 ≤ q) (ht : 0 ≤ theta)
    (hJ : (w:ℝ)^2*max (2*p) (8*q) ≤ J) :
    ((2*(m/w-l):ℕ):ℝ)*(p*((w:ℝ)*theta)^3/6)+
      (l:ℝ)*(q*(2*(w:ℝ)*theta)^3/6) ≤ (m:ℝ)*J*theta^3/6 := by
  let C : ℝ := (m/w:ℕ)
  let L : ℝ := l
  let R := max (2*p) (8*q)
  have hLC : L ≤ C := by dsimp [L,C]; exact_mod_cast hl
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hR : 0 ≤ R := (show 0 ≤ 2*p by positivity).trans (le_max_left _ _)
  have hcap : C*(w:ℝ) ≤ (m:ℝ) := by dsimp [C]; exact_mod_cast Nat.div_mul_le_self m w
  have hcomb : (C-L)*(2*p)+L*(8*q) ≤ C*R := by
    calc
      _ ≤ (C-L)*R+L*R :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hLC))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hL)
      _ = _ := by ring
  calc
    _ = ((C-L)*(2*p)+L*(8*q))*((w:ℝ)*theta)^3/6 := by
      dsimp [C,L]; push_cast [Nat.cast_sub hl]; ring
    _ ≤ C*R*((w:ℝ)*theta)^3/6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcomb (by positivity)) (by norm_num)
    _ = C*(w:ℝ)*((w:ℝ)^2*R)*theta^3/6 := by ring
    _ ≤ (m:ℝ)*((w:ℝ)^2*R)*theta^3/6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcap (by positivity)) (by positivity)) (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by positivity)) (by positivity)) (by norm_num)

/-- The exact bit list of the first nine layers, evaluated at a real
frequency in a directed cell, is bounded by its unchanged ledger sums. -/
theorem literal_retained_budget (m : ℕ) (lo hi a : ℚ) (z theta : ℝ)
    (lag : ℕ → ℕ) (hcap : CapOK 9 m lag)
    (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (ht : 0 ≤ theta) (hta : theta ≤ (a:ℝ))
    (hg : ∀ i < 9, rowGood (row lo hi i) = true)
    (hd : ∀ i < 9, 0 < den1 a (row lo hi i) ∧ 0 < den2 a (row lo hi i)) :
    bitSum (fun b => amplitudeCost b.1 (b.2*theta)) (actualBits 9 m z (fun _ => 0))
      ≤ (m:ℝ)*Qbudget lo hi a*theta^4 ∧
    bitSum (fun b => phaseCost b.1 (b.2*theta)) (actualBits 9 m z lag)
      ≤ (m:ℝ)*Jbudget lo hi a*theta^3/6 := by
  have hr (i : ℕ) (hi' : i < 9) := row_rate_sound lo hi a z theta i hl hzl hzh ht hta (hg i hi') (hd i hi').1 (hd i hi').2
  constructor
  · rw [actual_bitSum]
    simp only [levelRow_div,levelTilt_pow, Nat.sub_zero,Nat.cast_zero,zero_mul,add_zero,amplitudeCost]
    unfold Qbudget
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi'
    have h := hr i (Finset.mem_range.mp hi')
    have hb := reference_layer m (2^i) (quartic (prob (z^(2^i:ℕ))) ((2:ℝ)^i*theta))
      (Qrow a (row lo hi i):ℝ) theta h.1 (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.2.2.2.1)
    simpa only [Nat.cast_pow,Nat.cast_ofNat, probability,prob] using hb
  · rw [actual_bitSum]
    simp only [levelRow_div,levelTilt_pow,phaseCost]
    unfold Jbudget
    rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi'
    have hi9 := Finset.mem_range.mp hi'
    have h := hr i hi9
    have hb := phase_layer m (2^i) (lag i)
      (cubic (prob (z^(2^i:ℕ))) ((2:ℝ)^i*theta))
      (cubic (prob ((z^(2^i:ℕ))^2)) (2*(2:ℝ)^i*theta))
      (Jrow a (row lo hi i):ℝ) theta (hcap i hi9) h.2.1 h.2.2.1 ht
      (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.2.2.2.2)
    simpa only [Nat.cast_pow,Nat.cast_ofNat, probability,prob,mul_assoc] using hb

/-- The local cost definitions agree with the literal polar factors in
the source-integral argument, including at a zero denominator. -/
theorem phaseCost_eq (p t : ℝ) :
    phaseCost p t = var p*(1-2*p)*t^3/(6*den p t) := by
  unfold phaseCost cubic
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem amplitudeCost_eq (p t : ℝ) :
    amplitudeCost p t = var p^2*t^4/(2*den p t) := by
  unfold amplitudeCost quartic
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma small_prob (t : ℝ) (ht : 0 ≤ t) : 0 ≤ prob t ∧ prob t ≤ t := by
  unfold prob
  refine ⟨div_nonneg ht (by linarith), ?_⟩
  apply (div_le_iff₀ (by linarith : 0 < 1+t)).2
  nlinarith only [sq_nonneg t]

private lemma small_costs (p t a : ℝ) (ht : 0 ≤ t) (ht8 : t ≤ 1/8)
    (hp : 0 ≤ p) (hpt : p ≤ t) :
    0 ≤ quartic p a ∧ quartic p a ≤ 2*t^2 ∧
    0 ≤ cubic p a ∧ cubic p a ≤ 2*t := by
  have hv0 : 0 ≤ var p := by unfold var; exact mul_nonneg hp (by linarith)
  have hv : var p ≤ t := by unfold var; nlinarith only [sq_nonneg p,hpt]
  have hm := mul_le_mul_of_nonneg_left (min_le_left (4:ℝ) (a^2)) hv0
  have hd : (1/2:ℝ) ≤ den p a := by unfold den; linarith only [hm,hv,ht8]
  have hd0 : 0 < den p a := by linarith
  refine ⟨div_nonneg (sq_nonneg _) hd0.le, ?_, div_nonneg (mul_nonneg hv0 (by linarith)) hd0.le, ?_⟩
  · unfold quartic
    apply (div_le_iff₀ hd0).2
    have hsq := pow_le_pow_left₀ hv0 hv 2
    have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*t^2 by positivity)
    nlinarith only [hsq,hmul]
  · unfold cubic
    apply (div_le_iff₀ hd0).2
    have hn := mul_le_mul_of_nonneg_left (show 1-2*p ≤ 1 by linarith) hv0
    have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*t by positivity)
    linarith only [hn,hmul,hv]

private def highEnvelope (j : ℕ) : ℝ := (4194304/10^25:ℝ)*(1/2)^j

/-- An actual omitted layer is bounded even at arbitrarily large angle.
The decay lemma is the audited #556 theorem; no independent path law. -/
private theorem omitted_row (z theta : ℝ) (j : ℕ) (hz : 0 < z) (hz1 : z ≤ 8/9) :
    let w := (2:ℝ)^(9+j)
    let t := z^(2^(9+j):ℕ)
    let p := prob t
    let q := prob (t^2)
    0 ≤ quartic p (w*theta) ∧ 0 ≤ cubic p (w*theta) ∧ 0 ≤ cubic q (2*w*theta) ∧
    w^3*quartic p (w*theta) ≤ highEnvelope j ∧
    w^2*max (2*cubic p (w*theta)) (8*cubic q (2*w*theta)) ≤ highEnvelope j := by
  let w := (2:ℝ)^(9+j)
  let t := z^(2^(9+j):ℕ)
  let p := prob t
  let q := prob (t^2)
  have hw : 1 ≤ w := by dsimp [w]; exact one_le_pow₀ (by norm_num)
  have hwp : 0 ≤ w := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hdec := ModerateNormalizedSuffix.depth_nine_decay j z hz hz1
  rw [levelTilt_pow] at hdec
  change w*t ≤ (512/10^25:ℝ)*(1/4)^j at hdec
  have hqpow : (1/4:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hwt : w*t ≤ 512/10^25 := hdec.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hqpow (by norm_num : (0:ℝ) ≤ 512/10^25))
  have htwt : t ≤ w*t := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw ht
  have ht8 : t ≤ 1/8 := htwt.trans (hwt.trans (by norm_num))
  have hp := small_prob t ht
  have hq := small_prob (t^2) (sq_nonneg t)
  have ht2 : t^2 ≤ t := by nlinarith only [mul_nonneg ht (show 0 ≤ 1-t by linarith)]
  have hP := small_costs p t (w*theta) ht ht8 hp.1 hp.2
  have hQ := small_costs q t (2*w*theta) ht ht8 hq.1 (hq.2.trans ht2)
  have hs : w^2*t ≤ (262144/10^25:ℝ)*(1/2)^j := by
    have hw' : w = 512*(2:ℝ)^j := by dsimp [w]; rw [pow_add]; norm_num
    have hp' : (2:ℝ)^j*(1/4:ℝ)^j = (1/2:ℝ)^j := by rw [← mul_pow]; norm_num
    calc
      _ = w*(w*t) := by ring
      _ ≤ w*((512/10^25:ℝ)*(1/4)^j) := mul_le_mul_of_nonneg_left hdec hwp
      _ = _ := by rw [hw',← hp']; ring
  have henv : 16*(w^2*t) ≤ highEnvelope j := by
    unfold highEnvelope
    have h := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 16)
    linarith only [h]
  have hQbound : w^3*quartic p (w*theta) ≤ 16*(w^2*t) := by
    calc
      _ ≤ w^3*(2*t^2) := mul_le_mul_of_nonneg_left hP.2.1 (by positivity)
      _ = 2*(w^2*t)*(w*t) := by ring
      _ ≤ 2*(w^2*t)*1 := mul_le_mul_of_nonneg_left (hwt.trans (by norm_num)) (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ w^2*t by positivity]
  have hJbound : w^2*max (2*cubic p (w*theta)) (8*cubic q (2*w*theta)) ≤ 16*(w^2*t) := by
    have h1 := mul_le_mul_of_nonneg_left hP.2.2.2 (by norm_num : (0:ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_left hQ.2.2.2 (by norm_num : (0:ℝ) ≤ 8)
    calc
      _ ≤ w^2*(16*t) := mul_le_mul_of_nonneg_left
        (max_le (by linarith only [h1,ht]) (by linarith only [h2])) (sq_nonneg w)
      _ = _ := by ring
  exact ⟨hP.1,hP.2.2.1,hQ.2.2.1,hQbound.trans henv,hJbound.trans henv⟩

private theorem envelope_sum (n : ℕ) :
    (∑ j ∈ range n, highEnvelope j) ≤ (pad:ℝ) := by
  have h := AllTiltDisplacement.finite_decay_sum highEnvelope n
    (fun j => by unfold highEnvelope; positivity)
    (fun j => by unfold highEnvelope; rw [pow_succ]; exact le_of_eq (by ring))
  exact h.trans (by norm_num [highEnvelope,pad])

/-- Full-depth actual phase and reference-amplitude bounds with the
original ledger's pad, uniform in m and the number of omitted layers. -/
theorem literal_full_budget (n m : ℕ) (lo hi a : ℚ) (z theta : ℝ)
    (lag : ℕ → ℕ) (hcap : CapOK (9+n) m lag)
    (hz : 0 < z) (hz1 : z ≤ 8/9)
    (hl : 0 ≤ (lo:ℝ)) (hzl : (lo:ℝ) ≤ z) (hzh : z ≤ (hi:ℝ))
    (ht : 0 ≤ theta) (hta : theta ≤ (a:ℝ))
    (hg : ∀ i < 9, rowGood (row lo hi i) = true)
    (hd : ∀ i < 9, 0 < den1 a (row lo hi i) ∧ 0 < den2 a (row lo hi i)) :
    bitSum (fun b => amplitudeCost b.1 (b.2*theta)) (actualBits (9+n) m z (fun _ => 0))
      ≤ (m:ℝ)*(Qbudget lo hi a+(pad:ℝ))*theta^4 ∧
    bitSum (fun b => phaseCost b.1 (b.2*theta)) (actualBits (9+n) m z lag)
      ≤ (m:ℝ)*(Jbudget lo hi a+(pad:ℝ))*theta^3/6 := by
  have hcap9 : CapOK 9 m lag := by
    intro i hi'
    exact hcap i (by omega)
  have hret := literal_retained_budget m lo hi a z theta lag hcap9 hl hzl hzh ht hta hg hd
  have hsum := envelope_sum n
  constructor
  · have hretQ := hret.1
    rw [actual_bitSum] at hretQ ⊢
    simp only [levelRow_div,levelTilt_pow,Nat.sub_zero,Nat.cast_zero,zero_mul,add_zero,amplitudeCost] at hretQ ⊢
    rw [Finset.sum_range_add]
    have htail :
        (∑ i ∈ range n, ((2*(m/2^(9+i)):ℕ):ℝ)*
          (quartic (prob (z^(2^(9+i):ℕ))) ((2:ℝ)^(9+i)*theta)*((2:ℝ)^(9+i)*theta)^4/2))
          ≤ (m:ℝ)*(pad:ℝ)*theta^4 := by
      calc
        _ ≤ ∑ i ∈ range n, (m:ℝ)*highEnvelope i*theta^4 := by
          apply Finset.sum_le_sum
          intro i _
          have h := omitted_row z theta i hz hz1
          have hb := reference_layer m (2^(9+i)) (quartic (prob (z^(2^(9+i):ℕ))) ((2:ℝ)^(9+i)*theta))
            (highEnvelope i) theta h.1 (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.2.2.2.1)
          simpa only [Nat.cast_pow,Nat.cast_ofNat] using hb
        _ = (m:ℝ)*(∑ i ∈ range n, highEnvelope i)*theta^4 := by rw [Finset.mul_sum,Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
    change _ ≤ _ at htail
    dsimp [prob] at htail
    simp only [probability]
    simp only [probability] at hretQ
    nlinarith only [hretQ,htail]
  · have hretJ := hret.2
    rw [actual_bitSum] at hretJ ⊢
    simp only [levelRow_div,levelTilt_pow,phaseCost] at hretJ ⊢
    rw [Finset.sum_range_add]
    have htail :
        (∑ i ∈ range n,
          (((2*(m/2^(9+i)-lag (9+i)):ℕ):ℝ)*
            (cubic (prob (z^(2^(9+i):ℕ))) ((2:ℝ)^(9+i)*theta)*((2:ℝ)^(9+i)*theta)^3/6)+
          (lag (9+i):ℝ)*(cubic (prob ((z^(2^(9+i):ℕ))^2)) (2*(2:ℝ)^(9+i)*theta)*
            (2*(2:ℝ)^(9+i)*theta)^3/6)))
          ≤ (m:ℝ)*(pad:ℝ)*theta^3/6 := by
      calc
        _ ≤ ∑ i ∈ range n, (m:ℝ)*highEnvelope i*theta^3/6 := by
          apply Finset.sum_le_sum
          intro i hi'
          have h := omitted_row z theta i hz hz1
          have hb := phase_layer m (2^(9+i)) (lag (9+i))
            (cubic (prob (z^(2^(9+i):ℕ))) ((2:ℝ)^(9+i)*theta))
            (cubic (prob ((z^(2^(9+i):ℕ))^2)) (2*(2:ℝ)^(9+i)*theta))
            (highEnvelope i) theta (hcap (9+i) (by have := Finset.mem_range.mp hi'; omega))
            h.2.1 h.2.2.1 ht (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.2.2.2.2)
          simpa only [Nat.cast_pow,Nat.cast_ofNat] using hb
        _ = (m:ℝ)*(∑ i ∈ range n, highEnvelope i)*theta^3/6 := by
          rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)) (by norm_num)
    dsimp [prob] at htail
    simp only [probability] at hretJ ⊢
    nlinarith only [hretJ,htail]

/-- Exact successful evaluator, not an extra analytic hypothesis,
supplies all the retained row and denominator guards. -/
theorem accepted_polar_guards (M : ℕ) (U : Option ℕ) (c : Cell)
    (ha : accept M U c = true) :
    let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
    let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
    let a : ℚ := (c.a:ℚ)/256
    (∀ i < 9, rowGood (row lo hi i) = true) ∧
    (∀ i < 9, 0 < den1 a (row lo hi i) ∧ 0 < den2 a (row lo hi i)) := by
  let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
  let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
  let a : ℚ := (c.a:ℚ)/256
  have hg : (rows lo hi).all rowGood = true := by
    by_contra h
    have hf : (rows lo hi).all rowGood = false := Bool.eq_false_of_not_eq_true h
    have hf' : (rows (1/3+5*(c.l:ℚ)/(9*4096)) (1/3+5*(c.u:ℚ)/(9*4096))).all rowGood = false := hf
    have hn : marginData M U c = none := by
      simp only [marginData,hf',Bool.not_false,Bool.or_true,if_true,ite_self]
    simp [accept,hn] at ha
  have hd : (rows lo hi).all (fun r => decide (0<den1 a r ∧ 0<den2 a r)) = true := by
    by_contra h
    have hf : (rows lo hi).all (fun r => decide (0<den1 a r ∧ 0<den2 a r)) = false :=
      Bool.eq_false_of_not_eq_true h
    have hf' : (rows (1/3+5*(c.l:ℚ)/(9*4096)) (1/3+5*(c.u:ℚ)/(9*4096))).all
      (fun r => decide (0<den1 ((c.a:ℚ)/256) r ∧ 0<den2 ((c.a:ℚ)/256) r)) = false := hf
    have hn : marginData M U c = none := by
      simp only [marginData,hf',Bool.not_false,Bool.or_true,if_true,ite_self]
    simp [accept,hn] at ha
  have hmem (i : ℕ) (hi' : i < 9) : row lo hi i ∈ rows lo hi := by
    unfold rows
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi',rfl⟩
  exact ⟨fun i hi' => List.all_eq_true.mp hg _ (hmem i hi'),fun i hi' => by
    exact of_decide_eq_true (List.all_eq_true.mp hd _ (hmem i hi'))⟩

private theorem sumQ_eq_sum (xs : List ℚ) : sumQ xs = xs.sum := by
  unfold sumQ
  have h (ys : List ℚ) (x : ℚ) : ys.foldl (·+·) x = x+ys.sum := by
    induction ys generalizing x with
    | nil => simp
    | cons y ys ih => simp only [List.foldl_cons,List.sum_cons,ih]; ring
  simpa using h xs 0

private theorem cast_row_sum {α : Type} (xs : List α) (f : α → ℚ) :
    (sumQ (xs.map f):ℝ) = (xs.map (fun x => (f x:ℝ))).sum := by
  rw [sumQ_eq_sum]
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons,ih]

theorem Qbudget_eq (lo hi a : ℚ) :
    Qbudget lo hi a = (sumQ ((rows lo hi).map (Qrow a)):ℝ) := by
  rw [cast_row_sum, rows,List.map_map]
  unfold Qbudget
  rw [← range_map_sum]
  rfl

theorem Jbudget_eq (lo hi a : ℚ) :
    Jbudget lo hi a = (sumQ ((rows lo hi).map (Jrow a)):ℝ) := by
  rw [cast_row_sum, rows,List.map_map]
  unfold Jbudget
  rw [← range_map_sum]
  rfl

/-- The accepted cell's exact Qref and J, including the original pad,
bound the full reference cost and every supported full-depth path. -/
theorem accepted_literal_full_budget (n m M : ℕ) (U : Option ℕ) (c : Cell)
    (z theta : ℝ) (lag : ℕ → ℕ) (hcap : CapOK (9+n) m lag)
    (hz : 0 < z) (hz1 : z ≤ 8/9)
    (hl : (1/3:ℝ)+5*(c.l:ℝ)/(9*4096) ≤ z)
    (hh : z ≤ (1/3:ℝ)+5*(c.u:ℝ)/(9*4096))
    (ht : 0 ≤ theta) (hta : theta ≤ (c.a:ℝ)/256)
    (ha : accept M U c = true) :
    let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
    let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
    let a : ℚ := (c.a:ℚ)/256
    let Qref := pad+sumQ ((rows lo hi).map (Qrow a))
    let J := pad+sumQ ((rows lo hi).map (Jrow a))
    bitSum (fun b => amplitudeCost b.1 (b.2*theta)) (actualBits (9+n) m z (fun _ => 0))
      ≤ (m:ℝ)*(Qref:ℝ)*theta^4 ∧
    bitSum (fun b => phaseCost b.1 (b.2*theta)) (actualBits (9+n) m z lag)
      ≤ (m:ℝ)*(J:ℝ)*theta^3/6 := by
  let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
  let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
  let a : ℚ := (c.a:ℚ)/256
  have hlo : 0 ≤ (lo:ℝ) := by unfold lo; push_cast; positivity
  have hzl : (lo:ℝ) ≤ z := by unfold lo; push_cast; exact hl
  have hzh : z ≤ (hi:ℝ) := by unfold hi; push_cast; exact hh
  have hta' : theta ≤ (a:ℝ) := by unfold a; push_cast; exact hta
  have hg := accepted_polar_guards M U c ha
  have h := literal_full_budget n m lo hi a z theta lag hcap hz hz1 hlo hzl hzh ht hta' hg.1 hg.2
  rw [Qbudget_eq,Jbudget_eq] at h
  dsimp only
  push_cast
  exact ⟨by convert h.1 using 1 <;> ring,by convert h.2 using 1 <;> ring⟩

end
#print axioms accepted_polar_guards
#print axioms accepted_literal_full_budget
#print axioms literal_full_budget
#print axioms phaseCost_eq
#print axioms amplitudeCost_eq
#print axioms literal_retained_budget
end Swarm.BBFM7.ModerateLiteralPolarBudget
