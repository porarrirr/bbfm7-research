import Swarm.Contributions.BBFM7AdaptivePhaseMoments
import Mathlib.Tactic

/-! Actual finite-prefix lag moments. The arbitrary suffix is integrated
with its exact completion mass; no independence of actual lags, and no
small-ratio hypothesis on the suffix. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.FineCarryPayment
open Swarm.BBFM7.LiteralDyadicPaths
open Swarm.BBFM7.AdaptivePhase

noncomputable section

def rho : ℝ := 51/100

theorem geo_small_moments (K : ℕ) :
    geoMean rho K ≤ 3/2 ∧ geoSecond rho K ≤ 4 := by
  have hr : 0 ≤ rho := by norm_num [rho]
  have hp := pow_nonneg hr K
  have hk : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
  have hc : 0 ≤ (2*(K:ℝ)+1)-(2*(K:ℝ)-1)*rho := by
    unfold rho
    linarith
  have ht := mul_nonneg hc hp
  have hm := geoMean_closed_mul rho K
  have hs := geoSecond_closed_mul rho K
  unfold rho at hm hs hp ht ⊢
  constructor
  · nlinarith only [hm, hp]
  · nlinarith only [hs, ht]

def innovation (k : ℕ) : ℝ := if k = 1 then 3/2 else 2

theorem innovation_nonneg (k : ℕ) : 0 ≤ innovation k := by
  unfold innovation
  split <;> norm_num

theorem geo_affine_power (K k : ℕ) (hk : k = 1 ∨ k = 2)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    geoPay rho K (fun e => (A+B*(e:ℝ))^k) ≤ (A+B*innovation k)^k := by
  obtain ⟨hm, hs⟩ := geo_small_moments K
  rcases hk with rfl | rfl
  · simp [pow_one, innovation]
    rw [geoPay_add, geoPay_const, geoPay_scale]
    change A+B*geoMean rho K ≤ A+B*(3/2)
    exact add_le_add_right (mul_le_mul_of_nonneg_left hm hB) A
  · have he : geoPay rho K (fun e => (A+B*(e:ℝ))^2) =
        (A+B*geoMean rho K)^2+B^2*(geoSecond rho K-(geoMean rho K)^2) := by
      have h := geoPay_affine_square rho K 0 A B
      rw [geoVar_eq_second_sub] at h
      simpa only [zero_add] using h
    rw [he]
    have h1 := mul_le_mul_of_nonneg_left (show geoMean rho K ≤ 2 by linarith)
      (show 0 ≤ 2*A*B by positivity)
    have h2 := mul_le_mul_of_nonneg_left hs (sq_nonneg B)
    norm_num [innovation]
    nlinarith only [h1, h2]

/-- Full suffix mass is retained, not replaced by a truncated path law. -/
def prefixPay (r b : ℕ → ℝ) (F : ℝ → ℝ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, d, m, lo, a, w, x => cutMass r d m lo a w * F x
  | n+1, d, m, lo, a, w, x =>
    ∑ j ∈ range (a+1-lo), r w^(m-(lo+j)) *
      prefixPay r b F n d (m/2) 0 ((lo+j)/2) (2*w)
        (x+b w*((m-(lo+j):ℕ):ℝ))

theorem actual_zero_weights (r b : ℕ → ℝ) (F : ℝ → ℝ)
    (d m lo a w : ℕ) (x : ℝ) (hz : ∀ i < d, b (2^i*w) = 0) :
    actualLagPay r b F d m lo a w x = cutMass r d m lo a w * F x := by
  induction d generalizing m lo a w x with
  | zero => simp [actualLagPay, cutMass]
  | succ d ih =>
    have h0 : b w = 0 := by simpa using hz 0 (by omega)
    have hc : ∀ i < d, b (2^i*(2*w)) = 0 := by
      intro i hi
      simpa only [pow_succ, Nat.mul_assoc] using hz (i+1) (by omega)
    rw [actualLagPay, cutMass, layerMass, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [h0, zero_mul, add_zero, ih _ _ _ _ _ hc, cutMass_zero_lo]
    ring

/-- A literal full path payoff with zero coefficients after the fine
prefix is exactly this prefix marginal, for every suffix length. -/
theorem prefix_eq_actual (r b : ℕ → ℝ) (F : ℝ → ℝ)
    (n d m lo a w : ℕ) (x : ℝ)
    (hz : ∀ i, n ≤ i → i < n+d → b (2^i*w) = 0) :
    prefixPay r b F n d m lo a w x =
      actualLagPay r b F (n+d) m lo a w x := by
  induction n generalizing m lo a w x with
  | zero =>
    simp only [prefixPay, zero_add]
    exact (actual_zero_weights r b F d m lo a w x
      (fun i hi => hz i (Nat.zero_le _) (by simpa using hi))).symm
  | succ n ih =>
    have hc : ∀ i, n ≤ i → i < n+d → b (2^i*(2*w)) = 0 := by
      intro i h1 h2
      simpa only [pow_succ, Nat.mul_assoc] using hz (i+1) (by omega) (by omega)
    rw [show n+1+d = (n+d)+1 by omega, prefixPay, actualLagPay]
    apply sum_congr rfl
    intro j _
    rw [ih _ _ _ _ _ hc]

def weightSum (b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, w => b w+weightSum b n (2*w)

def detOffset (b : ℕ → ℝ) (g : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, w => g*b w+detOffset b g n (2*w)+
      (g+1)/2*lagCoeff b n (2*w)

def det (b : ℕ → ℝ) (g : ℝ) (n w : ℕ) (p : ℝ) : ℝ :=
  detOffset b g n w+lagCoeff b n w*p

theorem coeff_nonneg (b : ℕ → ℝ) (hb : ∀ w, 0 ≤ b w) (n w : ℕ) :
    0 ≤ lagCoeff b n w := by
  induction n generalizing w with
  | zero => simp [lagCoeff]
  | succ n ih =>
    rw [lagCoeff]
    exact add_nonneg (hb w) (div_nonneg (ih (2*w)) (by norm_num : (0:ℝ) ≤ 2))

theorem offset_nonneg (b : ℕ → ℝ) (hb : ∀ w, 0 ≤ b w)
    (g : ℝ) (hg : 0 ≤ g) (n w : ℕ) : 0 ≤ detOffset b g n w := by
  induction n generalizing w with
  | zero => simp [detOffset]
  | succ n ih =>
    rw [detOffset]
    exact add_nonneg
      (add_nonneg (mul_nonneg hg (hb w)) (ih (2*w)))
      (mul_nonneg
        (div_nonneg (add_nonneg hg zero_le_one) (by norm_num : (0:ℝ) ≤ 2))
        (coeff_nonneg b hb n (2*w)))

theorem det_nonneg (b : ℕ → ℝ) (hb : ∀ w, 0 ≤ b w)
    (g : ℝ) (hg : 0 ≤ g) (n w : ℕ) (p : ℝ) (hp : 0 ≤ p) :
    0 ≤ det b g n w p :=
  add_nonneg (offset_nonneg b hb g hg n w)
    (mul_nonneg (coeff_nonneg b hb n w) hp)

theorem det_succ (b : ℕ → ℝ) (g p : ℝ) (n w : ℕ) :
    det b g (n+1) w p =
      b w*(p+g)+det b g n (2*w) ((p+g+1)/2) := by
  simp only [det, detOffset, lagCoeff]
  ring

theorem det_bound (b : ℕ → ℝ) (hb : ∀ w, 0 ≤ b w)
    (g : ℝ) (hg : 0 ≤ g) (n w : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ g+1) :
    det b g n w p ≤ (2*g+1)*weightSum b n w := by
  induction n generalizing w p with
  | zero => simp [det, detOffset, lagCoeff, weightSum]
  | succ n ih =>
    rw [det_succ, weightSum, mul_add]
    have hfirst : b w*(p+g) ≤ (2*g+1)*b w := by
      calc
        b w*(p+g) ≤ b w*(2*g+1) := mul_le_mul_of_nonneg_left (by linarith) (hb w)
        _ = (2*g+1)*b w := mul_comm _ _
    have hsecond := ih (2*w) ((p+g+1)/2) (by positivity) (by linarith)
    calc
      b w*p+b w*g+det b g n (2*w) ((p+g+1)/2) =
          b w*(p+g)+det b g n (2*w) ((p+g+1)/2) := by ring
      _ ≤ (2*g+1)*b w+(2*g+1)*weightSum b n (2*w) := add_le_add hfirst hsecond
      _ = (2*g+1)*(b w+weightSum b n (2*w)) := by ring

/-- Replace each excess by a deterministic 3/2 for first moments or 2
for second moments. The replacement is only a moment inequality for
nonnegative affine payoffs, not a pathwise or stochastic ordering. -/
theorem prefix_moment (r b : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (hb : ∀ w, 0 ≤ b w) (k : ℕ) (hk : k = 1 ∨ k = 2)
    (n d m lo a w : ℕ) (p x : ℝ)
    (ha : a ≤ m) (hlo : lo ≤ a) (hp : ((m-a:ℕ):ℝ) ≤ p) (hx : 0 ≤ x)
    (hs : ∀ i < n, r (2^i*w) ≤ rho) :
    prefixPay r b (fun y => y^k) n d m lo a w x ≤
      cutMass r (n+d) m lo a w * (x+det b (innovation k) n w p)^k := by
  induction n generalizing m lo a w p x with
  | zero => simp [prefixPay, det, detOffset, lagCoeff]
  | succ n ih =>
    let g := innovation k
    let c := lagCoeff b n (2*w)
    let o := detOffset b g n (2*w)
    let B := b w+c/2
    let A := x+o+c/2+B*p
    let next : ℕ → ℝ := fun j => mass r (n+d) (m/2) j (2*w)
    let f : ℕ → ℝ := fun e => (A+B*(e:ℝ))^k
    have hg : 0 ≤ g := innovation_nonneg k
    have hc : 0 ≤ c := coeff_nonneg b hb n (2*w)
    have ho : 0 ≤ o := offset_nonneg b hb g hg n (2*w)
    have hp0 : 0 ≤ p := (Nat.cast_nonneg _).trans hp
    have hB : 0 ≤ B := by
      dsimp [B]
      exact add_nonneg (hb w) (div_nonneg hc (by norm_num : (0:ℝ) ≤ 2))
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hstep : r w ≤ rho := by simpa using hs 0 (by omega)
    have hsmall : ∀ i < n, r (2^i*(2*w)) ≤ rho := by
      intro i hi
      simpa only [pow_succ, Nat.mul_assoc] using hs (i+1) (by omega)
    have hf : Monotone f := by
      intro e e' he
      have he' : (e:ℝ) ≤ (e':ℝ) := by exact_mod_cast he
      dsimp [f]
      exact pow_le_pow_left₀ (by positivity)
        (add_le_add_right (mul_le_mul_of_nonneg_left he' hB) A) k
    have hmass : 0 ≤ layerMass (r w) next m lo a := by
      unfold next
      change 0 ≤ cutMass r ((n+d)+1) m lo a w
      exact cutMass_nonneg r hr _ _ _ _ _
    rw [show n+1+d = (n+d)+1 by omega, prefixPay, cutMass]
    change _ ≤ layerMass (r w) next m lo a * (x+det b g (n+1) w p)^k
    calc
      _ ≤ ∑ j ∈ range (a+1-lo), r w^(m-(lo+j))*next ((lo+j)/2)*f (a-(lo+j)) := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        have hja : lo+j ≤ a := by omega
        have hjm : lo+j ≤ m := by omega
        have hlag : ((m-(lo+j):ℕ):ℝ) ≤ p+((a-(lo+j):ℕ):ℝ) := by
          rw [show m-(lo+j) = (m-a)+(a-(lo+j)) by omega, Nat.cast_add]
          exact add_le_add_left hp _
        have hchild := minimum_lag_next m (lo+j) hjm
        let e : ℝ := ((a-(lo+j):ℕ):ℝ)
        let P := (p+e+1)/2
        let X := x+b w*((m-(lo+j):ℕ):ℝ)
        have hP : ((m/2-(lo+j)/2:ℕ):ℝ) ≤ P := by
          dsimp [P, e]
          linarith
        have hP0 : 0 ≤ P := (Nat.cast_nonneg _).trans hP
        have hX : 0 ≤ X := by
          dsimp [X]
          exact add_nonneg hx (mul_nonneg (hb w) (Nat.cast_nonneg _))
        have hi := ih (m/2) 0 ((lo+j)/2) (2*w) P X
          (by omega) (by omega) hP hX hsmall
        rw [cutMass_zero_lo] at hi
        have hle : X+det b g n (2*w) P ≤ A+B*e := by
          have hh := mul_le_mul_of_nonneg_left hlag (hb w)
          dsimp [X, P, e, det, A, B, c, o]
          nlinarith only [hh]
        have hnon := add_nonneg hX (det_nonneg b hb g hg n (2*w) P hP0)
        have hpow := pow_le_pow_left₀ hnon hle k
        have hnext : 0 ≤ next ((lo+j)/2) := mass_nonneg r hr _ _ _ _
        have hpay := hi.trans (mul_le_mul_of_nonneg_left hpow hnext)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hpay (pow_nonneg (hr w) _)
      _ ≤ layerMass (r w) next m lo a * geoPay rho m f :=
        layer_compare (r w) rho (hr w) (by norm_num [rho]) (Or.inl hstep)
          next (fun j => mass_nonneg r hr _ _ _ _)
          (mass_mono r hr (n+d) (m/2) (2*w))
          m lo a m ha hlo (by omega) f hf
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hmass
        have h := geo_affine_power m k hk A B hA hB
        have he : x+det b g (n+1) w p = A+B*g := by
          rw [det_succ]
          dsimp [det, A, B, c, o]
          ring
        rw [he]
        exact h

theorem weightSum_nonneg (b : ℕ → ℝ) (hb : ∀ w, 0 ≤ b w) (n w : ℕ) :
    0 ≤ weightSum b n w := by
  induction n generalizing w with
  | zero => simp [weightSum]
  | succ n ih => exact add_nonneg (hb w) (ih (2*w))

/-- The actual fine-prefix joint moment bounds, with arbitrary
remaining path depth and both root cutoffs. -/
theorem actual_fine_moments (r b : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (hb : ∀ w, 0 ≤ b w) (n d m lo w : ℕ) (hlo : lo ≤ m)
    (hs : ∀ i < n, r (2^i*w) ≤ rho) :
    prefixPay r b id n d m lo m w 0 ≤
      cutMass r (n+d) m lo m w * (4*weightSum b n w) ∧
    prefixPay r b (fun y => y^2) n d m lo m w 0 ≤
      cutMass r (n+d) m lo m w * (5*weightSum b n w)^2 := by
  have hmass := cutMass_nonneg r hr (n+d) m lo m w
  have h1 := prefix_moment r b hr hb 1 (Or.inl rfl) n d m lo m w 0 0
    le_rfl hlo (by simp) le_rfl hs
  have h2 := prefix_moment r b hr hb 2 (Or.inr rfl) n d m lo m w 0 0
    le_rfl hlo (by simp) le_rfl hs
  have hd1 := det_bound b hb (3/2) (by norm_num) n w 0 le_rfl (by norm_num)
  have hd2 := det_bound b hb 2 (by norm_num) n w 0 le_rfl (by norm_num)
  have hd0 := det_nonneg b hb 2 (by norm_num) n w 0 le_rfl
  norm_num at hd1 hd2
  constructor
  · simp only [pow_one, zero_add, innovation] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hd1 hmass)
  · norm_num [innovation] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd2 2) hmass)

/-- Exact geometric budget, in the literal dyadic scale w,2w,... . -/
theorem carry_sum (b : ℕ → ℝ) (lam beta : ℝ)
    (n w : ℕ) (hc : ∀ i < n, b (2^i*w) ≤ 2*beta*(lam*((2^i*w:ℕ):ℝ))^2) :
    weightSum b n w ≤ (2*beta/3)*
      ((lam*(2:ℝ)^n*(w:ℝ))^2-(lam*(w:ℝ))^2) := by
  induction n generalizing w with
  | zero => simp [weightSum]
  | succ n ih =>
    have h0 := hc 0 (by omega)
    simp only [pow_zero, one_mul] at h0
    have hchild : ∀ i < n, b (2^i*(2*w)) ≤
        2*beta*(lam*((2^i*(2*w):ℕ):ℝ))^2 := by
      intro i hi
      simpa only [pow_succ, Nat.mul_assoc] using hc (i+1) (by omega)
    have h := ih (2*w) hchild
    rw [weightSum, pow_succ]
    calc
      _ ≤ 2*beta*(lam*(w:ℝ))^2 + (2*beta/3)*
          ((lam*(2:ℝ)^n*((2*w:ℕ):ℝ))^2-(lam*((2*w:ℕ):ℝ))^2) := add_le_add h0 h
      _ = _ := by push_cast; ring

/-- Omitted positive carry RMS bound used by #160. It is stated for
the actual path payoff, with arbitrary suffix weights. The analytic
ratio and carry hypotheses are exactly the fine-angle inequalities
of #217/#219. No independent-lag premise is used. -/
theorem actual_omitted_carry (r b : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (hb : ∀ w, 0 ≤ b w) (lam beta : ℝ) (hlam : 0 ≤ lam) (hbeta : 0 ≤ beta)
    (n d m lo : ℕ) (hlo : lo ≤ m)
    (hs : ∀ i < n, r (2^i*1) ≤ rho)
    (hc : ∀ i < n, b (2^i*1) ≤ 2*beta*(lam*((2^i*1:ℕ):ℝ))^2)
    (hend : lam*(2:ℝ)^n ≤ 1/4096)
    (hz : ∀ i, n ≤ i → i < n+d → b (2^i*1) = 0) :
    actualLagPay r b (fun y => y^2) (n+d) m lo m 1 0 ≤
      cutMass r (n+d) m lo m 1 * (10*beta/4096^2)^2 := by
  have hsum := carry_sum b lam beta n 1 hc
  have hN : 0 ≤ lam*(2:ℝ)^n := by positivity
  have hsq := pow_le_pow_left₀ hN hend 2
  have hprod := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*beta/3 by positivity)
  have hneg := mul_nonneg (show 0 ≤ 2*beta/3 by positivity) (sq_nonneg lam)
  have hB : weightSum b n 1 ≤ 2*beta/4096^2 := by
    norm_num at hsum hprod hneg ⊢
    nlinarith only [hsum, hprod, hneg, hbeta]
  have h0 := weightSum_nonneg b hb n 1
  have hpow : (5*weightSum b n 1)^2 ≤ (10*beta/4096^2)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h := (actual_fine_moments r b hr hb n d m lo 1 hlo hs).2
  rw [prefix_eq_actual r b (fun y => y^2) n d m lo m 1 0 hz] at h
  exact h.trans (mul_le_mul_of_nonneg_left hpow
    (cutMass_nonneg r hr _ _ _ _ _))

end

end Swarm.BBFM7.FineCarryPayment
