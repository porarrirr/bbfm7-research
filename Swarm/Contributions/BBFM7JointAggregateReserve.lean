import Swarm.Contributions.BBFM7LiteralDyadicPaths
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open Finset
open Swarm.BBFM7.LiteralDyadicPaths

namespace Swarm.BBFM7.JointAggregateReserve

/-- The tilted, finite conditional layer, with the actual continuation. -/
noncomputable def expLayer (r beta : ℝ) (next : ℕ → ℝ) (m lo a : ℕ) : ℝ :=
  ∑ j ∈ range (a+1-lo),
    r^(m-(lo+j)) * next ((lo+j)/2) * Real.exp (beta * (m-(lo+j):ℕ))

/-- An exponential-payoff extension of the literal conditional tail theorem.
The lower cutoff is arbitrary, so this also works at the core root. -/
theorem expLayer_bound (r beta K : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ beta)
    (hK : 1 ≤ K) (hpay : r * (Real.exp beta * K - 1) ≤ K-1)
    (next : ℕ → ℝ) (hn : ∀ j, 0 ≤ next j) (hm : Monotone next)
    (m lo a : ℕ) (ha : a ≤ m) (hl : lo ≤ a) :
    expLayer r beta next m lo a ≤
      Real.exp (beta * (m-a:ℕ)) * K * layerMass r next m lo a := by
  induction a with
  | zero =>
    have h0 : lo = 0 := by omega
    subst lo
    simp only [expLayer, layerMass, Nat.zero_add, Nat.sub_zero, sum_range_one]
    have h := mul_le_mul_of_nonneg_left hK
      (mul_nonneg (pow_nonneg hr m) (hn 0))
    have he := mul_le_mul_of_nonneg_right h (Real.exp_pos (beta * m)).le
    simpa only [one_mul, mul_assoc, mul_comm, mul_left_comm] using he
  | succ a ih =>
    by_cases hla : lo ≤ a
    · let Z := layerMass r next m lo a
      let Z' := layerMass r next m lo (a+1)
      let E := Real.exp (beta * (m-(a+1):ℕ))
      let c := r^(m-(a+1))*next ((a+1)/2)
      have hc : 0 ≤ c := mul_nonneg (pow_nonneg hr _) (hn _)
      have hZ : 0 ≤ Z := sum_nonneg (fun j _ =>
        mul_nonneg (pow_nonneg hr _) (hn _))
      have hz' : Z' = Z+c := by
        dsimp [Z', Z, c, layerMass]
        rw [show a+1+1-lo = (a+1-lo)+1 by omega, sum_range_succ,
          show lo+(a+1-lo)=a+1 by omega]
      have ht : expLayer r beta next m lo (a+1) =
          expLayer r beta next m lo a + c*E := by
        dsimp [expLayer, c, E]
        rw [show a+1+1-lo=(a+1-lo)+1 by omega, sum_range_succ,
          show lo+(a+1-lo)=a+1 by omega]
      have he : Real.exp (beta * (m-a:ℕ)) = E * Real.exp beta := by
        dsimp [E]
        rw [show m-a=m-(a+1)+1 by omega, Nat.cast_add, Nat.cast_one,
          mul_add, mul_one, Real.exp_add]
      have htail : Z ≤ r*Z' := by
        have h := layer_tail r hr next hn hm m lo (a+1) 1 ha (by omega) (by omega)
        simpa [Z,Z'] using h
      have hq : 0 ≤ Real.exp beta*K-1 := by
        have he1 : 1 ≤ Real.exp beta := by
          simpa using Real.exp_le_exp.mpr hb
        nlinarith only [mul_nonneg (sub_nonneg.mpr he1) (show 0 ≤ K by linarith), hK]
      have hp := ih (by omega) hla
      rw [he] at hp
      have h1 := mul_le_mul_of_nonneg_left htail hq
      have h2 := mul_le_mul_of_nonneg_right hpay (show 0 ≤ Z' by rw [hz']; exact add_nonneg hZ hc)
      have h3 : Z'+(Real.exp beta*K-1)*Z ≤ K*Z' := by
        nlinarith only [h1,h2]
      rw [ht]
      change _ ≤ E*K*Z'
      calc
        _ ≤ (E*Real.exp beta)*K*Z+c*E := add_le_add_left hp _
        _ = E*(Z'+(Real.exp beta*K-1)*Z) := by rw [hz']; ring
        _ ≤ E*(K*Z') := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = _ := by ring
    · have hlo : lo=a+1 := by omega
      subst lo
      simp only [expLayer, layerMass, show a+1+1-(a+1)=1 by omega, sum_range_one, Nat.add_zero]
      have hnon : 0 ≤ r^(m-(a+1))*next ((a+1)/2) :=
        mul_nonneg (pow_nonneg hr _) (hn _)
      have h := mul_le_mul_of_nonneg_left hK hnon
      have he := mul_le_mul_of_nonneg_right h (Real.exp_pos (beta*(m-(a+1):ℕ))).le
      simpa only [one_mul, mul_assoc, mul_comm, mul_left_comm] using he

/-- For a Bernoulli parameter p, the geometric excess pays exp(2t).
This proof uses only exp(-tp) >= 1-tp and the elementary inequality
(1-t)(1+t)^2 >= 1 for t in [0,1/2]. -/
theorem geometric_pay (p r t : ℝ) (hp : 0 ≤ p)
    (hr : 0 ≤ r) (hr' : r ≤ 1-p) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    r*(Real.exp (t*p)*Real.exp (2*t)-1) ≤ Real.exp (2*t)-1 := by
  let q := Real.exp (t*p)
  let K := Real.exp (2*t)
  have hq : 0 < q := Real.exp_pos _
  have hK : 0 < K := Real.exp_pos _
  have hinv : q*(1-t*p) ≤ 1 := by
    have h := Real.add_one_le_exp (-t*p)
    rw [show -t*p=-(t*p) by ring, Real.exp_neg] at h
    have h' := mul_le_mul_of_nonneg_left h hq.le
    change q*(-(t*p)+1) ≤ q*q⁻¹ at h'
    rw [mul_inv_cancel₀ hq.ne'] at h'
    nlinarith only [h']
  have hpr : r ≤ 1-t*p := by
    nlinarith only [hr', mul_nonneg hp (show 0 ≤ 1-t by linarith)]
  have hrq : r*q ≤ 1 := (mul_le_mul_of_nonneg_right hpr hq.le).trans
    (by nlinarith only [hinv])
  have hqp : q-1 ≤ t*p*q := by nlinarith only [hinv]
  have h1 := mul_le_mul_of_nonneg_left hqp hr
  have h2 := mul_le_mul_of_nonneg_left hrq (mul_nonneg ht hp)
  have h3 := mul_le_mul_of_nonneg_left (show p ≤ 1-r by linarith) ht
  have h4 : r*(q-1) ≤ t*(1-r) := by nlinarith only [h1,h2,h3]
  have hE : 1+t ≤ Real.exp t := by linarith only [Real.add_one_le_exp t]
  have hE2 := pow_le_pow_left₀ (show 0 ≤ 1+t by linarith) hE 2
  have hEq : Real.exp t ^ 2 = K := by
    dsimp [K]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hEq] at hE2
  have ht2 : t^2 ≤ t/2 := by nlinarith only [mul_nonneg ht (show 0 ≤ 1/2-t by linarith)]
  have hpoly : 1 ≤ (1-t)*(1+t)^2 := by
    nlinarith only [mul_nonneg ht (show 0 ≤ 1-t-t^2 by linarith)]
  have h5 := mul_le_mul_of_nonneg_left hE2 (show 0 ≤ 1-t by linarith)
  have h6 : t*K ≤ K-1 := by nlinarith only [hpoly,h5]
  have h7 := mul_le_mul_of_nonneg_right h4 hK.le
  have h8 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 1-r by linarith)
  change r*(q*K-1) ≤ K-1
  nlinarith only [h7,h8]

noncomputable def weightSum (u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | d+1, w => u w + weightSum u d (2*w)

noncomputable def carry (u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | d+1, w => u w + carry u d (2*w)/2

noncomputable def carrySum (u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | d+1, w => carry u (d+1) w + carrySum u d (2*w)

theorem carry_bounds (u : ℕ → ℝ) (hu : ∀ w, 0 ≤ u w) (d w : ℕ) :
    0 ≤ carry u d w ∧ carry u d w ≤ weightSum u d w ∧
      carrySum u d w + carry u d w ≤ 2*weightSum u d w := by
  induction d generalizing w with
  | zero => simp [carry,carrySum,weightSum]
  | succ d ih =>
    obtain ⟨h0,h1,h2⟩ := ih (2*w)
    simp only [carry,carrySum,weightSum]
    constructor
    · linarith only [hu w,h0]
    constructor <;> linarith only [hu w,h0,h1,h2]

/-- The normalized denominator is the exact literal mass, also for
a root cut lo=1. All deeper cuts are 0. -/
noncomputable def cutMass (r : ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _, _ => 1
  | d+1, m, lo, a, w =>
    layerMass (r w) (fun b => mass r d (m/2) b (2*w)) m lo a

@[simp] theorem cutMass_zero (r : ℕ → ℝ) (d m a w : ℕ) :
    cutMass r d m 0 a w = mass r d m a w := by cases d <;> rfl

noncomputable def scoreMass (r p u : ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, _, _, _, _ => 1
  | d+1, m, lo, a, w =>
    ∑ j ∈ range (a+1-lo), (r w)^(m-(lo+j)) *
      Real.exp (u w*p w*(m-(lo+j):ℕ)) *
      scoreMass r p u d (m/2) 0 ((lo+j)/2) (2*w)

private theorem halfGap (m j : ℕ) (hj : j ≤ m) :
    ((m/2-j/2:ℕ):ℝ) ≤ ((m-j:ℕ):ℝ)/2+1/2 := by
  have h : 2*(m/2-j/2) ≤ m-j+1 := by omega
  have h' : (2:ℝ)*((m/2-j/2:ℕ):ℝ) ≤ ((m-j:ℕ):ℝ)+1 := by exact_mod_cast h
  linarith only [h']

/-- Literal recursive mass bound: the backward carries sum the effect
of every earlier excess on every later weighted lag. No independent
path coordinates or conditional Jensen inequality are needed. -/
theorem score_bound (r p u : ℕ → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hp' : ∀ w, p w ≤ 1/2)
    (hdec : ∀ w, p (2*w) ≤ p w)
    (hr : ∀ w, 0 ≤ r w) (hr' : ∀ w, r w ≤ 1-p w)
    (hu : ∀ w, 0 ≤ u w)
    (d m lo a w : ℕ) (ha : a ≤ m) (hl : lo ≤ a)
    (hU : weightSum u d w ≤ 1/2) :
    scoreMass r p u d m lo a w ≤
      Real.exp (carry u d w * p w * (m-a:ℕ) +
        (9/4)*carrySum u d w-carry u d w/4) *
        cutMass r d m lo a w := by
  induction d generalizing m lo a w with
  | zero => simp [scoreMass,cutMass,carry,carrySum]
  | succ d ih =>
    let b := carry u d (2*w)
    let B := carrySum u d (2*w)
    let t := carry u (d+1) w
    let Z := fun j => mass r d (m/2) j (2*w)
    have hU' : weightSum u d (2*w) ≤ 1/2 := by
      simp only [weightSum] at hU
      linarith only [hU,hu w]
    obtain ⟨hb,_,_⟩ := carry_bounds u hu d (2*w)
    obtain ⟨ht,htU,_⟩ := carry_bounds u hu (d+1) w
    have ht' : t ≤ 1/2 := htU.trans hU
    have htdef : t = u w+b/2 := rfl
    have hB : carrySum u (d+1) w = t+B := rfl
    have h0 : ∀ j, 0 ≤ Z j := fun j => mass_nonneg r hr d (m/2) j (2*w)
    have hM : Monotone Z := mass_mono r hr d (m/2) (2*w)
    have hstep : ∀ j ∈ range (a+1-lo),
      (r w)^(m-(lo+j))*Real.exp (u w*p w*(m-(lo+j):ℕ))*
        scoreMass r p u d (m/2) 0 ((lo+j)/2) (2*w) ≤
      Real.exp ((9/4)*B) *
        ((r w)^(m-(lo+j))*Z ((lo+j)/2)*
          Real.exp ((t*p w)*(m-(lo+j):ℕ))) := by
      intro j hj
      have hj' : lo+j ≤ m := by have := mem_range.mp hj; omega
      have hgap := halfGap m (lo+j) hj'
      have hpg := mul_le_mul_of_nonneg_right (hdec w)
        (show 0 ≤ ((m/2-(lo+j)/2:ℕ):ℝ) by positivity)
      have hpg' := mul_le_mul_of_nonneg_left hgap (hp w)
      have hpay : p (2*w)*((m/2-(lo+j)/2:ℕ):ℝ) ≤
          p w*((m-(lo+j):ℕ):ℝ)/2+1/4 := by
        nlinarith only [hpg,hpg',hp' w]
      have hpay' := mul_le_mul_of_nonneg_left hpay hb
      have hExp :
          u w*p w*((m-(lo+j):ℕ):ℝ) +
            (b*p (2*w)*((m/2-(lo+j)/2:ℕ):ℝ)+(9/4)*B-b/4) ≤
            (9/4)*B+(t*p w)*((m-(lo+j):ℕ):ℝ) := by
        rw [htdef]
        nlinarith only [hpay']
      have hIH := ih (m/2) 0 ((lo+j)/2) (2*w) (by omega) (by omega) hU'
      rw [cutMass_zero] at hIH
      change _ ≤ Real.exp (b*p (2*w)*(m/2-(lo+j)/2:ℕ)+(9/4)*B-b/4)*Z ((lo+j)/2) at hIH
      calc
        _ ≤ (r w)^(m-(lo+j))*Real.exp (u w*p w*(m-(lo+j):ℕ))*
          (Real.exp (b*p (2*w)*(m/2-(lo+j)/2:ℕ)+(9/4)*B-b/4)*Z ((lo+j)/2)) :=
          mul_le_mul_of_nonneg_left hIH
            (mul_nonneg (pow_nonneg (hr w) _) (Real.exp_pos _).le)
        _ = ((r w)^(m-(lo+j))*Z ((lo+j)/2))*
          Real.exp (u w*p w*(m-(lo+j):ℕ)+
            (b*p (2*w)*(m/2-(lo+j)/2:ℕ)+(9/4)*B-b/4)) := by
          rw [Real.exp_add]; ring
        _ ≤ _ := by
          rw [show Real.exp ((9/4)*B)*((r w)^(m-(lo+j))*Z ((lo+j)/2)*
            Real.exp (t*p w*(m-(lo+j):ℕ))) =
              ((r w)^(m-(lo+j))*Z ((lo+j)/2))*
                Real.exp ((9/4)*B+t*p w*(m-(lo+j):ℕ)) by rw [Real.exp_add]; ring]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp)
            (mul_nonneg (pow_nonneg (hr w) _) (h0 _))
    have hsum := sum_le_sum hstep
    rw [← mul_sum] at hsum
    have hlocal := expLayer_bound (r w) (t*p w) (Real.exp (2*t)) (hr w)
      (mul_nonneg ht (hp w)) (by simpa using Real.exp_le_exp.mpr (show 0 ≤ 2*t by linarith))
      (geometric_pay (p w) (r w) t (hp w) (hr w) (hr' w) ht ht')
      Z h0 hM m lo a ha hl
    change scoreMass r p u (d+1) m lo a w ≤ _ at hsum
    change _ ≤ Real.exp ((9/4)*B)*expLayer (r w) (t*p w) Z m lo a at hsum
    rw [hB]
    change _ ≤ Real.exp (t*p w*(m-a:ℕ)+(9/4)*(t+B)-t/4)*
      layerMass (r w) Z m lo a
    calc
      _ ≤ _ := hsum
      _ ≤ Real.exp ((9/4)*B)*(Real.exp (t*p w*(m-a:ℕ))*Real.exp (2*t)*
        layerMass (r w) Z m lo a) :=
        mul_le_mul_of_nonneg_left hlocal (Real.exp_pos _).le
      _ = _ := by
        rw [show t*p w*(m-a:ℕ)+(9/4)*(t+B)-t/4 =
          (9/4)*B+(t*p w*(m-a:ℕ)+2*t) by ring, Real.exp_add, Real.exp_add]
        ring

/-- The actual weighted tail mass: on terminating paths the accumulated
score has reached the requested threshold. -/
noncomputable def eventScore (r p u : ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, _, _, _, _, T => if T ≤ 0 then 1 else 0
  | d+1, m, lo, a, w, T =>
    ∑ j ∈ range (a+1-lo), (r w)^(m-(lo+j)) *
      eventScore r p u d (m/2) 0 ((lo+j)/2) (2*w)
        (T-u w*p w*(m-(lo+j):ℕ))

theorem markov_score (r p u : ℕ → ℝ) (hr : ∀ w, 0 ≤ r w)
    (d m lo a w : ℕ) (T : ℝ) :
    eventScore r p u d m lo a w T ≤
      Real.exp (-T)*scoreMass r p u d m lo a w := by
  induction d generalizing m lo a w T with
  | zero =>
    simp only [eventScore,scoreMass,mul_one]
    split_ifs with h
    · simpa using Real.exp_le_exp.mpr (show 0 ≤ -T by linarith)
    · positivity
  | succ d ih =>
    simp only [eventScore,scoreMass,mul_sum]
    apply sum_le_sum
    intro j _
    calc
      _ ≤ (r w)^(m-(lo+j)) *
        (Real.exp (-(T-u w*p w*(m-(lo+j):ℕ)))*
          scoreMass r p u d (m/2) 0 ((lo+j)/2) (2*w)) :=
        mul_le_mul_of_nonneg_left (ih _ _ _ _ _) (pow_nonneg (hr w) _)
      _ = _ := by
        rw [show -(T-u w*p w*(m-(lo+j):ℕ)) =
          -T+u w*p w*(m-(lo+j):ℕ) by ring, Real.exp_add]
        ring

private theorem exp_nine_quarters : Real.exp (9/4:ℝ) ≤ 10 := by
  have h1 := Real.exp_bound' (x := (1:ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by decide)
  have h2 := Real.exp_bound' (x := (1/4:ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h1 h2
  have h3 : Real.exp 1 ≤ 11/4 := by linarith
  have h4 : Real.exp (1/4) ≤ 13/10 := by linarith
  rw [show (9/4:ℝ)=1+(1+1/4) by norm_num, Real.exp_add, Real.exp_add]
  calc
    _ ≤ (11/4)*((11/4)*(13/10)) :=
      mul_le_mul h3 (mul_le_mul h3 h4 (Real.exp_pos _).le (by norm_num))
        (by positivity) (by norm_num)
    _ ≤ _ := by norm_num

/-- Joint reserve loss at a full-capacity root: this is an unnormalized
bound, valid even if the path mass vanishes. -/
theorem joint_tail (r p u : ℕ → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hp' : ∀ w, p w ≤ 1/2)
    (hdec : ∀ w, p (2*w) ≤ p w)
    (hr : ∀ w, 0 ≤ r w) (hr' : ∀ w, r w ≤ 1-p w)
    (hu : ∀ w, 0 ≤ u w)
    (d m lo w : ℕ) (hl : lo ≤ m) (hU : weightSum u d w ≤ 1/2)
    (T : ℝ) :
    eventScore r p u d m lo m w T ≤
      10*Real.exp (-T)*cutMass r d m lo m w := by
  obtain ⟨hb,_,hB⟩ := carry_bounds u hu d w
  have hE : carry u d w*p w*(m-m:ℕ)+(9/4)*carrySum u d w-carry u d w/4 ≤ 9/4 := by
    simp only [Nat.sub_self,Nat.cast_zero,mul_zero,zero_add]
    linarith only [hb,hB,hU]
  have hZ : 0 ≤ cutMass r d m lo m w := by
    cases d with
    | zero => simp [cutMass]
    | succ d =>
      dsimp [cutMass, layerMass]
      exact sum_nonneg (fun j _ => mul_nonneg (pow_nonneg (hr w) _)
        (mass_nonneg r hr d (m/2) ((lo+j)/2) (2*w)))
  have h := score_bound r p u hp hp' hdec hr hr' hu d m lo m w (le_refl _) hl hU
  calc
    _ ≤ Real.exp (-T)*scoreMass r p u d m lo m w := by
      exact markov_score r p u hr d m lo m w T
    _ ≤ Real.exp (-T)*(Real.exp (carry u d w*p w*(m-m:ℕ)+
        (9/4)*carrySum u d w-carry u d w/4)*cutMass r d m lo m w) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ ≤ Real.exp (-T)*(10*cutMass r d m lo m w) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hE).trans exp_nine_quarters) hZ)
        (Real.exp_pos _).le
    _ = _ := by ring


/-- Bernoulli probability of a bit at a literal dyadic stride. -/
noncomputable def refProb (z : ℝ) (w : ℕ) : ℝ := z^w/(1+z^w)

theorem refProb_bounds (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (w : ℕ) :
    0 ≤ refProb z w ∧ refProb z w ≤ 1/2 := by
  have hx : z^w ≤ 1 := pow_le_one₀ hz hz1
  have hx0 : 0 ≤ z^w := pow_nonneg hz _
  unfold refProb
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < 1+z^w)).2
    linarith

theorem refProb_double (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (w : ℕ) :
    refProb z (2*w) ≤ refProb z w := by
  unfold refProb
  rw [show 2*w=w*2 by omega,pow_mul]
  have hx : z^w ≤ 1 := pow_le_one₀ hz hz1
  have hx0 : 0 ≤ z^w := pow_nonneg hz _
  have h := mul_nonneg hx0 (sub_nonneg.mpr hx)
  apply (div_le_div_iff₀ (by positivity : 0 < 1+(z^w)^2)
    (by positivity : 0 < 1+z^w)).2
  nlinarith only [h]

theorem ratio_le_one_sub (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (w : ℕ) :
    tiltRatio z w ≤ 1-refProb z w := by
  unfold tiltRatio refProb
  rw [show 2*w=w*2 by omega,pow_mul]
  have hx : z^w ≤ 1 := pow_le_one₀ hz hz1
  have hx0 : 0 ≤ z^w := pow_nonneg hz _
  have hp : 0 < 1+z^w := by positivity
  rw [show 1-z^w/(1+z^w) = 1/(1+z^w) by field_simp; ring]
  apply (div_le_div_iff₀ (sq_pos_of_pos hp) hp).2
  have h := mul_le_mul_of_nonneg_right
    (show (z^w)^2 ≤ z^w by nlinarith only [mul_nonneg hx0 (sub_nonneg.mpr hx)]) hp.le
  nlinarith only [h]

noncomputable def strideWeight (W : ℝ) (w : ℕ) : ℝ :=
  if (w:ℝ) ≤ W then (w:ℝ)^2 else 0

theorem weightSum_nonneg (u : ℕ → ℝ) (hu : ∀ w, 0 ≤ u w) (d w : ℕ) :
    0 ≤ weightSum u d w := by
  induction d generalizing w with
  | zero => simp [weightSum]
  | succ d ih => exact add_nonneg (hu w) (ih (2*w))

theorem weightSum_scale (u : ℕ → ℝ) (a : ℝ) (d w : ℕ) :
    weightSum (fun j => a*u j) d w = a*weightSum u d w := by
  induction d generalizing w with
  | zero => simp [weightSum]
  | succ d ih => simp only [weightSum,ih]; ring

theorem strideWeight_nonneg (W : ℝ) (w : ℕ) : 0 ≤ strideWeight W w := by
  unfold strideWeight
  split_ifs <;> positivity

theorem strideSum_zero (W : ℝ) (d w : ℕ) (hw : W < (w:ℝ)) :
    weightSum (strideWeight W) d w = 0 := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    have hnext : W < ((2*w:ℕ):ℝ) := by
      push_cast
      linarith only [hw,show 0 ≤ (w:ℝ) by positivity]
    have hzero : strideWeight W w = 0 := by
      simp [strideWeight, not_le.mpr hw]
    simp only [weightSum]
    rw [hzero, zero_add]
    exact ih (2*w) hnext

/-- Exact finite dyadic geometric square sum, no infinite-series
approximation and no sampled stride assumption. -/
theorem strideSum_budget (W : ℝ) (d w : ℕ) (hw : (w:ℝ) ≤ W) :
    3*weightSum (strideWeight W) d w+(w:ℝ)^2 ≤ 4*W^2 := by
  induction d generalizing w with
  | zero =>
    have hsq := pow_le_pow_left₀ (show 0 ≤ (w:ℝ) by positivity) hw 2
    simp only [weightSum,mul_zero,zero_add]
    linarith only [hsq,sq_nonneg W]
  | succ d ih =>
    by_cases hnext : ((2*w:ℕ):ℝ) ≤ W
    · have h := ih (2*w) hnext
      push_cast at h
      simp [weightSum,strideWeight,hw]
      nlinarith only [h]
    · have h := strideSum_zero W d (2*w) (lt_of_not_ge hnext)
      simp only [weightSum]
      rw [h,add_zero]
      unfold strideWeight
      simp [hw]
      have hsq := pow_le_pow_left₀ (show 0 ≤ (w:ℝ) by positivity) hw 2
      linarith only [hsq]

/-- Actual reserve-loss event in #143 §4, with S the literal finite sum
of retained dyadic stride squares, and threshold R >= V/8.
The only variance premise is the separate reference bound from #234.
The root cut covers P, (1+X)C and C by #180. -/
theorem literal_reserve_tail (z N L V : ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hN : 0 ≤ N) (hL : 1 ≤ L)
    (hV : N*L^2/2 ≤ V) (d m lo : ℕ) (hl : lo ≤ m) :
    let S := weightSum (strideWeight (8*L)) (d+1) 1
    let u := fun w => (1/(2*S))*strideWeight (8*L) w
    eventScore (tiltRatio z) (refProb z) u (d+1) m lo m 1 (V/(32*S)) ≤
      10*Real.exp (-3*N/16384)*cutMass (tiltRatio z) (d+1) m lo m 1 := by
  dsimp only
  let S := weightSum (strideWeight (8*L)) (d+1) 1
  let u := fun w => (1/(2*S))*strideWeight (8*L) w
  have h1 : (1:ℝ) ≤ 8*L := by linarith
  have hS : 0 < S := by
    have h := weightSum_nonneg (strideWeight (8*L)) (strideWeight_nonneg _) d 2
    change 0 < strideWeight (8*L) 1+weightSum (strideWeight (8*L)) d (2*1)
    simp [strideWeight,h1]
    change 0 < 1+weightSum (strideWeight (8*L)) d 2
    linarith only [h]
  have hu : ∀ w, 0 ≤ u w := fun w =>
    mul_nonneg (div_nonneg (by norm_num) (by positivity)) (strideWeight_nonneg _ _)
  have hU : weightSum u (d+1) 1 ≤ 1/2 := by
    change weightSum (fun w => (1/(2*S))*strideWeight (8*L) w) (d+1) 1 ≤ _
    rw [weightSum_scale]
    change (1/(2*S))*S ≤ _
    have hn : S ≠ 0 := hS.ne'
    field_simp [hn]
    linarith
  have hSbound : 3*S ≤ 256*L^2 := by
    have h := strideSum_budget (8*L) (d+1) 1 (by simpa using h1)
    nlinarith only [h]
  have hthreshold : 3*N/16384 ≤ V/(32*S) := by
    apply (le_div_iff₀ (by positivity : 0 < 32*S)).2
    have h := mul_le_mul_of_nonneg_left hSbound hN
    nlinarith only [h,hV]
  have h := joint_tail (tiltRatio z) (refProb z) u
    (fun w => (refProb_bounds z hz hz1 w).1)
    (fun w => (refProb_bounds z hz hz1 w).2)
    (refProb_double z hz hz1) (tiltRatio_nonneg z hz)
    (ratio_le_one_sub z hz hz1) hu (d+1) m lo 1 hl hU (V/(32*S))
  have hZ : 0 ≤ cutMass (tiltRatio z) (d+1) m lo m 1 := by
    dsimp [cutMass, layerMass]
    exact sum_nonneg (fun j _ => mul_nonneg (pow_nonneg (tiltRatio_nonneg z hz 1) _)
      (mass_nonneg (tiltRatio z) (tiltRatio_nonneg z hz) d (m/2) ((lo+j)/2) 2))
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hthreshold])) (by norm_num)) hZ)


end Swarm.BBFM7.JointAggregateReserve

#print axioms Swarm.BBFM7.JointAggregateReserve.expLayer_bound
#print axioms Swarm.BBFM7.JointAggregateReserve.score_bound
#print axioms Swarm.BBFM7.JointAggregateReserve.joint_tail

#print axioms Swarm.BBFM7.JointAggregateReserve.literal_reserve_tail
