import Swarm.Contributions.BBFM7ConcreteAngularWitness
import Swarm.Contributions.BBFM7DirectedCoverageCross

/-! The actual #427 real upper-envelope expressions are no larger
than the original #422 executable outward payments. This is stronger
than just bounding the integral a second time: it allows direct use
of the existing SlabsOK/GaussianOK assembly. The power-specific
angular witnesses and this comparison discharge all angular
hypotheses of the individual literal arc payments. -/

open Finset MeasureTheory Set
open scoped Interval BigOperators

namespace Swarm.BBFM7.ConcreteAngularIntegral

open DirectedScalarReplay LiteralRowTransport
open SlabQuadrature SlabSourceBounds SignedSlabPayments SignedGaussianClosure
open ConcreteAngularTable ConcreteAngularWitness
open DirectedQuadratureSoundness DirectedCoverageCross LiteralHighTail128
open OuterFourierDamping OuterUnconditionalCurvature ReferenceVariance
open ActualGaussianIntegral ExactShiftedGaussian ActualSignedArc128
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits

noncomputable section
set_option maxHeartbeats 4000000

/-- Exact rational secant weights cast to the real weights in #427.
Both weights are nonnegative, so directed exp upper endpoints
and the final upward rounding can be applied independently. -/
theorem secantReal_le_directed (d a b : ℚ) (r : ℕ)
    (hd : 0≤d) (ha : 0≤a) (hab : a≤b) :
    secantReal (d:ℝ) (a:ℝ) (b:ℝ) r≤(secant d a b r:ℝ) := by
  by_cases h : a=b
  · subst b
    simp [secantReal,secant]
  have hab' : a<b := lt_of_le_of_ne hab h
  have habR : (a:ℝ)<(b:ℝ) := by exact_mod_cast hab'
  have haR : (0:ℝ)≤a := by exact_mod_cast ha
  let v := (b^(r+1)-a^(r+1))/(r+1:ℚ)
  let v2 := (b^(r+3)-a^(r+3))/(r+3:ℚ)
  let w := (v2-a*a*v)/(b*b-a*a)
  have hv : (v:ℝ)=SlabQuadrature.mass r (a:ℝ) (b:ℝ) := by
    unfold SlabQuadrature.mass v
    push_cast
    rfl
  have hv2 : (v2:ℝ)=SlabQuadrature.mass (r+2) (a:ℝ) (b:ℝ) := by
    unfold SlabQuadrature.mass v2
    push_cast
    ring_nf
  have hw : (w:ℝ)=SlabQuadrature.secantMass r (a:ℝ) (b:ℝ) := by
    unfold w SlabQuadrature.secantMass
    push_cast
    rw [hv,hv2]
    ring
  have hmass := secant_mass_bounds r (a:ℝ) (b:ℝ) haR habR
  have eA := (expBox_sound (d*a*a) (by positivity)).2
  have eB := (expBox_sound (d*b*b) (by have := ha.trans hab; positivity)).2
  have hA : Real.exp (-(d:ℝ)*(a:ℝ)^2)≤((expBox (d*a*a)).2:ℝ) := by
    convert eA using 2
    push_cast
    ring
  have hB : Real.exp (-(d:ℝ)*(b:ℝ)^2)≤((expBox (d*b*b)).2:ℝ) := by
    convert eB using 2
    push_cast
    ring
  unfold secantReal secant
  rw [ite_eq_right (ne_of_lt habR),ite_eq_right h]
  change _≤(up ((expBox (d*a*a)).2*(v-w)+(expBox (d*b*b)).2*w):ℝ)
  apply le_trans _ (ru _)
  push_cast
  rw [hv,hw]
  exact add_le_add (mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr hmass.2))
    (mul_le_mul_of_nonneg_right hB hmass.1)

private lemma tail_step (d a : ℚ) (ha : a≠0) (n : ℕ) :
    tail d a (2*(n+1)) =
      up ((a^(2*n+1)*(expBox (d*a*a)).2+
        ((2*n+1:ℕ):ℚ)*tail d a (2*n))/(2*d)) := by
  have h0 : (2*n)%2=0 := by omega
  have h1 : (2*(n+1))%2=0 := by omega
  have h2 : (2*n)/2=n := by omega
  have h3 : (2*(n+1))/2=n+1 := by omega
  simp [tail,ha,h0,h1,h2,h3,List.range_succ,List.foldl_append]

private lemma full_eq (d : ℝ) (hd : 0<d) (n : ℕ) :
    evenTail d 0 n = ∫ s in Ioi (0:ℝ),s^(2*n)*Real.exp (-d*s^2) := by
  induction n with
  | zero =>
    symm
    simpa [evenTail] using (gauss_moment_0 (d := d))
  | succ n ih =>
    rw [evenTail,ih,show 2*(n+1)=2*n+2 by omega,gauss_moment_step hd (2*n)]
    rw [zero_pow (by omega : 2*n+1≠0)]
    push_cast
    ring

/-- The real tail expression, including its Mills-minimum base,
is bounded by the directed integer evaluator's very same recurrence. -/
theorem evenTail_le_directed (d a : ℚ) (n : ℕ)
    (hd : 1/(2*(grid:ℚ))≤d) (ha : 0≤a) :
    evenTail (d:ℝ) (a:ℝ) n≤(tail d a (2*n):ℝ) := by
  have hdq : 0<d := (by norm_num [grid] : (0:ℚ)<1/(2*(grid:ℚ))).trans_le hd
  have hdR : (0:ℝ)<d := by exact_mod_cast hdq
  by_cases haz : a=0
  · subst a
    rw [Rat.cast_zero,full_eq _ hdR]
    simpa [tail] using gaussianI_sound_even d hd n
  have ha' : 0<a := lt_of_le_of_ne ha (Ne.symm haz)
  have haR : (0:ℝ)<a := by exact_mod_cast ha'
  have he : Real.exp (-(d:ℝ)*(a:ℝ)^2)≤((expBox (d*a*a)).2:ℝ) := by
    have h := (expBox_sound (d*a*a) (by positivity)).2
    convert h using 2
    push_cast
    ring
  induction n with
  | zero =>
    have hfull : (∫ s in Ioi (0:ℝ),Real.exp (-(d:ℝ)*s^2)) =
        Real.sqrt (Real.pi/(d:ℝ))/2 := by
      simpa only [pow_zero,one_mul] using (gauss_moment_0 (d := (d:ℝ)))
    have h0 : Real.sqrt (Real.pi/(d:ℝ))/2≤(gaussianI d 0:ℝ) := by
      have h := gaussianI_sound_even d hd 0
      simpa only [Nat.mul_zero,pow_zero,one_mul,hfull] using h
    have h1 : Real.exp (-(d:ℝ)*(a:ℝ)^2)/(2*(d:ℝ)*(a:ℝ))≤
        ((expBox (d*a*a)).2:ℝ)/(2*(d:ℝ)*(a:ℝ)) :=
      div_le_div_of_nonneg_right he (by positivity)
    have hzR : (a:ℝ)≠0 := haR.ne'
    simp only [evenTail,ite_eq_right hzR,Nat.mul_zero]
    rw [show tail d a 0=up (min (gaussianI d 0) ((expBox (d*a*a)).2/(2*d*a))) by simp [tail,haz] ]
    have hmin : min (Real.sqrt (Real.pi/(d:ℝ))/2)
        (Real.exp (-(d:ℝ)*(a:ℝ)^2)/(2*(d:ℝ)*(a:ℝ))) ≤
        ((min (gaussianI d 0) ((expBox (d*a*a)).2/(2*d*a)):ℚ):ℝ) := by
      push_cast [Rat.cast_min]
      exact min_le_min h0 h1
    exact hmin.trans (ru _)
  | succ n ih =>
    rw [evenTail,tail_step d a haz n]
    apply le_trans _ (ru _)
    push_cast
    exact div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left he (pow_nonneg haR.le _))
        (mul_le_mul_of_nonneg_left ih (by positivity))) (by positivity)

theorem evenMoment_le_directed (d a : ℚ) (b : Option ℚ) (n : ℕ)
    (hd : 1/(2*(grid:ℚ))≤d) (ha : 0≤a)
    (hab : ∀ v, b=some v → a≤v) :
    evenMoment (d:ℝ) (a:ℝ) (b.map (fun y => (y:ℝ))) n≤
      (moment d a b (2*n):ℝ) := by
  cases b with
  | none => exact evenTail_le_directed d a n hd ha
  | some b =>
    have hab' := hab b rfl
    have hd0 : 0≤d := (by norm_num [grid] : (0:ℚ)≤1/(2*(grid:ℚ))).trans hd
    have hm : a≤(a+b)/2 := by linarith only [hab']
    have hm' : (a+b)/2≤b := by linarith only [hab']
    have h1 := secantReal_le_directed d a ((a+b)/2) (2*n) hd0 ha hm
    have h2 := secantReal_le_directed d ((a+b)/2) b (2*n) hd0 (ha.trans hm) hm'
    unfold evenMoment moment arc
    push_cast at h1 h2 ⊢
    exact add_le_add h1 h2

lemma base_grid (c : Cell) (B : Option ℚ) (q : ℕ)
    (hd : 0<damp (groups (rows c) B) c.N q (vu c)) :
    1/(2*(grid:ℚ))≤damp (groups (rows c) B) c.N q (vu c) :=
  (by norm_num [grid] : (1:ℚ)/(2*(grid:ℚ))≤1/(grid:ℚ)).trans
    (damp_positive_grid _ _ _ _ hd)

/-- No angular, reward or quadrature hypothesis remains in the
witness extracted from the actual checker. Only literal cell/slab
containment and the checker's positive damping guard are needed. -/
theorem directed_reward_witness (c : Cell) (hc : CellOK c) (B : Option ℚ)
    (hB : 0≤beta B) (q : ℕ) (hvu : 0<vu c)
    (hd : 0<damp (groups (rows c) B) c.N q (vu c))
    (a : ℚ) (b : Option ℚ) (ha : 0≤a) (hab : ∀ v, b=some v → a≤v)
    (n power : ℕ) (hp : 0<power) :
    let d := damp (groups (rows c) B) c.N q (vu c)
    ∃ w : AngularCell, AngularOK c.m c.lam q w ∧
      w.beta=(beta B:ℝ) ∧ w.damp=(d:ℝ) ∧
      powerPayment w (a:ℝ) (b.map (fun y => (y:ℝ))) n power≤
        (DirectedScalarReplay.reward (groups (rows c) B) c.N a b d (2*n) (vu c) power:ℝ) := by
  exact actual_reward_witness c hc B hB q hvu hd a b n power hp
    (fun x hx => evenMoment_le_directed x a b n ((base_grid c B q hd).trans hx) ha hab)

theorem directed_gaussian_witness (c : Cell) (hc : CellOK c) (U : Option ℚ)
    (hvu : 0<vu c) (hv : 0<V c.m c.lam) (hamin : 16/25≤amin c U)
    (a : ℚ) (b : Option ℚ) (ha : 0≤a) (hab : ∀ v, b=some v → a≤v)
    (n : ℕ) :
    ∃ w : AngularCell, GaussianOK c.m c.lam w ∧
      rewardPayment w (a:ℝ) (b.map (fun y => (y:ℝ))) n≤
        (DirectedScalarReplay.reward (groups (rows c) none) c.N a b
          (amin c U/2) (2*n) (vu c) 1:ℝ) := by
  have hd : 1/(2*(grid:ℚ))≤amin c U/2 := by
    norm_num [grid]
    linarith only [hamin]
  obtain ⟨w,hw,hpay⟩ := actual_gaussian_reward_witness c hc U hvu hv hamin
    a b n 1 (by decide) (fun x hx => evenMoment_le_directed x a b n (hd.trans hx) ha hab)
  exact ⟨w,hw,by simpa only [onePayment] using hpay⟩

/-- Concrete angular-to-integral transport for the actual middle
Fourier arc. This has no supplied AngularOK, SlabsOK, row, reward
or integral premise. The actual interval endpoints are the only
geometric inputs (supplied by #434's middle partition). -/
theorem literal_middle_arc (c : Cell) (hc : CellOK c) (k : ℕ) (B a : ℚ)
    (b : Option ℚ) (l u : ℝ) (hB : 0≤B) (hvu : 0<vu c)
    (hv : 0<V c.m c.lam)
    (hd : 0<damp (groups (rows c) (some B)) c.N 0 (vu c))
    (ha : 0≤a) (hab : ∀ v, b=some v → a≤v)
    (hal : (a:ℝ)≤l) (hlu : l≤u)
    (hub : ∀ v, b=some v → u≤(v:ℝ))
    (hcut : u/R c.m c.lam≤(B:ℝ)*c.lam) :
    (∫ s in l..u,normalizedTailIntegrand c.m k c.lam s)≤
      (DirectedScalarReplay.reward (groups (rows c) (some B)) c.N a b
        (damp (groups (rows c) (some B)) c.N 0 (vu c)) 2 (vu c) 1:ℝ) := by
  obtain ⟨w,hw,hbeta,_,hpay⟩ := directed_reward_witness c hc (some B) hB 0 hvu hd
    a b ha hab 1 1 (by decide)
  have hb : ∀ v : ℝ, b.map (fun y => (y:ℝ))=some v → u≤v := by
    intro v h
    cases b with
    | none => simp at h
    | some x =>
      injection h with hxv
      rw [← hxv]
      exact hub x rfl
  have hcut' : u/R c.m c.lam≤w.beta*c.lam := by rw [hbeta]; exact hcut
  exact (middle_integral_payment c.m k c.lam w hc.lpos hv hw (a:ℝ) l u
    (b.map (fun y => (y:ℝ))) (by exact_mod_cast ha) hal hlu hb hcut').trans
    (by simpa only [onePayment] using hpay)

/-- Concrete absolute Gaussian reference tail with the unchanged
finite/none amin and the literal selected reward. -/
theorem literal_gaussian_tail (c : Cell) (hc : CellOK c) (k : ℕ)
    (U : Option ℚ) (a : ℚ) (s0 : ℝ) (hvu : 0<vu c)
    (hv : 0<V c.m c.lam) (hamin : 16/25≤amin c U)
    (ha : 0≤a) (has : (a:ℝ)≤s0) :
    (∫ s in Ioi s0,normalizedCurve (depth c.m) c.m (ztilt c.lam)
      (V c.m c.lam) k s)≤
      (DirectedScalarReplay.reward (groups (rows c) none) c.N a none
        (amin c U/2) 2 (vu c) 1:ℝ) := by
  obtain ⟨w,hw,hpay⟩ := directed_gaussian_witness c hc U hvu hv hamin a none ha
    (by simp) 1
  exact (gaussian_reference_tail c.m k c.lam (a:ℝ) s0 w hc.lpos hv hw
    (by exact_mod_cast ha) has).trans hpay

#print axioms evenMoment_le_directed
#print axioms directed_reward_witness
#print axioms literal_middle_arc
#print axioms literal_gaussian_tail

end
end Swarm.BBFM7.ConcreteAngularIntegral
