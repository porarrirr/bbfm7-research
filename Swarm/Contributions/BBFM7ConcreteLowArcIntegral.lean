import Swarm.Contributions.BBFM7ConcreteAngularIntegral

/-! Direct low-arc and reference lattice endpoints. The actual
probability law remains jointExpect. No independent lags, abstract
AngularOK or supplied mixed-integral bound. For the cross term the
power-two witness is extracted independently, and #434 eliminates
the Young parameter including its zero cases. -/

open MeasureTheory Set
open scoped Interval

namespace Swarm.BBFM7.ConcreteLowArcIntegral

open ReferenceVariance OuterUnconditionalCurvature ActualSignedArc128
open ActualGaussianIntegral ExactShiftedGaussian
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open SlabSourceBounds SlabQuadrature SignedSlabPayments SignedGaussianClosure
open DirectedScalarReplay DirectedCoverageCross
open ConcreteAngularTable ConcreteAngularWitness ConcreteAngularIntegral

noncomputable section
set_option maxHeartbeats 4000000

def lowD (c : Cell) (B : ℚ) : ℚ :=
  damp (groups (rows c) (some B)) c.N 2 (vu c)

def lowReward (c : Cell) (B a : ℚ) (b : Option ℚ) (n power : ℕ) : ℚ :=
  DirectedScalarReplay.reward (groups (rows c) (some B)) c.N a b
    (lowD c B) (2*n) (vu c) power

lemma map_upper (b : Option ℚ) (u : ℝ)
    (h : ∀ v, b=some v → u≤(v:ℝ)) :
    ∀ v : ℝ, b.map (fun x => (x:ℝ))=some v → u≤v := by
  intro v hv
  cases b with
  | none => simp at hv
  | some x =>
    injection hv with hv
    rw [← hv]
    exact h x rfl

theorem literal_fourth_arc (c : Cell) (hc : CellOK c)
    (B a : ℚ) (b : Option ℚ) (l u b4 : ℝ)
    (hB : 0≤B) (hvu : 0<vu c) (hv : 0<V c.m c.lam) (hd : 0<lowD c B)
    (ha : 0≤a) (hab : ∀ v, b=some v → a≤v)
    (hal : (a:ℝ)≤l) (hlu : l≤u) (hub : ∀ v, b=some v → u≤(v:ℝ))
    (hcut : u/R c.m c.lam≤(B:ℝ)*c.lam)
    (hsmall : u/R c.m c.lam≤9*c.lam/32) (hb4 : 0≤b4)
    (h4 : maxMoment (depth c.m) c.m (ztilt c.lam) fourthWeight≤
      24*b4*(R c.m c.lam)^4) :
    (∫ s in l..u,errorFourth c.m c.lam s)≤b4*(lowReward c B a b 3 1:ℝ) := by
  obtain ⟨w,hw,hbeta,_,hpay⟩ := directed_reward_witness c hc (some B) hB 2 hvu hd
    a b ha hab 3 1 (by decide)
  have hcut' : u/R c.m c.lam≤w.beta*c.lam := by rw [hbeta]; exact hcut
  have h := fourth_integral_payment c.m c.lam b4 w hc.lpos hv hw hb4 h4
    (a:ℝ) l u (b.map (fun x => (x:ℝ))) (by exact_mod_cast ha) hal hlu
    (map_upper b u hub) hcut' hsmall
  have hpay' : rewardPayment w (a:ℝ) (b.map (fun x => (x:ℝ))) 3≤
      (lowReward c B a b 3 1:ℝ) := by
    unfold lowReward lowD
    simpa only [onePayment] using hpay
  exact h.trans (mul_le_mul_of_nonneg_left hpay' hb4)

theorem literal_pair_arc (c : Cell) (hc : CellOK c)
    (B a : ℚ) (b : Option ℚ) (l u b3 : ℝ)
    (hB : 0≤B) (hvu : 0<vu c) (hv : 0<V c.m c.lam) (hd : 0<lowD c B)
    (ha : 0≤a) (hab : ∀ v, b=some v → a≤v)
    (hal : (a:ℝ)≤l) (hlu : l≤u) (hub : ∀ v, b=some v → u≤(v:ℝ))
    (hcut : u/R c.m c.lam≤(B:ℝ)*c.lam)
    (hsmall : u/R c.m c.lam≤9*c.lam/32)
    (h3 : maxMoment (depth c.m) c.m (ztilt c.lam) cubicWeight≤
      6*b3*(R c.m c.lam)^3) :
    (∫ s in l..u,errorPair c.m c.lam s)≤(b3^2/2)*(lowReward c B a b 4 1:ℝ) := by
  obtain ⟨w,hw,hbeta,_,hpay⟩ := directed_reward_witness c hc (some B) hB 2 hvu hd
    a b ha hab 4 1 (by decide)
  have hcut' : u/R c.m c.lam≤w.beta*c.lam := by rw [hbeta]; exact hcut
  have h := pair_integral_payment c.m c.lam b3 w hc.lpos hv hw h3
    (a:ℝ) l u (b.map (fun x => (x:ℝ))) (by exact_mod_cast ha) hal hlu
    (map_upper b u hub) hcut' hsmall
  have hpay' : rewardPayment w (a:ℝ) (b.map (fun x => (x:ℝ))) 4≤
      (lowReward c B a b 4 1:ℝ) := by
    unfold lowReward lowD
    simpa only [onePayment] using hpay
  exact h.trans (mul_le_mul_of_nonneg_left hpay' (by positivity))

/-- Exact #422 cross-slab formula. The first moment uses the base
Gaussian J; the second uses the independently minimized doubled
extra K. No nonzero Ap, J or K premise, and no actual independence. -/
theorem literal_cross_arc (c : Cell) (hc : CellOK c)
    (B a An Ap : ℚ) (b : Option ℚ) (l u scale bx : ℝ)
    (hB : 0≤B) (hvu : 0<vu c) (hv : 0<V c.m c.lam) (hd : 0<lowD c B)
    (ha : 0≤a) (hab : ∀ v, b=some v → a≤v)
    (hal : (a:ℝ)≤l) (hlu : l≤u) (hub : ∀ v, b=some v → u≤(v:ℝ))
    (hcut : u/R c.m c.lam≤(B:ℝ)*c.lam)
    (hsmall : u/R c.m c.lam≤9*c.lam/32)
    (hscale : 0<scale) (hbx : 0≤bx) (hAn0 : 0≤An) (hAp0 : 0≤Ap)
    (hAn : E c.m c.lam (adverse c.m c.lam scale)≤(An:ℝ))
    (hAp : E c.m c.lam (fun p => (adverse c.m c.lam scale p)^2)≤(Ap:ℝ)^2)
    (hx : scale*maxMoment (depth c.m) c.m (ztilt c.lam) cubicWeight≤
      6*bx*c.lam*(R c.m c.lam)^4) :
    let J := moment (lowD c B) a b 6
    let K := lowReward c B a b 3 2
    (∫ s in l..u,errorCross c.m c.lam s)≤
      bx*(up (min (An*J) (Ap*sqrtUp (J*K))):ℝ) := by
  let J := moment (lowD c B) a b 6
  let K := lowReward c B a b 3 2
  let bR := b.map (fun x => (x:ℝ))
  obtain ⟨w,hw,hbeta,hdamp,hpay⟩ := directed_reward_witness c hc (some B) hB 2 hvu hd
    a b ha hab 3 2 (by decide)
  have hK : squarePayment w (a:ℝ) bR 3≤(K:ℝ) := by
    rw [twoPayment] at hpay
    exact hpay
  have hJ : evenMoment w.damp (a:ℝ) bR 3≤(J:ℝ) := by
    rw [hdamp]
    exact evenMoment_le_directed (lowD c B) a b 3 (base_grid c (some B) 2 hd) ha hab
  have hJ0 : 0≤J := by
    exact_mod_cast moment_nonneg_even (lowD c B) a b 3 (base_grid c (some B) 2 hd) ha hab
  have hK0 : 0≤K := by
    have h := squarePayment_sound w (a:ℝ) (a:ℝ) (a:ℝ) bR
      hw.dampPos hw.extraNonneg hw.fracNonneg hw.fracLe
      (by exact_mod_cast ha) le_rfl le_rfl
      (map_upper b (a:ℝ) (fun v hv => by exact_mod_cast hab v hv))
    rw [intervalIntegral.integral_same] at h
    exact_mod_cast h.trans hK
  have hcut' : u/R c.m c.lam≤w.beta*c.lam := by rw [hbeta]; exact hcut
  let I := ∫ s in l..u,errorCross c.m c.lam s
  have hT (T : ℝ) (hT0 : 0<T) :
      I≤bx*min ((An:ℝ)*evenMoment w.damp (a:ℝ) bR 3)
        (((Ap:ℝ)^2/(2*T))*evenMoment w.damp (a:ℝ) bR 3+
          (T/2)*squarePayment w (a:ℝ) bR 3) :=
    actual_cross_integral_payment c.m c.lam scale bx (An:ℝ) (Ap:ℝ) T w
      hc.lpos hv hw hscale hbx (by exact_mod_cast hAn0) hT0 hAn hAp hx
      (a:ℝ) l u bR (by exact_mod_cast ha) hal hlu (map_upper b u hub) hcut' hsmall
  by_cases hzero : bx=0
  · rw [hzero] at hT ⊢
    simpa using hT 1 (by norm_num)
  have hpos : 0<bx := lt_of_le_of_ne hbx (Ne.symm hzero)
  let C := I/bx
  have hFirst : C≤(An:ℝ)*(J:ℝ) := by
    apply (div_le_iff₀ hpos).2
    have h := (hT 1 (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hbx)
    have h' := mul_le_mul_of_nonneg_left hJ (show 0≤(An:ℝ) by exact_mod_cast hAn0)
    nlinarith only [h,mul_le_mul_of_nonneg_left h' hbx]
  have hYoung : ∀ T : ℝ, 0<T → C≤
      (1/(2*T))*((Ap:ℝ)^2*(J:ℝ))+(T/2)*(K:ℝ) := by
    intro T hT0
    apply (div_le_iff₀ hpos).2
    have h := (hT T hT0).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hbx)
    have h1 := mul_le_mul_of_nonneg_left hJ (show 0≤(Ap:ℝ)^2/(2*T) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hK (show 0≤T/2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hbx
    calc
      I ≤ bx*((Ap:ℝ)^2/(2*T)*evenMoment w.damp (a:ℝ) bR 3+
          (T/2)*squarePayment w (a:ℝ) bR 3) := h
      _ ≤ bx*((Ap:ℝ)^2/(2*T)*(J:ℝ)+(T/2)*(K:ℝ)) := h3
      _ = ((1/(2*T))*((Ap:ℝ)^2*(J:ℝ))+(T/2)*(K:ℝ))*bx := by ring
  have h := directed_cross_sound An Ap J K C hAp0 hJ0 hK0 hFirst hYoung
  have hm := mul_le_mul_of_nonneg_right h hbx
  change I≤bx*(up (min (An*J) (Ap*sqrtUp (J*K))):ℝ)
  dsimp [C] at hm
  rw [div_mul_cancel₀ _ hzero] at hm
  simpa only [mul_comm] using hm

theorem literal_gaussian_lattice (c : Cell) (hc : CellOK c) (k : ℕ)
    (U : Option ℚ) (s0 : ℝ) (hvu : 0<vu c) (hv : 0<V c.m c.lam)
    (hamin : 16/25≤amin c U) (hs : 0≤s0) :
    (∫ s in (0:ℝ)..s0,(s^2-multiplier c.m c.lam s)*mixAt c.m k c.lam s)≤
      (1/(12*V c.m c.lam))*
        (DirectedScalarReplay.reward (groups (rows c) none) c.N 0 none
          (amin c U/2) 4 (vu c) 1:ℝ) := by
  obtain ⟨w,hw,hpay⟩ := directed_gaussian_witness c hc U hvu hv hamin 0 none
    (by norm_num) (by simp) 2
  exact (gaussian_lattice_payment c.m k c.lam s0 w hc.lpos hv hw hs).trans
    (mul_le_mul_of_nonneg_left (by simpa using hpay) (by positivity))

#print axioms literal_fourth_arc
#print axioms literal_pair_arc
#print axioms literal_cross_arc
#print axioms literal_gaussian_lattice

end
end Swarm.BBFM7.ConcreteLowArcIntegral
