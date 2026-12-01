import Swarm.Contributions.BBFM7ConcreteLowArcIntegral
import Swarm.Contributions.BBFM7LiteralDeficitMin
import Swarm.Contributions.BBFM7LiteralVarianceTable

/-! Cell normalization in the units of the unchanged executable margin.
In particular the max-group moment (not merely every path moment)
has the same table bound. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.CellMarginMoments

open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier.CenteredBits
open RetainedFourier RetainedFourier.SignedError
open ReferenceVariance OuterReferenceMoments OuterUnconditionalCurvature
open LiteralRowTransport LiteralTableMoments SlabSourceBounds SignedSlabPayments
open ConcreteAngularTable DirectedScalarReplay

noncomputable section
set_option maxHeartbeats 4000000

private lemma mul_max_pos (x a b : ℝ) (hx : 0≤x) :
    x*max a b=max (x*a) (x*b) := by
  by_cases h : a≤b
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h hx)]
  · have h' : b≤a := le_of_not_ge h
    rw [max_eq_left h',max_eq_left (mul_le_mul_of_nonneg_left h' hx)]

/-- The deterministic maximum over original and merged groups has
the actual floor-capacity bound, before summing the 19 rows. -/
theorem scaled_max_cost (q d m : ℕ) (cost : ℝ → ℝ) (lam : ℝ)
    (hl : 0<lam) (hc : ∀ t,0≤t→0≤cost (p t)) :
    lam^(q+1)*maxMoment d m (Real.exp (-lam))
      (fun a => cost a.1*|a.2|^(q+1)) ≤
      ((m:ℝ)*lam)*∑ i∈range d,kernelMoment q cost (lam*(2:ℝ)^i) := by
  unfold maxMoment
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let w := (2:ℝ)^i
  let t := lam*w
  let M := (levelRow i m:ℝ)
  let A := 2*cost (p t)
  let B := (2:ℝ)^(q+1)*cost (p (2*t))
  have hw : 0≤w := by dsimp [w]; positivity
  have ht : 0≤t := by dsimp [t]; positivity
  have hA : 0≤A := mul_nonneg (by norm_num) (hc _ ht)
  have hK : 0≤kernelMoment q cost t := by
    unfold kernelMoment
    exact mul_nonneg (pow_nonneg ht _) (hA.trans (le_max_left _ _))
  obtain ⟨hp,hp2⟩ := tilt_probability i lam
  simp only [hp,hp2]
  change lam^(q+1)*(M*max (2*(cost (p t)*|w|^(q+1)))
    (cost (p (2*t))*|2*w|^(q+1)))≤((m:ℝ)*lam)*kernelMoment q cost t
  rw [abs_of_nonneg hw,abs_of_nonneg (mul_nonneg (by norm_num) hw)]
  have he : max (2*(cost (p t)*w^(q+1)))
      (cost (p (2*t))*(2*w)^(q+1))=w^(q+1)*max A B := by
    rw [mul_max_pos _ _ _ (pow_nonneg hw _)]
    congr 1 <;> dsimp [A,B] <;> simp only [mul_pow] <;> ring
  rw [he]
  have he' : lam^(q+1)*(M*(w^(q+1)*max A B))=
      (M*t)*kernelMoment q cost t := by
    unfold kernelMoment
    change lam^(q+1)*(M*(w^(q+1)*max A B))=(M*t)*(t^q*max A B)
    dsimp [t]
    simp only [mul_pow,pow_succ]
    ring
  rw [he']
  exact mul_le_mul_of_nonneg_right (capacity_bounds m i lam hl).2 hK

theorem actual_max_table (c : Cell) (hc : CellOK c) :
    c.lam^3*maxMoment (dep c) c.m (Real.exp (-c.lam)) cubicWeight ≤
      count c*(B3table c.a c.b:ℝ) ∧
    c.lam^4*maxMoment (dep c) c.m (Real.exp (-c.lam)) fourthWeight ≤
      count c*(B4table c.a c.b:ℝ) := by
  have h3 := scaled_max_cost 2 (dep c) c.m cubicCost c.lam hc.lpos
    (fun t ht => mul_nonneg (v_nonneg t ht) (abs_nonneg _))
  have h4 := scaled_max_cost 3 (dep c) c.m fourthCost' c.lam hc.lpos
    (fun t _ => c4_nonneg' t)
  have e3 : (fun a : ℝ×ℝ => cubicCost a.1*|a.2|^(2+1))=cubicWeight := rfl
  have e4 : (fun a : ℝ×ℝ => fourthCost' a.1*|a.2|^(3+1))=fourthWeight := by
    funext a
    change fourthCost (variance a.1)*|a.2|^4=fourthCost (variance a.1)*a.2^4
    rw [←abs_pow,abs_of_nonneg (by positivity : 0≤a.2^4)]
  rw [e3] at h3
  rw [e4] at h4
  simp only [show 2+1=3 by decide] at h3
  simp only [show 3+1=4 by decide] at h4
  have eK3 : (∑ i ∈ range (dep c),kernelMoment 2 cubicCost (c.lam*(2:ℝ)^i)) =
      ∑ i ∈ range (dep c),K3 (c.lam*(2:ℝ)^i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact cubic_kernel_eq _ (mul_nonneg hc.lpos.le (by positivity))
  have eK4 : (∑ i ∈ range (dep c),kernelMoment 3 fourthCost' (c.lam*(2:ℝ)^i)) =
      ∑ i ∈ range (dep c),K4 (c.lam*(2:ℝ)^i) :=
    Finset.sum_congr rfl (fun i _ => fourth_kernel_eq _)
  rw [eK3] at h3
  rw [eK4] at h4
  have hs := table_sums c.a c.b c.pivot (dep c) c.lam c.u hc.apos.le
    hc.alo hc.bhi hc.lpos hc.piv hc.ulo hc.uhi (dep_ge c hc)
  exact ⟨h3.trans (mul_le_mul_of_nonneg_left hs.2.1 (count_pos c hc).le),
    h4.trans (mul_le_mul_of_nonneg_left hs.2.2 (count_pos c hc).le)⟩

/-- Exact finite/none normalization. W=lambda^2*V, C3=lambda^3*M3,
C4=lambda^4*M4; kappa=1 or sqrt(n). The last denominator is N
or sqrtDown(N). The inequalities hold uniformly, not just at the
lower count endpoint. -/
theorem normalize_costs (n N v W C3 C4 B3 B4 kappa den : ℝ)
    (hN : 0<N) (hn : N≤n) (hv : 0<v) (hW : n*v≤W)
    (h3 : 0≤C3) (h4 : 0≤C4) (hB3 : 0≤B3) (hB4 : 0≤B4)
    (hC3 : C3≤n*B3) (hC4 : C4≤n*B4)
    (hk : 0≤kappa) (hd : 0<den) (hkd : kappa*den≤n) :
    C4/(24*W^2)≤B4/(24*v^2*N) ∧
    C3^2/(72*W^3)≤B3^2/(72*v^3*N) ∧
    kappa*C3/(6*W^2)≤B3/(6*v^2*den) := by
  have hn0 := hN.trans_le hn
  have hnV := mul_pos hn0 hv
  have hW0 := hnV.trans_le hW
  have hp2 := pow_le_pow_left₀ hnV.le hW 2
  have hp3 := pow_le_pow_left₀ hnV.le hW 3
  have hC32 := pow_le_pow_left₀ h3 hC3 2
  have hC3k := mul_le_mul_of_nonneg_left hC3 hk
  constructor
  · calc
      _ ≤ n*B4/(24*W^2) := div_le_div_of_nonneg_right hC4 (by positivity)
      _ ≤ n*B4/(24*(n*v)^2) := div_le_div_of_nonneg_left
        (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hp2 (by norm_num))
      _ = B4/(24*v^2*n) := by field_simp [hn0.ne',hv.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_left hB4 (by positivity)
        (by gcongr)
  constructor
  · calc
      _ ≤ (n*B3)^2/(72*W^3) := div_le_div_of_nonneg_right hC32 (by positivity)
      _ ≤ (n*B3)^2/(72*(n*v)^3) := div_le_div_of_nonneg_left
        (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hp3 (by norm_num))
      _ = B3^2/(72*v^3*n) := by field_simp [hn0.ne',hv.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by gcongr)
  · calc
      _ ≤ kappa*(n*B3)/(6*W^2) := div_le_div_of_nonneg_right hC3k (by positivity)
      _ ≤ kappa*(n*B3)/(6*(n*v)^2) := div_le_div_of_nonneg_left
        (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hp2 (by norm_num))
      _ = (kappa/n)*(B3/(6*v^2)) := by field_simp [hn0.ne',hv.ne'] <;> ring
      _ ≤ (1/den)*(B3/(6*v^2)) := mul_le_mul_of_nonneg_right
        ((div_le_div_iff₀ hn0 hd).2 (by simpa [one_mul] using hkd)) (by positivity)
      _ = _ := by field_simp [hd.ne',hv.ne'] <;> ring

/-- This is exactly the lattice coefficient 1/(768*N*vl), using
lambda <= 1/8 rather than a new scalar cell test. -/
theorem lattice_coefficient (n N v V lam : ℝ) (hN : 0<N) (hn : N≤n)
    (hv : 0<v) (hV : 0<V) (hl : 0<lam) (hl8 : lam≤1/8)
    (h : n*v≤lam^2*V) :
    1/(12*V)≤1/(768*N*v) := by
  have hl2 := pow_le_pow_left₀ hl.le hl8 2
  have hh := mul_le_mul_of_nonneg_right hl2 hV.le
  have hn' := mul_le_mul_of_nonneg_right hn hv.le
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  norm_num at hh ⊢
  linarith only [h,hh,hn']

/-- Signed displacement normalization for both count bands. -/
theorem normalized_mean_square_factor (n v W kappa normN : ℝ)
    (hn : 0<n) (hv : 0<v) (hN : 0<normN)
    (hW : n*v≤W) (hk : kappa^2*normN≤n) :
    kappa^2/W≤1/(v*normN) := by
  have hW0 := (mul_pos hn hv).trans_le hW
  apply (div_le_div_iff₀ hW0 (mul_pos hv hN)).2
  have hh := mul_le_mul_of_nonneg_right hk hv.le
  nlinarith only [hh,hW]

end
#print axioms actual_max_table
#print axioms normalize_costs
#print axioms lattice_coefficient
#print axioms normalized_mean_square_factor

end Swarm.BBFM7.CellMarginMoments
