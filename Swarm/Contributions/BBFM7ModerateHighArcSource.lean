import Swarm.Contributions.BBFM7ModerateHighArcCore
import Swarm.Contributions.BBFM7ModerateReferenceVariance
import Swarm.Contributions.BBFM7OuterFourierDamping

/-! High arc of the literal numerator. The root bad event is paid by
the exact root mass comparison with ceil(m/2), and the good event by
the true unit factor. No independence or all-path high-angle bound. -/
open Finset MeasureTheory Set Polynomial BinaryResearch
open scoped BigOperators Interval
namespace Swarm.BBFM7.ModerateHighArcSource
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointFourier
open ModerateHighArc SingleGeometricLedger
noncomputable section

/-- Exact high-frequency modulus bound on the literal dyadic family.
The two exponentials are precisely the charges in marginData. -/
theorem family_high (d m M : ℕ) (z v : ℝ) (t : ℂ)
    (hM : 2048≤M) (hm : M≤m) (hz : 0≤z)
    (hv : 0≤v) (hvr : v≤z/(1+z)^2)
    (ht : ‖t‖=z) (hre : t.re≤(1-2*(23/48:ℝ)^2)*z) :
    ‖SourceFourierTail.evalC t (SourceFourierTail.family d m 0 0)‖ ≤
      (Real.exp (-(m:ℝ)*rate M v)+Real.exp (-(m:ℝ)*v))*
        LiteralDyadicPaths.evalR z (SourceFourierTail.family d m 0 0) := by
  let h := (m+1)/2
  let n := m+1
  let b := m-h+1
  let A := Real.exp (-(m:ℝ)*rate M v)
  let B := Real.exp (-(m:ℝ)*v)
  let f := SourceFourierTail.realTerm z d m 0 0
  let g := fun i => ‖SourceFourierTail.complexTerm t d m 0 0 i‖
  have hbn : b≤n := by dsimp [b,n]; omega
  have hf (i : ℕ) : 0≤f i := (norm_nonneg _).trans
    (SourceFourierTail.term_plain t z ht d m 0 0 i)
  have hplain (i : ℕ) : g i≤f i :=
    SourceFourierTail.term_plain t z ht d m 0 0 i
  have hunit := unit_decay z v t hz hv hvr ht hre
  have hgood (i : ℕ) : g (b+i)≤A*f (b+i) := by
    have hj : m≤2*(b+i) := by dsimp [b,h]; omega
    have hterm := SourceFourierTail.term_norm_bound t z ht d m 0 0 (b+i)
      (Real.exp (-2*v*(23/48)^2)) (Real.exp_pos _).le hunit
    simp only [Nat.zero_add,Nat.sub_zero] at hterm
    exact hterm.trans (mul_le_mul_of_nonneg_right
      (good_exponent m M (b+i) v (by omega) hm hj hv) (hf _))
  have hr : LiteralDyadicPaths.tiltRatio z 1≤1-2*v := by
    have he : LiteralDyadicPaths.tiltRatio z 1=1-2*(z/(1+z)^2) := by
      unfold LiteralDyadicPaths.tiltRatio
      simp only [pow_one,Nat.mul_one]
      field_simp [show 1+z ≠ 0 by linarith]
      ring
    rw [he]
    linarith
  have hb : (∑ i ∈ range b,f i)≤B*(∑ i ∈ range n,f i) := by
    have h1 := SourceFourierTail.root_bad_le z hz d m 0 0 h (Nat.zero_le _)
      (by dsimp [h]; omega) (Nat.zero_le _)
    rw [SourceFourierTail.eval_family_R] at h1
    simp only [Nat.sub_zero] at h1
    have hb' : (∑ i ∈ range b,f i)≤(LiteralDyadicPaths.tiltRatio z 1)^h*
        (∑ i ∈ range n,f i) := h1
    exact hb'.trans (mul_le_mul_of_nonneg_right
      (bad_exponent m _ v (LiteralDyadicPaths.tiltRatio_nonneg z hz 1) hv hr)
      (Finset.sum_nonneg (fun i _ => hf i)))
  have hsum := root_split_bound n b f g A B hbn (Real.exp_pos _).le
    (Real.exp_pos _).le hf hplain hgood hb
  rw [SourceFourierTail.eval_family_C,SourceFourierTail.eval_family_R]
  simp only [Nat.sub_zero]
  exact (norm_sum_le _ _).trans hsum

/-- This endpoint concerns the real part of the normalized Fourier
transform of numB itself, at EVERY coefficient index. -/
theorem actual_high_arc (m M k : ℕ) (z v theta : ℝ)
    (hM : 2048≤M) (hm : M≤m) (hz : 0<z)
    (hv : 0≤v) (hvr : v≤z/(1+z)^2)
    (htheta : 1≤theta) (htπ : theta≤Real.pi) :
    |ExactFourier.phase (numB (2*m)) z k theta| ≤
      Real.exp (-(m:ℝ)*rate M v)+Real.exp (-(m:ℝ)*v) := by
  let d := Nat.log 2 m
  let t := centeredPoint z theta
  have hdepth : m<2^(d+1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have htnorm : ‖t‖=z := by
    unfold t centeredPoint
    rw [norm_mul,Complex.norm_of_nonneg hz.le,Complex.norm_exp_ofReal_mul_I,mul_one]
  have htre : t.re≤(1-2*(23/48:ℝ)^2)*z := by
    unfold t centeredPoint
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.exp_ofReal_mul_I_re]
    have hc := cosine_gap theta htheta htπ
    have hh := mul_le_mul_of_nonneg_left (show Real.cos theta≤1-2*(23/48:ℝ)^2 by linarith) hz.le
    simpa only [mul_comm] using hh
  have hnorm_poly := family_high d m M z v t hM hm hz.le hv hvr htnorm htre
  rw [SourceFourierTail.family_source,LiteralDyadicPaths.paths_eq_numB (d+1) m hdepth] at hnorm_poly
  rw [ExactFourier.phase_eval]
  have hmass_eq : ExactFourier.mass (numB (2*m)) z =
      LiteralDyadicPaths.evalR z (numB (2*m)) := rfl
  have hmass_pos : 0<ExactFourier.mass (numB (2*m)) z := by
    have hP : prefixNumerator m m=numB (2*m) := by
      rw [prefixNumerator,tailFactor_self,one_mul]
    rw [source_mass_eq,← hP]
    exact mass_prefix_positive m m le_rfl z hz.le
  have hceval_eq : (numB (2*m)).eval₂ (Int.castRingHom ℂ)
      ((z:ℂ)*Complex.exp ((theta:ℂ)*Complex.I)) =
      SourceFourierTail.evalC t (numB (2*m)) := rfl
  rw [hceval_eq,hmass_eq]
  have hnorm_c : ‖Complex.exp (-(k:ℂ)*(theta:ℂ)*Complex.I)‖=1 := by
    rw [show -(k:ℂ)*(theta:ℂ)*Complex.I =
      ((-(k:ℝ)*theta:ℝ):ℂ)*Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hre_le : |(((LiteralDyadicPaths.evalR z (numB (2*m)):ℂ)⁻¹*
      Complex.exp (-(k:ℂ)*(theta:ℂ)*Complex.I))*
      SourceFourierTail.evalC t (numB (2*m))).re|≤
      ‖SourceFourierTail.evalC t (numB (2*m))‖/
        LiteralDyadicPaths.evalR z (numB (2*m)) := by
    calc
      _ ≤ ‖((LiteralDyadicPaths.evalR z (numB (2*m)):ℂ)⁻¹*
          Complex.exp (-(k:ℂ)*(theta:ℂ)*Complex.I))*
          SourceFourierTail.evalC t (numB (2*m))‖ := Complex.abs_re_le_norm _
      _ = _ := by
        rw [norm_mul,norm_mul,norm_inv,hnorm_c,mul_one,
          Complex.norm_of_nonneg (by rw [← hmass_eq]; exact hmass_pos.le),inv_mul_eq_div]
  apply hre_le.trans
  rw [div_le_iff₀ (by rw [← hmass_eq]; exact hmass_pos)]
  exact hnorm_poly

/-- Identify the exact row-zero variance of the original accepted
rational cell with a lower bound for the actual root variance. -/
theorem row_zero_variance (lo hi : ℚ) (z : ℝ)
    (hl : 0≤(lo:ℝ)) (hzl : (lo:ℝ)≤z) (hzh : z≤(hi:ℝ))
    (hg : rowGood (row lo hi 0)=true) :
    0≤((rows lo hi).headD default).v ∧
      (((rows lo hi).headD default).v:ℝ)≤z/(1+z)^2 := by
  have hhead : (rows lo hi).headD default=row lo hi 0 := rfl
  rw [hhead]
  have hg' := hg
  simp only [rowGood,decide_eq_true_eq] at hg'
  refine ⟨hg'.2.2.2.2.2.2.2.1,?_⟩
  have h := (ModerateLedgerPolarRows.row_enclosures lo hi z 0 hl hzl hzh hg).2.2.2.2.1
  simp only [pow_zero,pow_one] at h
  unfold ModerateLedgerPolarRows.var ModerateLedgerPolarRows.prob at h
  have he : z/(1+z)*(1-z/(1+z))=z/(1+z)^2 := by
    field_simp [show 1+z≠0 by linarith]
    ring
  rwa [he] at h

/-- The exact accepted-cell high arc: no analytic variance bound or
exception-probability premise remains in this wrapper. -/
theorem accepted_high_arc (m M k : ℕ) (U : Option ℕ) (c : Cell) (z theta : ℝ)
    (hm : M≤m) (hz : 0<z)
    (hl : (1/3:ℝ)+5*(c.l:ℝ)/(9*4096)≤z)
    (hh : z≤(1/3:ℝ)+5*(c.u:ℝ)/(9*4096))
    (ha : accept M U c=true) (ht : 1≤theta) (htπ : theta≤Real.pi) :
    let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
    let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
    let v0 : ℚ := ((rows lo hi).headD default).v
    |ExactFourier.phase (numB (2*m)) z k theta| ≤
      Real.exp (-(m:ℝ)*rate M (v0:ℝ))+Real.exp (-(m:ℝ)*(v0:ℝ)) := by
  let lo : ℚ := 1/3+5*(c.l:ℚ)/(9*4096)
  let hi : ℚ := 1/3+5*(c.u:ℚ)/(9*4096)
  have hM := (ModerateReferenceVariance.accepted_variance_guards M U c ha).1
  have hlo : 0≤(lo:ℝ) := by unfold lo; push_cast; positivity
  have hzl : (lo:ℝ)≤z := by unfold lo; push_cast; exact hl
  have hzh : z≤(hi:ℝ) := by unfold hi; push_cast; exact hh
  have hg := (ModerateLiteralPolarBudget.accepted_polar_guards M U c ha).1 0 (by decide)
  have hv := row_zero_variance lo hi z hlo hzl hzh hg
  exact actual_high_arc m M k z _ theta hM hm hz (by exact_mod_cast hv.1) hv.2 ht htπ

end
#print axioms family_high
#print axioms actual_high_arc
#print axioms row_zero_variance
#print axioms accepted_high_arc
end Swarm.BBFM7.ModerateHighArcSource
