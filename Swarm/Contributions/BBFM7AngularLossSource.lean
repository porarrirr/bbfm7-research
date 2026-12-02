import Swarm.Contributions.BBFM7AngularLossMGF
import Swarm.Contributions.BBFM7AllPathReserve

/-! The deterministic angular rates for the literal source path, followed
by the actual-law clipped payment without an exceptional path event. -/
namespace Swarm.BBFM7.SourcePathKernel.JointMoments.AggregateLoss.AngularMGF
open Swarm.BBFM7.SourcePathKernel.JointFourier
open Swarm.BBFM7.SourcePathKernel.JointFourier.CenteredBits
open Swarm.BBFM7.RetainedFourier
open Swarm.BBFM7.RetainedFourier.GoodPath
open Swarm.BBFM7.RetainedFourier.AllPathReserve
noncomputable section

/-- The rate for each original pair is r. A merged pair may lose at
most c. The rates are deterministic functions of the tilt and cutoff. -/
def Rates : ℕ → ℝ → ℝ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → Prop
  | 0, _, _, _, _, _ => True
  | d+1, z, w, theta, r, c =>
    r 0*theta^2 ≤ 2*angular theta (probability z,w) ∧
    (r 0-c 0)*theta^2 ≤ angular theta (probability (z^2),2*w) ∧
    Rates d (z^2) (2*w) theta (fun i => r (i+1)) (fun i => c (i+1))

def reserve : ℕ → ℕ → (ℕ → ℝ) → ℝ
  | 0, _, _ => 0
  | d+1, m, r => (m:ℝ)*r 0+reserve d (m/2) (fun i => r (i+1))

lemma raw_angular_damping (p x : ℝ) :
    ‖raw p x‖ ≤ Real.exp (-(variance p*(1-Real.cos x))) := by
  rw [raw_centered, norm_mul]
  have hc : ‖cis (p*x)‖ = 1 := by
    simp [cis, Complex.norm_exp, Complex.mul_re]
  rw [hc, one_mul]
  have hd := bernoulli_damping p x
  have hs : ‖toComplex (bernoulli p x)‖^2 =
      bernRe p x^2 + bernIm p x^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (bernRe p x)*(bernRe p x)+(bernIm p x)*(bernIm p x)=
      bernRe p x^2+bernIm p x^2
    ring
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h)
    (show 0 < ‖toComplex (bernoulli p x)‖ +
      Real.exp (-(variance p*(1-Real.cos x))) by positivity)
  nlinarith only [hd, hs, hp]

def angularTotal (theta : ℝ) (bs : List (ℝ × ℝ)) : ℝ :=
  (bs.map (angular theta)).sum

lemma angularTotal_append (theta : ℝ) (bs cs : List (ℝ × ℝ)) :
    angularTotal theta (bs++cs) =
      angularTotal theta bs+angularTotal theta cs := by
  simp [angularTotal, List.map_append, List.sum_append]

lemma angularTotal_replicate (theta : ℝ) (n : ℕ) (a : ℝ × ℝ) :
    angularTotal theta (List.replicate n a) = (n:ℝ)*angular theta a := by
  induction n with
  | zero => simp [angularTotal]
  | succ n ih =>
    rw [List.replicate_succ]
    change angular theta a+angularTotal theta (List.replicate n a) = _
    rw [ih, Nat.cast_succ]
    ring

lemma rawProd_angular_damping (bs : List (ℝ × ℝ)) (theta : ℝ) :
    ‖rawProd bs theta‖ ≤ Real.exp (-angularTotal theta bs) := by
  induction bs with
  | nil => simp [rawProd, angularTotal]
  | cons a as ih =>
    change ‖raw a.1 (a.2*theta)*rawProd as theta‖ ≤
      Real.exp (-(angular theta a+angularTotal theta as))
    rw [norm_mul, neg_add, Real.exp_add]
    exact mul_le_mul (raw_angular_damping a.1 (a.2*theta)) ih
      (norm_nonneg _) (Real.exp_pos _).le

lemma layer_rate (m l : ℕ) (z w theta r c : ℝ) (hl : l ≤ m)
    (h0 : r*theta^2 ≤ 2*angular theta (probability z,w))
    (h1 : (r-c)*theta^2 ≤ angular theta (probability (z^2),2*w)) :
    theta^2*((m:ℝ)*r-c*(l:ℝ)) ≤ angularTotal theta (layerBits ⟨m,l,0,z,w⟩) := by
  rw [layerBits, angularTotal_append, angularTotal_replicate, angularTotal_replicate]
  simp only [Nat.sub_zero, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hl]
  have h0' := mul_le_mul_of_nonneg_left h0
    (show 0 ≤ (m:ℝ)-(l:ℝ) by exact sub_nonneg.mpr (by exact_mod_cast hl))
  have h1' := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) l)
  nlinarith only [h0', h1']

theorem path_rate (d m : ℕ) (z w theta : ℝ) (r c : ℕ → ℝ)
    (l : ℕ → ℕ) (hl : CapOK d m l) (hr : Rates d z w theta r c) :
    theta^2*(reserve d m r-loss d c l) ≤
      angularTotal theta (pathBits (layers d m z w l)) := by
  induction d generalizing m z w r c l with
  | zero => simp [reserve, loss, layers, pathBits, angularTotal]
  | succ d ih =>
    rcases hr with ⟨h0, h1, htail⟩
    have hm : l 0 ≤ m := by simpa using hl 0 (by omega)
    have h := layer_rate m (l 0) z w theta (r 0) (c 0) hm h0 h1
    have hh := ih (m/2) (z^2) (2*w) (fun i => r (i+1))
      (fun i => c (i+1)) (fun i => l (i+1)) (cap_tail d m l hl) htail
    rw [layers, pathBits, angularTotal_append]
    simp only [reserve, loss]
    nlinarith only [h, hh]

/-- Actual normalized characteristic-function modulus, with the
deterministic group rate and only the actual linear dyadic loss. -/
theorem actual_modulus_rate (d m : ℕ) (z theta : ℝ) (r c : ℕ → ℝ)
    (l : ℕ → ℕ) (hz : 0 ≤ z) (hl : CapOK d m l)
    (hr : Rates d z 1 theta r c) :
    ‖charProduct d m z (centeredPoint z theta) l‖ ≤
      Real.exp (-(reserve d m r)*theta^2+theta^2*loss d c l) := by
  have he := rawProd_path d m z 1 theta l hz hl
  rw [one_mul] at he
  rw [← he]
  apply (rawProd_angular_damping _ _).trans
  apply Real.exp_le_exp.mpr
  have hh := path_rate d m z 1 theta r c l hl hr
  nlinarith only [hh]

/-- The signed-polar adverse phase term can use the literal modulus and
the uniform recovered angular rate with no large-lag event or probability
premise. The remaining inputs are elementary angular inequalities and
the deterministic rational denominator guards. -/
theorem actual_modulus_clipped_payment (d m : ℕ) (z theta a2 : ℝ)
    (r c : ℕ → ℝ) (P : (ℕ → ℕ) → ℝ)
    (hz : 0 < z) (ha : theta^2 ≤ a2) (hg : Guard d z a2 c)
    (hr : Rates d z 1 theta r c)
    (hp : ∀ l, CapOK d m l → 0 ≤ P l) :
    jointExpect d m m 0 z
      (fun l => ‖charProduct d m z (centeredPoint z theta) l‖*min 2 (P l)) ≤
      Real.exp (-(reserve d m r)*theta^2)*jointExpect d m m 0 z P +
        2*budget d z a2 c*theta^2*
          Real.exp (-(reserve d m r-budget d z a2 c)*theta^2) := by
  exact actual_clipped_payment d m z (theta^2) a2 (reserve d m r) c _ P
    hz (sq_nonneg theta) ha hg hp
    (fun l hl => actual_modulus_rate d m z theta r c l hz.le hl hr)

end
#print axioms actual_modulus_rate
#print axioms actual_modulus_clipped_payment
end Swarm.BBFM7.SourcePathKernel.JointMoments.AggregateLoss.AngularMGF
