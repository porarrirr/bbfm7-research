import Swarm.Contributions.BBFM7ExactShiftedGaussian
import Swarm.Contributions.BBFM7ActualMixtureError

/-! Integrate the actual normalized Gaussian mixture under the same
literal conditional path law used by the verified complex source
identity. The sole lower-variance input is a deterministic sum of
minimum group variances. No assumed independent lag coordinates or
extra stochastic-law identification. -/

open MeasureTheory Set Finset
open scoped BigOperators

namespace Swarm.BBFM7.ActualGaussianIntegral
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss
open SourcePathKernel.JointFourier.CenteredBits
open ExactShiftedGaussian
open RetainedFourier RetainedFourier.GoodPath

noncomputable section

/-- Finite path averaging and integration commute. No probability
hypothesis is necessary for this purely linear identity. -/
theorem joint_integral (d m a b : ℕ) (z : ℝ) (μ : Measure ℝ)
    (f : ℝ → (ℕ → ℕ) → ℝ)
    (hf : ∀ l, Integrable (fun s => f s l) μ) :
    Integrable (fun s => jointExpect d m a b z (f s)) μ ∧
    (∫ s, jointExpect d m a b z (f s) ∂μ) =
      jointExpect d m a b z (fun l => ∫ s, f s l ∂μ) := by
  induction d generalizing m a b z f with
  | zero =>
    simpa only [jointExpect] using And.intro (hf (fun _ => 0))
      (rfl : (∫ s, f s (fun _ => 0) ∂μ) = ∫ s, f s (fun _ => 0) ∂μ)
  | succ d ih =>
    let w := excessWeight m a b z
    let n := a-b+1
    let W := weighted w (fun _ => 1) n
    let g := fun i s => jointExpect d (m/2) ((m-(m-a+i))/2) 0
      (z^2) (fun t => f s (consLag (m-a+i) t))
    let G := fun i => jointExpect d (m/2) ((m-(m-a+i))/2) 0
      (z^2) (fun t => ∫ s, f s (consLag (m-a+i) t) ∂μ)
    have hg (i : ℕ) : Integrable (g i) μ ∧
        (∫ s, g i s ∂μ) = G i := by
      exact ih (m/2) ((m-(m-a+i))/2) 0 (z^2)
        (fun s t => f s (consLag (m-a+i) t)) (fun t => hf _)
    have hi (i : ℕ) (_ : i ∈ range n) :
        Integrable (fun s => w i*g i s) μ :=
      (hg i).1.const_mul (w i)
    have hsum : Integrable (fun s => ∑ i ∈ range n, w i*g i s) μ :=
      integrable_finsetSum _ hi
    change Integrable (fun s => (∑ i ∈ range n, w i*g i s)/W) μ ∧
      (∫ s, (∑ i ∈ range n, w i*g i s)/W ∂μ) =
        (∑ i ∈ range n, w i*G i)/W
    constructor
    · simpa only [div_eq_mul_inv] using hsum.mul_const W⁻¹
    · rw [integral_div, integral_finsetSum _ hi]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul,(hg i).2]

/-- Exact all-path variance reserve from literal floor capacities.
This is the minimum of the two possible bit groups at every level,
not a variance of a separate reference law. -/
def varianceReserve (d m : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range d, (levelRow i m:ℝ)*((2:ℝ)^i)^2*
    min (2*variance (probability (levelTilt i z)))
      (4*variance (probability ((levelTilt i z)^2)))

theorem actual_variance_ge_reserve (d m : ℕ) (z : ℝ)
    (l : ℕ → ℕ) (hl : CapOK d m l) :
    varianceReserve d m z ≤ bitsVariance (actualBits d m z l) := by
  change varianceReserve d m z ≤ bitSum (fun a => variance a.1*a.2^2)
    (actualBits d m z l)
  rw [actual_bitSum,varianceReserve]
  apply Finset.sum_le_sum
  intro i hi
  have hle : l i ≤ levelRow i m := by
    rw [levelRow_div]
    exact hl i (mem_range.mp hi)
  let o := 2*variance (probability (levelTilt i z))
  let g := 4*variance (probability ((levelTilt i z)^2))
  let w := ((2:ℝ)^i)^2
  have h1 := mul_le_mul_of_nonneg_left (min_le_left o g)
    (sub_nonneg.mpr (show (l i:ℝ) ≤ (levelRow i m:ℝ) by exact_mod_cast hle))
  have h2 := mul_le_mul_of_nonneg_left (min_le_right o g) (Nat.cast_nonneg (l i))
  have hh := mul_le_mul_of_nonneg_right (add_le_add h1 h2)
    (show 0 ≤ w by dsimp [w]; positivity)
  change (levelRow i m:ℝ)*w*min o g ≤ _
  push_cast [Nat.cast_sub hle]
  dsimp [w,o,g] at hh ⊢
  ring_nf at hh ⊢
  linarith only [hh]

def normalizedA (d m : ℕ) (z V : ℝ) (l : ℕ → ℕ) : ℝ :=
  bitsVariance (actualBits d m z l)/V

def normalizedB (d m : ℕ) (z V : ℝ) (k : ℕ) (l : ℕ → ℕ) : ℝ :=
  (bitsMean (actualBits d m z l)-(k:ℝ))/Real.sqrt V

/-- Clipping is only on formally unsupported sequences. Under the
certified deterministic variance reserve it never changes any actual
path. It avoids having to assume positive variances for arbitrary
functions ℕ → ℕ outside the conditional support. -/
def clippedA (d m : ℕ) (z V : ℝ) (l : ℕ → ℕ) : ℝ :=
  max (16/25) (normalizedA d m z V l)

def normalizedCurve (d m : ℕ) (z V : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  jointExpect d m m 0 z (fun l =>
    gc (normalizedA d m z V l/2) (normalizedB d m z V k l) 2 s)

def gaussianScore (d m : ℕ) (z V : ℝ) (k : ℕ) : ℝ :=
  jointExpect d m m 0 z (fun l =>
    1-(3/2)*(varShift d z l/V)-
      (13/5)*((refMean d m z-(k:ℝ)-meanLoss d z l)/Real.sqrt V)^2)

/-- Exact Gaussian supporting plane on the actual joint distribution.
No new stochastic estimates are assumptions: the score contains the
literal mean loss and variance shift. The reserve inequality is an
explicit finite deterministic check used in the N=128 certificate. -/
theorem actual_gaussian_integral_lower (d m : ℕ) (z V : ℝ) (k : ℕ)
    (hz : 0 ≤ z) (hV : 0 < V) (hVref : V = refVariance d m z)
    (hreserve : (16/25)*V ≤ varianceReserve d m z) :
    Real.sqrt (Real.pi/2)*gaussianScore d m z V k ≤
      ∫ s : ℝ in Ioi 0, normalizedCurve d m z V k s := by
  let E := jointExpect d m m 0 z
  let A := clippedA d m z V
  let B := normalizedB d m z V k
  let f := fun s l => gc (A l/2) (B l) 2 s
  have ha (l : ℕ → ℕ) : (16/25:ℝ) ≤ A l := le_max_left _ _
  have hcap (l : ℕ → ℕ) (hl : CapOK d m l) :
      A l = normalizedA d m z V l := by
    apply max_eq_right
    apply (le_div_iff₀ hV).2
    exact hreserve.trans (actual_variance_ge_reserve d m z l hl)
  have hfin (l : ℕ → ℕ) : Integrable (fun s => f s l)
      (volume.restrict (Ioi (0:ℝ))) := by
    have hp : 0 < A l/2 := by linarith only [ha l]
    exact (gc_integrable hp (B l) 2).integrableOn
  have hj := joint_integral d m m 0 z (volume.restrict (Ioi (0:ℝ))) f hfin
  have he (s : ℝ) : E (f s) = normalizedCurve d m z V k s := by
    unfold normalizedCurve
    apply le_antisymm
    · apply joint_mono_cap d m m 0 le_rfl z hz
      intro l hl
      change gc (A l/2) (B l) 2 s ≤ _
      rw [hcap l hl]
    · apply joint_mono_cap d m m 0 le_rfl z hz
      intro l hl
      change _ ≤ gc (A l/2) (B l) 2 s
      rw [hcap l hl]
  have hpoint (l : ℕ → ℕ) (hl : CapOK d m l) :
      Real.sqrt (Real.pi/2) *
        (1-(3/2)*(varShift d z l/V)-
          (13/5)*((refMean d m z-(k:ℝ)-meanLoss d z l)/Real.sqrt V)^2) ≤
      ∫ s : ℝ in Ioi 0, f s l := by
    have h := integral_supporting_plane (A l) (B l) (ha l)
    change _ ≤ ∫ s : ℝ in Ioi 0, f s l at h
    have hA : A l-1 = varShift d z l/V := by
      rw [hcap l hl,normalizedA,actual_variance d m z l hl,← hVref]
      field_simp [hV.ne']
      <;> ring
    have hB : B l = (refMean d m z-(k:ℝ)-meanLoss d z l)/Real.sqrt V := by
      unfold B normalizedB
      rw [actual_mean d m z l hl]
      ring
    rw [hA,hB] at h
    exact h
  have h := joint_mono_cap d m m 0 le_rfl z hz _ _ hpoint
  rw [joint_scale d m m 0 le_rfl z hz,← hj.2] at h
  change Real.sqrt (Real.pi/2)*gaussianScore d m z V k ≤
    ∫ s : ℝ in Ioi 0, E (f s) at h
  simpa only [he] using h

end
end Swarm.BBFM7.ActualGaussianIntegral
