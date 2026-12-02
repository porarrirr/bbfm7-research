import Swarm.Contributions.BBFM7OuterDependentMoments

/-! Row-independent, literal conditional lag moments. The recursion works on
the original path law, without an independent-lag hypothesis or a row cap. -/

open Finset
open scoped BigOperators

namespace Swarm.BBFM7.RecursedLagEnvelope
open SourcePathKernel SourcePathKernel.JointMoments
open SourcePathKernel.JointMoments.AggregateLoss

noncomputable section

def geoMean (z : ℝ) : ℝ := rho z / (1 - rho z)
def geoSecond (z : ℝ) : ℝ := rho z * (1 + rho z) / (1 - rho z)^2

lemma geoMean_nonneg (z : ℝ) (hz : 0 < z) : 0 ≤ geoMean z :=
  div_nonneg (rho_nonneg z) (sub_nonneg.mpr (rho_lt_one z hz).le)

lemma conditional_geometric (m a b : ℕ) (ha : a ≤ m)
    (z : ℝ) (hz : 0 < z) :
    conditional m a b z (fun l => (l : ℝ)) ≤ (m - a : ℕ) + geoMean z ∧
    conditional m a b z (fun l => (l : ℝ)^2) ≤
      ((m - a : ℕ) : ℝ)^2 + 2 * (m - a : ℕ) * geoMean z + geoSecond z := by
  let c : ℝ := (m-a : ℕ)
  have hr : 0 < 1-rho z := sub_pos.mpr (rho_lt_one z hz)
  have h := SmallTilt.normalized_excess m a b ha z hz
  dsimp only at h
  have h1 : SmallTilt.excessAvg m a b z (fun i => (i : ℝ)) ≤ geoMean z := by
    unfold geoMean
    apply (le_div_iff₀ hr).2
    simpa only [mul_comm] using h.1
  have h2 : SmallTilt.excessAvg m a b z (fun i => (i : ℝ)^2) ≤ geoSecond z := by
    unfold geoSecond
    apply (le_div_iff₀ (pow_pos hr 2)).2
    simpa only [mul_comm] using h.2.1
  have hc : 0 ≤ c := by dsimp [c]; positivity
  constructor
  · change SmallTilt.excessAvg m a b z
      (fun i => ((m-a+i : ℕ) : ℝ)) ≤ c + geoMean z
    have he : (fun i : ℕ => ((m-a+i : ℕ) : ℝ)) =
        (fun i : ℕ => 1 * (i : ℝ) + 0 * (i : ℝ)^2 + c) := by
      funext i
      simp [c, Nat.cast_add]
      ring
    rw [he, SmallTilt.excessAvg_affine m a b ha z hz.le]
    linarith only [h1]
  · change SmallTilt.excessAvg m a b z
      (fun i => ((m-a+i : ℕ) : ℝ)^2) ≤
      c^2 + 2*c*geoMean z + geoSecond z
    have he : (fun i : ℕ => ((m-a+i : ℕ) : ℝ)^2) =
        (fun i : ℕ => (2*c)*(i : ℝ) + 1*(i : ℝ)^2 + c^2) := by
      funext i
      simp only [Nat.cast_add, c]
      ring
    rw [he, SmallTilt.excessAvg_affine m a b ha z hz.le]
    have hh := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*c by positivity)
    linarith only [hh, h2]

lemma child_geometric (m l : ℕ) (hl : l ≤ m) (z : ℝ) (hz : 0 < z) :
    conditional (m/2) ((m-l)/2) 0 z (fun j => (j : ℝ)) ≤
      ((l : ℝ)+1)/2 + geoMean z ∧
    conditional (m/2) ((m-l)/2) 0 z (fun j => (j : ℝ)^2) ≤
      ((l : ℝ)+1)^2/4 + ((l : ℝ)+1)*geoMean z + geoSecond z := by
  have ha : (m-l)/2 ≤ m/2 := by omega
  have h := conditional_geometric (m/2) ((m-l)/2) 0 ha z hz
  let c : ℝ := (m/2-(m-l)/2 : ℕ)
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hn : 2*(m/2-(m-l)/2) ≤ l+1 := by omega
  have hnr : 2*c ≤ (l : ℝ)+1 := by dsimp [c]; exact_mod_cast hn
  have hg := geoMean_nonneg z hz
  have hh := mul_le_mul_of_nonneg_right hnr hg
  have hs := mul_nonneg (show 0 ≤ ((l : ℝ)+1)/2-c by linarith only [hnr])
    (show 0 ≤ ((l : ℝ)+1)/2+c by positivity)
  change _ ≤ c+geoMean z ∧ _ ≤ c^2+2*c*geoMean z+geoSecond z at h
  constructor
  · linarith only [h.1, hnr]
  · nlinarith only [h.2, hh, hs]

def lagMean : ℕ → ℝ → ℝ
  | 0, z => geoMean z
  | i+1, z => (lagMean i z+1)/2 + geoMean ((levelTilt i z)^2)

def lagSecond : ℕ → ℝ → ℝ
  | 0, z => geoSecond z
  | i+1, z => (lagSecond i z+2*lagMean i z+1)/4 +
      (lagMean i z+1)*geoMean ((levelTilt i z)^2) +
      geoSecond ((levelTilt i z)^2)

/-- The two recursions bound the actual marginal lag moments at every depth,
    for every row, including odd parent rows. -/
theorem actual_path_moments (d m b : ℕ) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    pathExpect d m m b z (fun l => (l : ℝ)) ≤ lagMean d z ∧
    pathExpect d m m b z (fun l => (l : ℝ)^2) ≤ lagSecond d z := by
  induction d with
  | zero =>
    simpa [pathExpect, lagMean, lagSecond] using
      conditional_geometric m m b le_rfl z hz
  | succ d ih =>
    let t := (levelTilt d z)^2
    have ht : 0 < t := pow_pos (levelTilt_range d z hz hz1).1 2
    have hg := geoMean_nonneg t ht
    constructor
    · rw [path_append]
      have h := path_mono d m m b le_rfl z hz.le
        (fun l => conditional (levelRow d m/2) ((levelRow d m-l)/2) 0 t
          (fun j => (j : ℝ)))
        (fun l => 0*(l : ℝ)^2+(1/2)*(l : ℝ)+(1/2+geoMean t)) (by
          intro l hl
          have hh := (child_geometric (levelRow d m) l hl t ht).1
          linarith only [hh])
      rw [path_linear d m m b le_rfl z hz.le
        (fun l => (l : ℝ)^2) (fun l => (l : ℝ)) 0 (1/2) (1/2+geoMean t)] at h
      change _ ≤ (lagMean d z+1)/2+geoMean t
      change pathExpect d m m b z
        (fun l => conditional (levelRow d m/2) ((levelRow d m-l)/2) 0 t
          (fun j => (j : ℝ))) ≤ _
      linarith only [h, ih.1]
    · rw [path_append]
      have h := path_mono d m m b le_rfl z hz.le
        (fun l => conditional (levelRow d m/2) ((levelRow d m-l)/2) 0 t
          (fun j => (j : ℝ)^2))
        (fun l => (1/4)*(l : ℝ)^2+(1/2+geoMean t)*(l : ℝ)+
          (1/4+geoMean t+geoSecond t)) (by
          intro l hl
          have hh := (child_geometric (levelRow d m) l hl t ht).2
          nlinarith only [hh])
      rw [path_linear d m m b le_rfl z hz.le
        (fun l => (l : ℝ)^2) (fun l => (l : ℝ))
        (1/4) (1/2+geoMean t) (1/4+geoMean t+geoSecond t)] at h
      have hm := mul_le_mul_of_nonneg_left ih.1
        (show 0 ≤ 1/2+geoMean t by linarith only [hg])
      change pathExpect d m m b z
        (fun l => conditional (levelRow d m/2) ((levelRow d m-l)/2) 0 t
          (fun j => (j : ℝ)^2)) ≤
        (lagSecond d z+2*lagMean d z+1)/4+
          (lagMean d z+1)*geoMean t+geoSecond t
      linarith only [h, ih.2, hm]

/-- Capacity converts the same first-moment bound into an alternative
    second-moment bound. Both apply to the actual joint path law. -/
theorem actual_joint_lag_moments (d i m b : ℕ) (hi : i < d)
    (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    jointExpect d m m b z (fun l => (l i : ℝ)) ≤ lagMean i z ∧
    jointExpect d m m b z (fun l => (l i : ℝ)^2) ≤
      min (lagSecond i z) ((m : ℝ)/(2:ℝ)^i * lagMean i z) := by
  have h := actual_path_moments i m b z hz hz1
  rw [joint_marginal d i m m b hi le_rfl z hz.le (fun l => (l : ℝ)),
    joint_marginal d i m m b hi le_rfl z hz.le (fun l => (l : ℝ)^2)]
  refine ⟨h.1, le_min h.2 ?_⟩
  let C : ℝ := (m : ℝ)/(2:ℝ)^i
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hh := path_mono i m m b le_rfl z hz.le
    (fun l => (l : ℝ)^2) (fun l => C*(l : ℝ)+0*(l : ℝ)^2+0) (by
      intro l hl
      have hn : l*2^i ≤ m := (Nat.mul_le_mul_right (2^i) hl).trans
        (AllTiltDisplacement.level_capacity i m)
      have hc : (l : ℝ) ≤ C := by
        dsimp [C]
        apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^i)).2
        exact_mod_cast hn
      have hp := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg l)
      nlinarith only [hp])
  rw [path_linear i m m b le_rfl z hz.le
    (fun l => (l : ℝ)) (fun l => (l : ℝ)^2) C 0 0] at hh
  have hm := mul_le_mul_of_nonneg_left h.1 hC
  change _ ≤ C*lagMean i z
  linarith only [hh, hm]

end
end Swarm.BBFM7.RecursedLagEnvelope
