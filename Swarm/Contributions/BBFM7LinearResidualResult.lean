import Swarm.Contributions.BBFM7LinearResidualAssembly
import Swarm.Contributions.BBFM7MassNormalization

open Polynomial BinaryShape BinaryResearch

namespace Swarm.BBFM7.LinearResidualChord

/-- All-index linear-width concavity of the actual corrected residual.
This does not assume reverse Bernoulli variation, residual PC, or source PC. -/
theorem residual_linear_curvature (m r u : ℕ) (hm : 96≤m)
    (hr : 5≤r) (hW : 2^r≤m/3) (hu : 1≤u) (huW : u<2^r) :
    0≤curvature (residual (2*m)) ((center (2*m):ℤ)-1-u) := by
  apply residual_linear_of_prefix_bound m r u hm hr hW hu huW
  have h := Swarm.BBFM7.MassNormalization.prefix_mass_le m (m/3+1) (by omega)
  have hb := (amplitude_bounds (2*m)).2
  exact h.trans (mul_le_mul_of_nonneg_right hb (by positivity))

/-- The local PC inequality needed by the reverse-residual induction now
holds for every parameter p≥1 throughout the linear central band. -/
theorem residual_linear_pc (m r u : ℕ) (hm : 96≤m)
    (hr : 5≤r) (hW : 2^r≤m/3) (hu : 1≤u) (huW : u<2^r)
    (p : ℤ) (hp : 1≤p) :
    let R:=residual (2*m)
    let z:ℤ:=(center (2*m):ℤ)-1-u
    PowerConcaveAt p (intCoeff R (z-1)) (intCoeff R z) (intCoeff R (z+1)) := by
  apply residual_linear_pc_of_prefix_bound m r u hm hr hW hu huW p hp
  have h := Swarm.BBFM7.MassNormalization.prefix_mass_le m (m/3+1) (by omega)
  have hb := (amplitude_bounds (2*m)).2
  exact h.trans (mul_le_mul_of_nonneg_right hb (by positivity))

#print axioms residual_linear_curvature
#print axioms residual_linear_pc
end Swarm.BBFM7.LinearResidualChord
