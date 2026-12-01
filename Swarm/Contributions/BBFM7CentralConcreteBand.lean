import Swarm.Contributions.BBFM7CentralConcreteAssembly
import Swarm.Contributions.BBFM7CentralConcreteRows
import Swarm.Contributions.BBFM7CentralConcreteGeometry256
import Swarm.Contributions.BBFM7CentralConcreteGeometry384
import Swarm.Contributions.BBFM7CentralWitness256
import Swarm.Contributions.BBFM7CentralWitness272
import Swarm.Contributions.BBFM7CentralWitness288
import Swarm.Contributions.BBFM7CentralWitness304
import Swarm.Contributions.BBFM7CentralWitness320
import Swarm.Contributions.BBFM7CentralWitness336
import Swarm.Contributions.BBFM7CentralWitness352
import Swarm.Contributions.BBFM7CentralWitness368
import Swarm.Contributions.BBFM7CentralWitness384
import Swarm.Contributions.BBFM7CentralWitness400
import Swarm.Contributions.BBFM7CentralWitness416
import Swarm.Contributions.BBFM7CentralWitness432
import Swarm.Contributions.BBFM7CentralWitness448
import Swarm.Contributions.BBFM7CentralWitness464
import Swarm.Contributions.BBFM7CentralWitness480
import Swarm.Contributions.BBFM7CentralWitness496

/-!
The concrete 6469 accepted witnesses of #362 are the actual inputs to
#345. Every rational geometry test is independently replayed in the
kernel-decision candidates below, rather than treating a CSV or C++ result
as a proof. The ONLY remaining certificate premise in the exported
source theorem is the executable fullReplay Boolean.
-/

open Polynomial Finset BinaryResearch
open Swarm.BBFM7.CentralWitnessData
open Swarm.BBFM7.CentralConcreteAssembly
open Swarm.BBFM7.CentralPathLaw
open Swarm.BBFM7.SourcePathKernel
open Swarm.BBFM7.SourcePathKernel.JointMoments
open scoped BigOperators

namespace Swarm.BBFM7.CentralConcreteBand

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem concrete_geometry (M : ℕ) (hlo : 256 ≤ M) (hhi : M ≤ 511) :
    RowGeometry M (concreteRow M) := by
  by_cases h256 : M ≤ 271
  · exact geometryBlock256 M (by omega) h256
  by_cases h272 : M ≤ 287
  · exact geometryBlock272 M (by omega) h272
  by_cases h288 : M ≤ 303
  · exact geometryBlock288 M (by omega) h288
  by_cases h304 : M ≤ 319
  · exact geometryBlock304 M (by omega) h304
  by_cases h320 : M ≤ 335
  · exact geometryBlock320 M (by omega) h320
  by_cases h336 : M ≤ 351
  · exact geometryBlock336 M (by omega) h336
  by_cases h352 : M ≤ 367
  · exact geometryBlock352 M (by omega) h352
  by_cases h368 : M ≤ 383
  · exact geometryBlock368 M (by omega) h368
  by_cases h384 : M ≤ 399
  · exact geometryBlock384 M (by omega) h384
  by_cases h400 : M ≤ 415
  · exact geometryBlock400 M (by omega) h400
  by_cases h416 : M ≤ 431
  · exact geometryBlock416 M (by omega) h416
  by_cases h432 : M ≤ 447
  · exact geometryBlock432 M (by omega) h432
  by_cases h448 : M ≤ 463
  · exact geometryBlock448 M (by omega) h448
  by_cases h464 : M ≤ 479
  · exact geometryBlock464 M (by omega) h464
  by_cases h480 : M ≤ 495
  · exact geometryBlock480 M (by omega) h480
  exact geometryBlock496 M (by omega) hhi

/-- Reference acceptance statement. No proof of the equality to true is
asserted. Optimized interval/packed checks must prove this contract (or
a more efficient equivalent contract) inside the kernel. -/
def fullReplay : Bool :=
  (List.range 256).all (fun i => replayCheck (256+i) (concreteRow (256+i)))

theorem replay_row (h : fullReplay = true) (M : ℕ)
    (hlo : 256 ≤ M) (hhi : M ≤ 511) :
    replayCheck M (concreteRow M) = true := by
  have hi : M-256 ∈ List.range 256 := List.mem_range.mpr (by omega)
  have h' : (List.range 256).all (fun i => replayCheck (256+i) (concreteRow (256+i))) = true := h
  have hh := List.all_eq_true.mp h' (M-256) hi
  simpa only [Nat.add_sub_of_le hlo] using hh

/-- The unique coarse mantissa range can be reached for every original
row m>=512. This is independent of the certificate computations. -/
theorem exists_cut (m : ℕ) (hm : 512 ≤ m) :
    ∃ s : ℕ, 1 ≤ s ∧ 256 ≤ levelRow s m ∧ levelRow s m ≤ 511 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hsmall : m/2 ≤ 511
    · refine ⟨1, by decide, ?_, ?_⟩
      · rw [levelRow_eq_div]
        norm_num
        omega
      · rw [levelRow_eq_div]
        simpa using hsmall
    · obtain ⟨s, hs, hl, hu⟩ := ih (m/2) (by omega) (by omega)
      have heq : levelRow (s+1) m = levelRow s (m/2) := by
        rw [levelRow_eq_div, levelRow_eq_div, Nat.div_div_eq_div_mul, pow_succ,
          Nat.mul_comm (2^s) 2]
      exact ⟨s+1, by omega, by simpa only [heq] using hl, by simpa only [heq] using hu⟩

lemma depth_bound (s m : ℕ) (hM : levelRow s m ≤ 511) :
    m < 2^(s+9) := by
  have hlt := CentralIntervalChain.row_lt m (2^s) (by positivity)
  rw [← levelRow_eq_div s m] at hlt
  calc
    m < (levelRow s m+1)*2^s := hlt
    _ ≤ 512*2^s := Nat.mul_le_mul_right _ (by omega)
    _ = 2^(s+9) := by
      rw [pow_add]
      norm_num
      ring

lemma mean_stable (m d t : ℕ) (z : ℝ) (hd : m < 2^d) :
    CentralIntervalChain.fineMean m (d+t) z =
      CentralIntervalChain.fineMean m d z := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.add_succ, CentralIntervalChain.fineMean_succ, ih]
    have hpow : (2:ℕ)^d ≤ 2^(d+t) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv : m / 2^(d+t) = 0 := Nat.div_eq_of_lt (hd.trans_le hpow)
    simp [CentralIntervalChain.fineTerm, hdiv]

lemma mean_eq_complete (m d e : ℕ) (z : ℝ) (hd : m < 2^d) (he : m < 2^e) :
    CentralIntervalChain.fineMean m d z = CentralIntervalChain.fineMean m e z := by
  by_cases h : d ≤ e
  · have h' := mean_stable m d (e-d) z hd
    rw [Nat.add_sub_of_le h] at h'
    exact h'.symm
  · have h' := mean_stable m e (d-e) z he
    rw [Nat.add_sub_of_le (show e ≤ d by omega)] at h'
    exact h'

/-- Concrete accepted chains applied to the actual source for every
original row m>=512 and every complete reference depth. All choices of
cut, roots, geometry, and endpoint are supplied by the construction.
The only unproved computational premise is fullReplay=true. -/
theorem actual_central_band_concrete (h : fullReplay = true)
    (m q d k : ℕ) (hm : 512 ≤ m) (hq : q ≤ 2) (hd : m < 2^d)
    (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m d (Real.exp (-(128:ℝ)/(m:ℝ))) -
      5*(m:ℝ)/128 ≤ (k:ℝ))
    (hkhi : (k:ℝ) ≤ (BinaryResearch.center (2*m):ℝ)-(q:ℝ)/2) :
    let F := sourceFamily m q
    0 < (F.coeff k : ℝ) ∧
    (F.coeff k : ℝ)^2 <
      (2:ℝ)^28*(m:ℝ)^2*((F.coeff k : ℝ)^2-
        (F.coeff (k-1):ℝ)*(F.coeff (k+1):ℝ)) ∧
    F.coeff (k-1)*F.coeff (k+1) < F.coeff k^2 := by
  obtain ⟨s, hs, hl, hu⟩ := exists_cut m hm
  have hbase : if q = 0 then True else 1 ≤ m := by
    cases q with
    | zero => trivial
    | succ q => exact le_trans (show 1 ≤ 512 by norm_num) hm
  have hdepth := depth_bound s m hu
  have he := mean_eq_complete m d (s+9) (Real.exp (-(128:ℝ)/(m:ℝ))) hd hdepth
  rw [he] at hklo
  exact actual_band_of_replay s m q (concreteRow (levelRow s m)) hs hl hu hq hbase
    (concrete_geometry (levelRow s m) hl hu) (replay_row h (levelRow s m) hl hu) k hk hklo hkhi

theorem actual_numB_central_lc_concrete (h : fullReplay = true)
    (m d k : ℕ) (hm : 512 ≤ m) (hd : m < 2^d)
    (hk : 1 ≤ k)
    (hklo : CentralIntervalChain.fineMean m d (Real.exp (-(128:ℝ)/(m:ℝ))) -
      5*(m:ℝ)/128 ≤ (k:ℝ))
    (hkhi : (k:ℝ) ≤ (BinaryResearch.center (2*m):ℝ)) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) <
      (numB (2*m)).coeff k^2 := by
  have hh := actual_central_band_concrete h m 0 d k hm (by decide) hd hk hklo
    (by simpa using hkhi)
  simpa only [sourceFamily_zero] using hh.2.2

#print axioms concrete_geometry
#print axioms actual_central_band_concrete
#print axioms actual_numB_central_lc_concrete

end Swarm.BBFM7.CentralConcreteBand
