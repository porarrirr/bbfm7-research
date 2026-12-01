import Swarm.Contributions.BBFM7CentralConcreteAssembly
import Swarm.Contributions.BBFM7CentralConcreteRows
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

def rowGeometryCheck (M : ℕ) (xs : List Witness) : Bool :=
  decide (RowGeometry M xs)

def rowAcceptance (M : ℕ) (xs : List Witness) : Bool :=
  replayCheck M xs && rowGeometryCheck M xs

/-- Reference acceptance statement. No proof of the equality to true is
asserted. Optimized interval/packed checks must prove this contract (or
a more efficient equivalent contract) inside the kernel. -/
def fullReplay : Bool :=
  (List.range 256).all (fun i => rowAcceptance (256+i) (concreteRow (256+i)))

theorem accepted_row (h : fullReplay = true) (M : ℕ)
    (hlo : 256 ≤ M) (hhi : M ≤ 511) :
    replayCheck M (concreteRow M) = true ∧
      rowGeometryCheck M (concreteRow M) = true := by
  have hi : M-256 ∈ List.range 256 := List.mem_range.mpr (by omega)
  have h' : (List.range 256).all (fun i =>
      rowAcceptance (256+i) (concreteRow (256+i))) = true := h
  have hh := List.all_eq_true.mp h' (M-256) hi
  rw [rowAcceptance] at hh
  simpa only [Nat.add_sub_of_le hlo] using Bool.and_eq_true_iff.mp hh

theorem concrete_geometry (h : fullReplay = true) (M : ℕ)
    (hlo : 256 ≤ M) (hhi : M ≤ 511) :
    RowGeometry M (concreteRow M) := by
  exact of_decide_eq_true (accepted_row h M hlo hhi).2

theorem replay_row (h : fullReplay = true) (M : ℕ)
    (hlo : 256 ≤ M) (hhi : M ≤ 511) :
    replayCheck M (concreteRow M) = true :=
  (accepted_row h M hlo hhi).1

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
    (concrete_geometry h (levelRow s m) hl hu) (replay_row h (levelRow s m) hl hu) k hk hklo hkhi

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
