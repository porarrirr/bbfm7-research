import Swarm.Contributions.BBFM7StructuralReduction
import BBFM.Binary.Unimodality.FiniteBases

/-! Exact finite certificates for all source log-concavity inequalities
through n=63. The coefficient lists are the independently packed kernel
certificates in `BinaryCertificate.Bases`. -/

open Polynomial BinaryResearch BinaryCertificate BinaryShape
namespace Swarm.BBFM7.CheckedCheckpoints

/-- Boolean lower-half log-concavity check for an explicit coefficient list. -/
def listLowerLC (p : List ℕ) (c : ℕ) : Bool :=
  (List.range c).all fun j =>
    decide (p[j]?.getD 0 * p[j+2]?.getD 0 ≤ (p[j+1]?.getD 0)^2)

theorem listLowerLC_sound (p : List ℕ) (c k : ℕ)
    (h : listLowerLC p c = true) (hk : 1 ≤ k) (hkc : k ≤ c) :
    p[k-1]?.getD 0 * p[k+1]?.getD 0 ≤ (p[k]?.getD 0)^2 := by
  have hj : k-1 < c := by omega
  have hh := List.all_eq_true.mp h (k-1) (List.mem_range.mpr hj)
  have hrewrite : k-1+1 = k := by omega
  rw [show k-1+2 = k+1 by omega, hrewrite] at hh
  exact of_decide_eq_true hh

/-- Transfer a kernel-checked finite list inequality to the corresponding
polynomial coefficient inequality. -/
theorem finiteLC_of_list (n c : ℕ) (p : List ℕ)
    (he : listPoly p = numB n) (h : listLowerLC p c = true)
    (k : ℕ) (hk : 1 ≤ k) (hkc : k ≤ c) :
    Swarm.BBFM7Structural.CoefficientLC (numB n) k := by
  have hh := listLowerLC_sound p c k h hk hkc
  unfold Swarm.BBFM7Structural.CoefficientLC
  rw [← he]
  simp only [listPoly_coeff]
  exact_mod_cast hh

/-- Every lower-half coefficient position through the even source parameter 62
is covered by the explicit finite certificates. -/
theorem finite_even_lc (m k : ℕ) (hm : 3 ≤ m) (hmax : m ≤ 31) (hk : 1 ≤ k) :
    Swarm.BBFM7Structural.CoefficientLC (numB (2*m)) k := by
  have hshape : HasShape (numB (2*m)) (2*center (2*m)) :=
    numB_shape (2*m) (by omega)
  apply Swarm.BBFM7Structural.coefficientLC_of_lower_half (numB (2*m))
    (center (2*m)) hshape ?_ k hk
  intro k hk hkc
  interval_cases m
  · exact finiteLC_of_list 6 (center 6) Bases.p006 Bases.numerator006 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 8 (center 8) Bases.p008 Bases.numerator008 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 10 (center 10) Bases.p010 Bases.numerator010 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 12 (center 12) Bases.p012 Bases.numerator012 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 14 (center 14) Bases.p014 Bases.numerator014 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 16 (center 16) Bases.p016 Bases.numerator016 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 18 (center 18) Bases.p018 Bases.numerator018 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 20 (center 20) Bases.p020 Bases.numerator020 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 22 (center 22) Bases.p022 Bases.numerator022 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 24 (center 24) Bases.p024 Bases.numerator024 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 26 (center 26) Bases.p026 Bases.numerator026 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 28 (center 28) Bases.p028 Bases.numerator028 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 30 (center 30) Bases.p030 Bases.numerator030 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 32 (center 32) Bases.p032 Bases.numerator032 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 34 (center 34) Bases.p034 Bases.numerator034 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 36 (center 36) Bases.p036 Bases.numerator036 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 38 (center 38) Bases.p038 Bases.numerator038 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 40 (center 40) Bases.p040 Bases.numerator040 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 42 (center 42) Bases.p042 Bases.numerator042 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 44 (center 44) Bases.p044 Bases.numerator044 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 46 (center 46) Bases.p046 Bases.numerator046 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 48 (center 48) Bases.p048 Bases.numerator048 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 50 (center 50) Bases.p050 Bases.numerator050 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 52 (center 52) Bases.p052 Bases.numerator052 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 54 (center 54) Bases.p054 Bases.numerator054 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 56 (center 56) Bases.p056 Bases.numerator056 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 58 (center 58) Bases.p058 Bases.numerator058 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 60 (center 60) Bases.p060 Bases.numerator060 (by decide +kernel) k hk hkc
  · exact finiteLC_of_list 62 (center 62) Bases.p062 Bases.numerator062 (by decide +kernel) k hk hkc

/-- Finite even-source log-concavity in the explicit coefficient-index form. -/
theorem finite_through31 (m k : ℕ) (hm : 3 ≤ m) (hmax : m ≤ 31)
    (hk : 1 ≤ k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1) ≤
      ((numB (2*m)).coeff k)^2 :=
  finite_even_lc m k hm hmax hk

/-- Both parities through source index 63 reduce to the even finite range. -/
theorem source_through63 (n k : ℕ) (hn : 6 ≤ n) (hmax : n ≤ 63)
    (hk : 1 ≤ k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1) ≤
      ((numB n).coeff k)^2 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact finite_through31 m k (by omega) (by omega) hk
  · rw [numB_odd]
    exact finite_through31 m k (by omega) (by omega) hk

end Swarm.BBFM7.CheckedCheckpoints

#print axioms Swarm.BBFM7.CheckedCheckpoints.source_through63
