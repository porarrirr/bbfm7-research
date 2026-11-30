import BBFM.Binary.SourceCentralLCFinite
import Swarm.Contributions.BBFM7RecurrenceAlgebra

open Polynomial BinaryCertificate
namespace Swarm.BBFM7.FiniteLogConcavity

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Fueled checker for every adjacent coefficient triple in a natural-number
coefficient list. -/
def lcTriples : ℕ → List ℕ → Bool
  | 0, _ => true
  | n + 1, a :: b :: c :: rest =>
      decide (a * c ≤ b ^ 2) && lcTriples n (b :: c :: rest)
  | _ + 1, _ => false

lemma lcTriples_at (n : ℕ) (p : List ℕ) (h : lcTriples n p = true)
    (i : ℕ) (hi : i < n) :
    p[i]?.getD 0 * p[i + 2]?.getD 0 ≤ (p[i + 1]?.getD 0) ^ 2 := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    cases p with
    | nil => simp [lcTriples] at h
    | cons a p =>
      cases p with
      | nil => simp [lcTriples] at h
      | cons b p =>
        cases p with
        | nil => simp [lcTriples] at h
        | cons c p =>
          simp only [lcTriples, Bool.and_eq_true, decide_eq_true_eq] at h
          cases i with
          | zero => simpa using h.1
          | succ i =>
            have hh := ih (b :: c :: p) h.2 i (by omega)
            simpa using hh

/-- Complete adjacent-triple checker for a coefficient list. -/
def listLCCheck (p : List ℕ) : Bool := lcTriples (p.length - 2) p

theorem listPoly_coeffLogConcave (p : List ℕ) (h : listLCCheck p = true) :
    BinaryResearch.CoeffLogConcave (listPoly p) := by
  intro k hk
  by_cases hin : k + 1 < p.length
  · have ht := lcTriples_at (p.length - 2) p h (k - 1) (by omega)
    have h1 : k - 1 + 1 = k := by omega
    have h2 : k - 1 + 2 = k + 1 := by omega
    rw [h1, h2] at ht
    simp only [listPoly_coeff]
    exact_mod_cast ht
  · have hnone : p[k + 1]? = none := List.getElem?_eq_none (by omega)
    rw [listPoly_coeff]
    simpa [hnone] using sq_nonneg ((listPoly p).coeff k)

theorem lc006 : BinaryResearch.CoeffLogConcave (numB 6) := by
  rw [← BinaryCertificate.Bases.numerator006]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p006 (by decide +kernel)
theorem lc008 : BinaryResearch.CoeffLogConcave (numB 8) := by
  rw [← BinaryCertificate.Bases.numerator008]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p008 (by decide +kernel)
theorem lc010 : BinaryResearch.CoeffLogConcave (numB 10) := by
  rw [← BinaryCertificate.Bases.numerator010]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p010 (by decide +kernel)
theorem lc012 : BinaryResearch.CoeffLogConcave (numB 12) := by
  rw [← BinaryCertificate.Bases.numerator012]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p012 (by decide +kernel)
theorem lc014 : BinaryResearch.CoeffLogConcave (numB 14) := by
  rw [← BinaryCertificate.Bases.numerator014]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p014 (by decide +kernel)
theorem lc016 : BinaryResearch.CoeffLogConcave (numB 16) := by
  rw [← BinaryCertificate.Bases.numerator016]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p016 (by decide +kernel)
theorem lc018 : BinaryResearch.CoeffLogConcave (numB 18) := by
  rw [← BinaryCertificate.Bases.numerator018]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p018 (by decide +kernel)
theorem lc020 : BinaryResearch.CoeffLogConcave (numB 20) := by
  rw [← BinaryCertificate.Bases.numerator020]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p020 (by decide +kernel)
theorem lc022 : BinaryResearch.CoeffLogConcave (numB 22) := by
  rw [← BinaryCertificate.Bases.numerator022]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p022 (by decide +kernel)
theorem lc024 : BinaryResearch.CoeffLogConcave (numB 24) := by
  rw [← BinaryCertificate.Bases.numerator024]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p024 (by decide +kernel)
theorem lc026 : BinaryResearch.CoeffLogConcave (numB 26) := by
  rw [← BinaryCertificate.Bases.numerator026]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p026 (by decide +kernel)
theorem lc028 : BinaryResearch.CoeffLogConcave (numB 28) := by
  rw [← BinaryCertificate.Bases.numerator028]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p028 (by decide +kernel)
theorem lc030 : BinaryResearch.CoeffLogConcave (numB 30) := by
  rw [← BinaryCertificate.Bases.numerator030]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p030 (by decide +kernel)
theorem lc032 : BinaryResearch.CoeffLogConcave (numB 32) := by
  rw [← BinaryCertificate.Bases.numerator032]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p032 (by decide +kernel)
theorem lc034 : BinaryResearch.CoeffLogConcave (numB 34) := by
  rw [← BinaryCertificate.Bases.numerator034]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p034 (by decide +kernel)
theorem lc036 : BinaryResearch.CoeffLogConcave (numB 36) := by
  rw [← BinaryCertificate.Bases.numerator036]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p036 (by decide +kernel)
theorem lc038 : BinaryResearch.CoeffLogConcave (numB 38) := by
  rw [← BinaryCertificate.Bases.numerator038]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p038 (by decide +kernel)
theorem lc040 : BinaryResearch.CoeffLogConcave (numB 40) := by
  rw [← BinaryCertificate.Bases.numerator040]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p040 (by decide +kernel)
theorem lc042 : BinaryResearch.CoeffLogConcave (numB 42) := by
  rw [← BinaryCertificate.Bases.numerator042]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p042 (by decide +kernel)
theorem lc044 : BinaryResearch.CoeffLogConcave (numB 44) := by
  rw [← BinaryCertificate.Bases.numerator044]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p044 (by decide +kernel)
theorem lc046 : BinaryResearch.CoeffLogConcave (numB 46) := by
  rw [← BinaryCertificate.Bases.numerator046]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p046 (by decide +kernel)
theorem lc048 : BinaryResearch.CoeffLogConcave (numB 48) := by
  rw [← BinaryCertificate.Bases.numerator048]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p048 (by decide +kernel)
theorem lc050 : BinaryResearch.CoeffLogConcave (numB 50) := by
  rw [← BinaryCertificate.Bases.numerator050]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p050 (by decide +kernel)
theorem lc052 : BinaryResearch.CoeffLogConcave (numB 52) := by
  rw [← BinaryCertificate.Bases.numerator052]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p052 (by decide +kernel)
theorem lc054 : BinaryResearch.CoeffLogConcave (numB 54) := by
  rw [← BinaryCertificate.Bases.numerator054]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p054 (by decide +kernel)
theorem lc056 : BinaryResearch.CoeffLogConcave (numB 56) := by
  rw [← BinaryCertificate.Bases.numerator056]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p056 (by decide +kernel)
theorem lc058 : BinaryResearch.CoeffLogConcave (numB 58) := by
  rw [← BinaryCertificate.Bases.numerator058]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p058 (by decide +kernel)
theorem lc060 : BinaryResearch.CoeffLogConcave (numB 60) := by
  rw [← BinaryCertificate.Bases.numerator060]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p060 (by decide +kernel)
theorem lc062 : BinaryResearch.CoeffLogConcave (numB 62) := by
  rw [← BinaryCertificate.Bases.numerator062]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p062 (by decide +kernel)
theorem lc064 : BinaryResearch.CoeffLogConcave (numB 64) := by
  rw [← BinaryCertificate.Bases.numerator064]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p064 (by decide +kernel)
theorem lc066 : BinaryResearch.CoeffLogConcave (numB 66) := by
  rw [← BinaryCertificate.Bases.numerator066]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p066 (by decide +kernel)
theorem lc068 : BinaryResearch.CoeffLogConcave (numB 68) := by
  rw [← BinaryCertificate.Bases.numerator068]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p068 (by decide +kernel)
theorem lc070 : BinaryResearch.CoeffLogConcave (numB 70) := by
  rw [← BinaryCertificate.Bases.numerator070]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p070 (by decide +kernel)
theorem lc072 : BinaryResearch.CoeffLogConcave (numB 72) := by
  rw [← BinaryCertificate.Bases.numerator072]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p072 (by decide +kernel)
theorem lc074 : BinaryResearch.CoeffLogConcave (numB 74) := by
  rw [← BinaryCertificate.Bases.numerator074]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p074 (by decide +kernel)
theorem lc076 : BinaryResearch.CoeffLogConcave (numB 76) := by
  rw [← BinaryCertificate.Bases.numerator076]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p076 (by decide +kernel)
theorem lc078 : BinaryResearch.CoeffLogConcave (numB 78) := by
  rw [← BinaryCertificate.Bases.numerator078]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p078 (by decide +kernel)
theorem lc080 : BinaryResearch.CoeffLogConcave (numB 80) := by
  rw [← BinaryCertificate.Bases.numerator080]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p080 (by decide +kernel)
theorem lc082 : BinaryResearch.CoeffLogConcave (numB 82) := by
  rw [← BinaryCertificate.Bases.numerator082]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p082 (by decide +kernel)
theorem lc084 : BinaryResearch.CoeffLogConcave (numB 84) := by
  rw [← BinaryCertificate.Bases.numerator084]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p084 (by decide +kernel)
theorem lc086 : BinaryResearch.CoeffLogConcave (numB 86) := by
  rw [← BinaryCertificate.Bases.numerator086]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p086 (by decide +kernel)
theorem lc088 : BinaryResearch.CoeffLogConcave (numB 88) := by
  rw [← BinaryCertificate.Bases.numerator088]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p088 (by decide +kernel)
theorem lc090 : BinaryResearch.CoeffLogConcave (numB 90) := by
  rw [← BinaryCertificate.Bases.numerator090]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p090 (by decide +kernel)
theorem lc092 : BinaryResearch.CoeffLogConcave (numB 92) := by
  rw [← BinaryCertificate.Bases.numerator092]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p092 (by decide +kernel)
theorem lc094 : BinaryResearch.CoeffLogConcave (numB 94) := by
  rw [← BinaryCertificate.Bases.numerator094]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p094 (by decide +kernel)
theorem lc096 : BinaryResearch.CoeffLogConcave (numB 96) := by
  rw [← BinaryCertificate.Bases.numerator096]
  exact listPoly_coeffLogConcave BinaryCertificate.Bases.p096 (by decide +kernel)
theorem lc098 : BinaryResearch.CoeffLogConcave (numB 98) := by
  rw [← BinaryResearch.centralBase098_source]
  exact listPoly_coeffLogConcave BinaryResearch.centralBase098 (by decide +kernel)

/-- Exact kernel-checked log-concavity for every even numerator through n = 98. -/
theorem numB_logConcave_even_le98 (m : ℕ) (hm : 3 ≤ m) (hm49 : m ≤ 49) :
    BinaryResearch.CoeffLogConcave (numB (2 * m)) := by
  interval_cases m
  · exact lc006
  · exact lc008
  · exact lc010
  · exact lc012
  · exact lc014
  · exact lc016
  · exact lc018
  · exact lc020
  · exact lc022
  · exact lc024
  · exact lc026
  · exact lc028
  · exact lc030
  · exact lc032
  · exact lc034
  · exact lc036
  · exact lc038
  · exact lc040
  · exact lc042
  · exact lc044
  · exact lc046
  · exact lc048
  · exact lc050
  · exact lc052
  · exact lc054
  · exact lc056
  · exact lc058
  · exact lc060
  · exact lc062
  · exact lc064
  · exact lc066
  · exact lc068
  · exact lc070
  · exact lc072
  · exact lc074
  · exact lc076
  · exact lc078
  · exact lc080
  · exact lc082
  · exact lc084
  · exact lc086
  · exact lc088
  · exact lc090
  · exact lc092
  · exact lc094
  · exact lc096
  · exact lc098

end Swarm.BBFM7.FiniteLogConcavity

#print axioms Swarm.BBFM7.FiniteLogConcavity.listPoly_coeffLogConcave
#print axioms Swarm.BBFM7.FiniteLogConcavity.numB_logConcave_even_le98
