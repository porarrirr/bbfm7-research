import BBFM.Results
import BBFM.Binary.Unimodality.FiniteBases

open Polynomial
open BinaryCertificate

namespace Swarm.BBFM7.FiniteChatGPT

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def tripleCheck : List ℕ → Bool
  | a :: b :: c :: rest => decide (a * c ≤ b ^ 2) && tripleCheck (b :: c :: rest)
  | _ => true

theorem tripleCheck_at (j : ℕ) (p : List ℕ)
    (h : tripleCheck p = true) :
    p[j]?.getD 0 * p[j + 2]?.getD 0 ≤ (p[j + 1]?.getD 0) ^ 2 := by
  induction j generalizing p with
  | zero =>
    cases p with
    | nil => simp
    | cons a p =>
      cases p with
      | nil => simp
      | cons b p =>
        cases p with
        | nil => simp
        | cons c rest =>
          simp only [tripleCheck, Bool.and_eq_true, decide_eq_true_eq] at h
          simpa using h.1
  | succ j ih =>
    cases p with
    | nil => simp
    | cons a p =>
      have hp : tripleCheck p = true := by
        cases p with
        | nil => rfl
        | cons b p =>
          cases p with
          | nil => rfl
          | cons c rest =>
            simp only [tripleCheck, Bool.and_eq_true, decide_eq_true_eq] at h
            exact h.2
      simpa only [Nat.succ_eq_add_one, List.getElem?_cons_succ,
        Nat.add_assoc, show 1 + 2 = 2 + 1 by decide] using ih p hp

theorem listPoly_lc (p : List ℕ) (h : tripleCheck p = true)
    (k : ℕ) (hk : 1 ≤ k) :
    (listPoly p).coeff (k - 1) * (listPoly p).coeff (k + 1) ≤
      (listPoly p).coeff k ^ 2 := by
  have h1 : k - 1 + 1 = k := by omega
  have h2 : k - 1 + 2 = k + 1 := by omega
  have hh := tripleCheck_at (k - 1) p h
  rw [h1, h2] at hh
  simp only [listPoly_coeff]
  exact_mod_cast hh

theorem even_le96 (m : ℕ) (hm : 3 ≤ m) (hm48 : m ≤ 48)
    (k : ℕ) (hk : 1 ≤ k) :
    (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
      (numB (2 * m)).coeff k ^ 2 := by
  interval_cases m
  · rw [← Bases.numerator006]
    exact listPoly_lc Bases.p006 (by decide +kernel) k hk
  · rw [← Bases.numerator008]
    exact listPoly_lc Bases.p008 (by decide +kernel) k hk
  · rw [← Bases.numerator010]
    exact listPoly_lc Bases.p010 (by decide +kernel) k hk
  · rw [← Bases.numerator012]
    exact listPoly_lc Bases.p012 (by decide +kernel) k hk
  · rw [← Bases.numerator014]
    exact listPoly_lc Bases.p014 (by decide +kernel) k hk
  · rw [← Bases.numerator016]
    exact listPoly_lc Bases.p016 (by decide +kernel) k hk
  · rw [← Bases.numerator018]
    exact listPoly_lc Bases.p018 (by decide +kernel) k hk
  · rw [← Bases.numerator020]
    exact listPoly_lc Bases.p020 (by decide +kernel) k hk
  · rw [← Bases.numerator022]
    exact listPoly_lc Bases.p022 (by decide +kernel) k hk
  · rw [← Bases.numerator024]
    exact listPoly_lc Bases.p024 (by decide +kernel) k hk
  · rw [← Bases.numerator026]
    exact listPoly_lc Bases.p026 (by decide +kernel) k hk
  · rw [← Bases.numerator028]
    exact listPoly_lc Bases.p028 (by decide +kernel) k hk
  · rw [← Bases.numerator030]
    exact listPoly_lc Bases.p030 (by decide +kernel) k hk
  · rw [← Bases.numerator032]
    exact listPoly_lc Bases.p032 (by decide +kernel) k hk
  · rw [← Bases.numerator034]
    exact listPoly_lc Bases.p034 (by decide +kernel) k hk
  · rw [← Bases.numerator036]
    exact listPoly_lc Bases.p036 (by decide +kernel) k hk
  · rw [← Bases.numerator038]
    exact listPoly_lc Bases.p038 (by decide +kernel) k hk
  · rw [← Bases.numerator040]
    exact listPoly_lc Bases.p040 (by decide +kernel) k hk
  · rw [← Bases.numerator042]
    exact listPoly_lc Bases.p042 (by decide +kernel) k hk
  · rw [← Bases.numerator044]
    exact listPoly_lc Bases.p044 (by decide +kernel) k hk
  · rw [← Bases.numerator046]
    exact listPoly_lc Bases.p046 (by decide +kernel) k hk
  · rw [← Bases.numerator048]
    exact listPoly_lc Bases.p048 (by decide +kernel) k hk
  · rw [← Bases.numerator050]
    exact listPoly_lc Bases.p050 (by decide +kernel) k hk
  · rw [← Bases.numerator052]
    exact listPoly_lc Bases.p052 (by decide +kernel) k hk
  · rw [← Bases.numerator054]
    exact listPoly_lc Bases.p054 (by decide +kernel) k hk
  · rw [← Bases.numerator056]
    exact listPoly_lc Bases.p056 (by decide +kernel) k hk
  · rw [← Bases.numerator058]
    exact listPoly_lc Bases.p058 (by decide +kernel) k hk
  · rw [← Bases.numerator060]
    exact listPoly_lc Bases.p060 (by decide +kernel) k hk
  · rw [← Bases.numerator062]
    exact listPoly_lc Bases.p062 (by decide +kernel) k hk
  · rw [← Bases.numerator064]
    exact listPoly_lc Bases.p064 (by decide +kernel) k hk
  · rw [← Bases.numerator066]
    exact listPoly_lc Bases.p066 (by decide +kernel) k hk
  · rw [← Bases.numerator068]
    exact listPoly_lc Bases.p068 (by decide +kernel) k hk
  · rw [← Bases.numerator070]
    exact listPoly_lc Bases.p070 (by decide +kernel) k hk
  · rw [← Bases.numerator072]
    exact listPoly_lc Bases.p072 (by decide +kernel) k hk
  · rw [← Bases.numerator074]
    exact listPoly_lc Bases.p074 (by decide +kernel) k hk
  · rw [← Bases.numerator076]
    exact listPoly_lc Bases.p076 (by decide +kernel) k hk
  · rw [← Bases.numerator078]
    exact listPoly_lc Bases.p078 (by decide +kernel) k hk
  · rw [← Bases.numerator080]
    exact listPoly_lc Bases.p080 (by decide +kernel) k hk
  · rw [← Bases.numerator082]
    exact listPoly_lc Bases.p082 (by decide +kernel) k hk
  · rw [← Bases.numerator084]
    exact listPoly_lc Bases.p084 (by decide +kernel) k hk
  · rw [← Bases.numerator086]
    exact listPoly_lc Bases.p086 (by decide +kernel) k hk
  · rw [← Bases.numerator088]
    exact listPoly_lc Bases.p088 (by decide +kernel) k hk
  · rw [← Bases.numerator090]
    exact listPoly_lc Bases.p090 (by decide +kernel) k hk
  · rw [← Bases.numerator092]
    exact listPoly_lc Bases.p092 (by decide +kernel) k hk
  · rw [← Bases.numerator094]
    exact listPoly_lc Bases.p094 (by decide +kernel) k hk
  · rw [← Bases.numerator096]
    exact listPoly_lc Bases.p096 (by decide +kernel) k hk

theorem through97 (n : ℕ) (hn : 6 ≤ n) (hn97 : n ≤ 97)
    (k : ℕ) (hk : 1 ≤ k) :
    (numB n).coeff (k - 1) * (numB n).coeff (k + 1) ≤
      (numB n).coeff k ^ 2 := by
  rw [BinaryResearch.numB_even_part n]
  exact even_le96 (n / 2) (by omega) (by omega) k hk

end Swarm.BBFM7.FiniteChatGPT
