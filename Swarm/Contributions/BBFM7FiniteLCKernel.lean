import BBFM.Binary.SourceCentralLCFinite

open Polynomial
namespace Swarm.BBFM7.FiniteLCKernel

open BinaryCertificate
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Check every triple, with zero padding beyond the list. -/
def check : List ℕ → Bool
  | a :: b :: c :: t => decide (a * c ≤ b ^ 2) && check (b :: c :: t)
  | _ => true

lemma check_at (p : List ℕ) (h : check p = true) (j : ℕ) :
    p[j]?.getD 0 * p[j+2]?.getD 0 ≤ (p[j+1]?.getD 0)^2 := by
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
        | cons c t =>
          simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
          simpa using h.1
  | succ j ih =>
    cases p with
    | nil => simp
    | cons a p =>
      have hp : check p = true := by
        cases p with
        | nil => rfl
        | cons b p =>
          cases p with
          | nil => rfl
          | cons c t =>
            simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
            exact h.2
      simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih p hp

theorem of_list (n : ℕ) (p : List ℕ) (he : listPoly p = numB n)
    (h : check p = true) (k : ℕ) (hk : 1 ≤ k) :
    (numB n).coeff (k-1) * (numB n).coeff (k+1) ≤ ((numB n).coeff k)^2 := by
  rw [← he]
  simp only [listPoly_coeff]
  have hh := check_at p h (k-1)
  rw [show k-1+2 = k+1 by omega, show k-1+1 = k by omega] at hh
  exact_mod_cast hh

theorem even_through98 (m : ℕ) (hm : 3 ≤ m) (hhi : m ≤ 49) (k : ℕ) (hk : 1 ≤ k) :
    (numB (2*m)).coeff (k-1) * (numB (2*m)).coeff (k+1) ≤ ((numB (2*m)).coeff k)^2 := by
  interval_cases m
  · exact of_list 6 Bases.p006 Bases.numerator006 (by decide +kernel) k hk
  · exact of_list 8 Bases.p008 Bases.numerator008 (by decide +kernel) k hk
  · exact of_list 10 Bases.p010 Bases.numerator010 (by decide +kernel) k hk
  · exact of_list 12 Bases.p012 Bases.numerator012 (by decide +kernel) k hk
  · exact of_list 14 Bases.p014 Bases.numerator014 (by decide +kernel) k hk
  · exact of_list 16 Bases.p016 Bases.numerator016 (by decide +kernel) k hk
  · exact of_list 18 Bases.p018 Bases.numerator018 (by decide +kernel) k hk
  · exact of_list 20 Bases.p020 Bases.numerator020 (by decide +kernel) k hk
  · exact of_list 22 Bases.p022 Bases.numerator022 (by decide +kernel) k hk
  · exact of_list 24 Bases.p024 Bases.numerator024 (by decide +kernel) k hk
  · exact of_list 26 Bases.p026 Bases.numerator026 (by decide +kernel) k hk
  · exact of_list 28 Bases.p028 Bases.numerator028 (by decide +kernel) k hk
  · exact of_list 30 Bases.p030 Bases.numerator030 (by decide +kernel) k hk
  · exact of_list 32 Bases.p032 Bases.numerator032 (by decide +kernel) k hk
  · exact of_list 34 Bases.p034 Bases.numerator034 (by decide +kernel) k hk
  · exact of_list 36 Bases.p036 Bases.numerator036 (by decide +kernel) k hk
  · exact of_list 38 Bases.p038 Bases.numerator038 (by decide +kernel) k hk
  · exact of_list 40 Bases.p040 Bases.numerator040 (by decide +kernel) k hk
  · exact of_list 42 Bases.p042 Bases.numerator042 (by decide +kernel) k hk
  · exact of_list 44 Bases.p044 Bases.numerator044 (by decide +kernel) k hk
  · exact of_list 46 Bases.p046 Bases.numerator046 (by decide +kernel) k hk
  · exact of_list 48 Bases.p048 Bases.numerator048 (by decide +kernel) k hk
  · exact of_list 50 Bases.p050 Bases.numerator050 (by decide +kernel) k hk
  · exact of_list 52 Bases.p052 Bases.numerator052 (by decide +kernel) k hk
  · exact of_list 54 Bases.p054 Bases.numerator054 (by decide +kernel) k hk
  · exact of_list 56 Bases.p056 Bases.numerator056 (by decide +kernel) k hk
  · exact of_list 58 Bases.p058 Bases.numerator058 (by decide +kernel) k hk
  · exact of_list 60 Bases.p060 Bases.numerator060 (by decide +kernel) k hk
  · exact of_list 62 Bases.p062 Bases.numerator062 (by decide +kernel) k hk
  · exact of_list 64 Bases.p064 Bases.numerator064 (by decide +kernel) k hk
  · exact of_list 66 Bases.p066 Bases.numerator066 (by decide +kernel) k hk
  · exact of_list 68 Bases.p068 Bases.numerator068 (by decide +kernel) k hk
  · exact of_list 70 Bases.p070 Bases.numerator070 (by decide +kernel) k hk
  · exact of_list 72 Bases.p072 Bases.numerator072 (by decide +kernel) k hk
  · exact of_list 74 Bases.p074 Bases.numerator074 (by decide +kernel) k hk
  · exact of_list 76 Bases.p076 Bases.numerator076 (by decide +kernel) k hk
  · exact of_list 78 Bases.p078 Bases.numerator078 (by decide +kernel) k hk
  · exact of_list 80 Bases.p080 Bases.numerator080 (by decide +kernel) k hk
  · exact of_list 82 Bases.p082 Bases.numerator082 (by decide +kernel) k hk
  · exact of_list 84 Bases.p084 Bases.numerator084 (by decide +kernel) k hk
  · exact of_list 86 Bases.p086 Bases.numerator086 (by decide +kernel) k hk
  · exact of_list 88 Bases.p088 Bases.numerator088 (by decide +kernel) k hk
  · exact of_list 90 Bases.p090 Bases.numerator090 (by decide +kernel) k hk
  · exact of_list 92 Bases.p092 Bases.numerator092 (by decide +kernel) k hk
  · exact of_list 94 Bases.p094 Bases.numerator094 (by decide +kernel) k hk
  · exact of_list 96 Bases.p096 Bases.numerator096 (by decide +kernel) k hk
  · exact of_list 98 BinaryResearch.centralBase098 BinaryResearch.centralBase098_source (by decide +kernel) k hk

theorem through99 (n : ℕ) (hn : 6 ≤ n) (hhi : n ≤ 99) (k : ℕ) (hk : 1 ≤ k) :
    (numB n).coeff (k-1) * (numB n).coeff (k+1) ≤ ((numB n).coeff k)^2 := by
  rw [BinaryResearch.numB_even_part n]
  exact even_through98 (n/2) (by omega) (by omega) k hk

end Swarm.BBFM7.FiniteLCKernel

#print axioms Swarm.BBFM7.FiniteLCKernel.through99
