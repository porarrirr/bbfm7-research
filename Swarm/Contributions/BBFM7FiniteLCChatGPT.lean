import BBFM.Binary.Results

open Polynomial BinaryCertificate
namespace Swarm.BBFM7.FiniteLC

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false

/-- Check triples starting at index zero, with zero padding implicit. -/
def tripleCheck : ℕ → List ℕ → Bool
  | 0, _ => true
  | t + 1, a :: b :: c :: p =>
    decide (a * c ≤ b ^ 2) && tripleCheck t (b :: c :: p)
  | _ + 1, _ => false

lemma tripleCheck_at (t : ℕ) (p : List ℕ)
    (h : tripleCheck t p = true) (j : ℕ) (hj : j < t) :
    p[j]?.getD 0 * p[j + 2]?.getD 0 ≤ (p[j + 1]?.getD 0)^2 := by
  induction t generalizing p j with
  | zero => omega
  | succ t ih =>
    cases p with
    | nil => simp [tripleCheck] at h
    | cons a p =>
      cases p with
      | nil => simp [tripleCheck] at h
      | cons b p =>
        cases p with
        | nil => simp [tripleCheck] at h
        | cons c p =>
          simp only [tripleCheck, Bool.and_eq_true, decide_eq_true_eq] at h
          cases j with
          | zero => simpa using h.1
          | succ j =>
            have hih := ih (b :: c :: p) h.2 j (by omega)
            simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hih

theorem listPoly_lc (p : List ℕ)
    (h : tripleCheck (p.length - 2) p = true) (k : ℕ) (hk : 1 ≤ k) :
    (listPoly p).coeff (k - 1) * (listPoly p).coeff (k + 1) ≤
      ((listPoly p).coeff k)^2 := by
  by_cases hi : k + 1 < p.length
  · have ht := tripleCheck_at (p.length - 2) p h (k - 1) (by omega)
    rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at ht
    simp only [listPoly_coeff]
    exact_mod_cast ht
  · have hz : p[k + 1]? = none := List.getElem?_eq_none (by omega)
    simp only [listPoly_coeff, hz, Option.getD_none, Nat.cast_zero, mul_zero]
    exact sq_nonneg _

def AllLC (n : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → (numB n).coeff (k - 1) * (numB n).coeff (k + 1) ≤
    ((numB n).coeff k)^2

theorem allLC_of_list (n : ℕ) (p : List ℕ) (he : listPoly p = numB n)
    (h : tripleCheck (p.length - 2) p = true) : AllLC n := by
  intro k hk
  rw [← he]
  exact listPoly_lc p h k hk

theorem even_le98 (m : ℕ) (hm : 3 ≤ m) (hhi : m ≤ 49) : AllLC (2 * m) := by
  interval_cases m
  · exact allLC_of_list 6 Bases.p006 Bases.numerator006 (by decide +kernel)
  · exact allLC_of_list 8 Bases.p008 Bases.numerator008 (by decide +kernel)
  · exact allLC_of_list 10 Bases.p010 Bases.numerator010 (by decide +kernel)
  · exact allLC_of_list 12 Bases.p012 Bases.numerator012 (by decide +kernel)
  · exact allLC_of_list 14 Bases.p014 Bases.numerator014 (by decide +kernel)
  · exact allLC_of_list 16 Bases.p016 Bases.numerator016 (by decide +kernel)
  · exact allLC_of_list 18 Bases.p018 Bases.numerator018 (by decide +kernel)
  · exact allLC_of_list 20 Bases.p020 Bases.numerator020 (by decide +kernel)
  · exact allLC_of_list 22 Bases.p022 Bases.numerator022 (by decide +kernel)
  · exact allLC_of_list 24 Bases.p024 Bases.numerator024 (by decide +kernel)
  · exact allLC_of_list 26 Bases.p026 Bases.numerator026 (by decide +kernel)
  · exact allLC_of_list 28 Bases.p028 Bases.numerator028 (by decide +kernel)
  · exact allLC_of_list 30 Bases.p030 Bases.numerator030 (by decide +kernel)
  · exact allLC_of_list 32 Bases.p032 Bases.numerator032 (by decide +kernel)
  · exact allLC_of_list 34 Bases.p034 Bases.numerator034 (by decide +kernel)
  · exact allLC_of_list 36 Bases.p036 Bases.numerator036 (by decide +kernel)
  · exact allLC_of_list 38 Bases.p038 Bases.numerator038 (by decide +kernel)
  · exact allLC_of_list 40 Bases.p040 Bases.numerator040 (by decide +kernel)
  · exact allLC_of_list 42 Bases.p042 Bases.numerator042 (by decide +kernel)
  · exact allLC_of_list 44 Bases.p044 Bases.numerator044 (by decide +kernel)
  · exact allLC_of_list 46 Bases.p046 Bases.numerator046 (by decide +kernel)
  · exact allLC_of_list 48 Bases.p048 Bases.numerator048 (by decide +kernel)
  · exact allLC_of_list 50 Bases.p050 Bases.numerator050 (by decide +kernel)
  · exact allLC_of_list 52 Bases.p052 Bases.numerator052 (by decide +kernel)
  · exact allLC_of_list 54 Bases.p054 Bases.numerator054 (by decide +kernel)
  · exact allLC_of_list 56 Bases.p056 Bases.numerator056 (by decide +kernel)
  · exact allLC_of_list 58 Bases.p058 Bases.numerator058 (by decide +kernel)
  · exact allLC_of_list 60 Bases.p060 Bases.numerator060 (by decide +kernel)
  · exact allLC_of_list 62 Bases.p062 Bases.numerator062 (by decide +kernel)
  · exact allLC_of_list 64 Bases.p064 Bases.numerator064 (by decide +kernel)
  · exact allLC_of_list 66 Bases.p066 Bases.numerator066 (by decide +kernel)
  · exact allLC_of_list 68 Bases.p068 Bases.numerator068 (by decide +kernel)
  · exact allLC_of_list 70 Bases.p070 Bases.numerator070 (by decide +kernel)
  · exact allLC_of_list 72 Bases.p072 Bases.numerator072 (by decide +kernel)
  · exact allLC_of_list 74 Bases.p074 Bases.numerator074 (by decide +kernel)
  · exact allLC_of_list 76 Bases.p076 Bases.numerator076 (by decide +kernel)
  · exact allLC_of_list 78 Bases.p078 Bases.numerator078 (by decide +kernel)
  · exact allLC_of_list 80 Bases.p080 Bases.numerator080 (by decide +kernel)
  · exact allLC_of_list 82 Bases.p082 Bases.numerator082 (by decide +kernel)
  · exact allLC_of_list 84 Bases.p084 Bases.numerator084 (by decide +kernel)
  · exact allLC_of_list 86 Bases.p086 Bases.numerator086 (by decide +kernel)
  · exact allLC_of_list 88 Bases.p088 Bases.numerator088 (by decide +kernel)
  · exact allLC_of_list 90 Bases.p090 Bases.numerator090 (by decide +kernel)
  · exact allLC_of_list 92 Bases.p092 Bases.numerator092 (by decide +kernel)
  · exact allLC_of_list 94 Bases.p094 Bases.numerator094 (by decide +kernel)
  · exact allLC_of_list 96 Bases.p096 Bases.numerator096 (by decide +kernel)
  · exact allLC_of_list 98 BinaryResearch.centralBase098 BinaryResearch.centralBase098_source
      (by decide +kernel)

theorem through99 (n : ℕ) (hn : 6 ≤ n) (hhi : n ≤ 99) : AllLC n := by
  unfold AllLC
  rw [BinaryResearch.numB_even_part n]
  exact even_le98 (n / 2) (by omega) (by omega)

end Swarm.BBFM7.FiniteLC
