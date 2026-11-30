import BBFM.Results

open Polynomial BinaryResearch BinaryCertificate
namespace Swarm.ChatGPTBBFM7
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Check consecutive triples using natural-number arithmetic. -/
def tripleCheck : ℕ → List ℕ → Bool
  | 0, _ => true
  | n + 1, a :: b :: c :: p =>
      decide (a * c ≤ b ^ 2) && tripleCheck n (b :: c :: p)
  | _ + 1, _ => false

lemma tripleCheck_at (n : ℕ) (p : List ℕ) (h : tripleCheck n p = true)
    (j : ℕ) (hj : j < n) :
    p[j]?.getD 0 * p[j + 2]?.getD 0 ≤ (p[j + 1]?.getD 0) ^ 2 := by
  induction n generalizing p j with
  | zero => omega
  | succ n ih =>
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
          | succ j => simpa [Nat.succ_add] using ih (b :: c :: p) h.2 j (by omega)

/-- A complete list certificate includes the entire zero tail. -/
theorem listPoly_logconcave (p : List ℕ)
    (h : tripleCheck (p.length - 2) p = true) (k : ℕ) (hk : 1 ≤ k) :
    (listPoly p).coeff (k - 1) * (listPoly p).coeff (k + 1) ≤
      ((listPoly p).coeff k) ^ 2 := by
  by_cases hi : k + 1 < p.length
  · have hh := tripleCheck_at (p.length - 2) p h (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at hh
    rw [listPoly_coeff, listPoly_coeff, listPoly_coeff]
    exact_mod_cast hh
  · have hnil : p[k + 1]? = none := List.getElem?_eq_none (by omega)
    rw [listPoly_coeff, listPoly_coeff, listPoly_coeff, hnil]
    simp

theorem lc006 (k : ℕ) (hk : 1 ≤ k) :
    (numB 6).coeff (k - 1) * (numB 6).coeff (k + 1) ≤
      ((numB 6).coeff k) ^ 2 := by
  rw [← Bases.numerator006]
  exact listPoly_logconcave Bases.p006 (by decide +kernel) k hk

theorem lc008 (k : ℕ) (hk : 1 ≤ k) :
    (numB 8).coeff (k - 1) * (numB 8).coeff (k + 1) ≤
      ((numB 8).coeff k) ^ 2 := by
  rw [← Bases.numerator008]
  exact listPoly_logconcave Bases.p008 (by decide +kernel) k hk

theorem lc010 (k : ℕ) (hk : 1 ≤ k) :
    (numB 10).coeff (k - 1) * (numB 10).coeff (k + 1) ≤
      ((numB 10).coeff k) ^ 2 := by
  rw [← Bases.numerator010]
  exact listPoly_logconcave Bases.p010 (by decide +kernel) k hk

theorem lc012 (k : ℕ) (hk : 1 ≤ k) :
    (numB 12).coeff (k - 1) * (numB 12).coeff (k + 1) ≤
      ((numB 12).coeff k) ^ 2 := by
  rw [← Bases.numerator012]
  exact listPoly_logconcave Bases.p012 (by decide +kernel) k hk

theorem lc014 (k : ℕ) (hk : 1 ≤ k) :
    (numB 14).coeff (k - 1) * (numB 14).coeff (k + 1) ≤
      ((numB 14).coeff k) ^ 2 := by
  rw [← Bases.numerator014]
  exact listPoly_logconcave Bases.p014 (by decide +kernel) k hk

theorem lc016 (k : ℕ) (hk : 1 ≤ k) :
    (numB 16).coeff (k - 1) * (numB 16).coeff (k + 1) ≤
      ((numB 16).coeff k) ^ 2 := by
  rw [← Bases.numerator016]
  exact listPoly_logconcave Bases.p016 (by decide +kernel) k hk

theorem lc018 (k : ℕ) (hk : 1 ≤ k) :
    (numB 18).coeff (k - 1) * (numB 18).coeff (k + 1) ≤
      ((numB 18).coeff k) ^ 2 := by
  rw [← Bases.numerator018]
  exact listPoly_logconcave Bases.p018 (by decide +kernel) k hk

theorem lc020 (k : ℕ) (hk : 1 ≤ k) :
    (numB 20).coeff (k - 1) * (numB 20).coeff (k + 1) ≤
      ((numB 20).coeff k) ^ 2 := by
  rw [← Bases.numerator020]
  exact listPoly_logconcave Bases.p020 (by decide +kernel) k hk

theorem lc022 (k : ℕ) (hk : 1 ≤ k) :
    (numB 22).coeff (k - 1) * (numB 22).coeff (k + 1) ≤
      ((numB 22).coeff k) ^ 2 := by
  rw [← Bases.numerator022]
  exact listPoly_logconcave Bases.p022 (by decide +kernel) k hk

theorem lc024 (k : ℕ) (hk : 1 ≤ k) :
    (numB 24).coeff (k - 1) * (numB 24).coeff (k + 1) ≤
      ((numB 24).coeff k) ^ 2 := by
  rw [← Bases.numerator024]
  exact listPoly_logconcave Bases.p024 (by decide +kernel) k hk

theorem lc026 (k : ℕ) (hk : 1 ≤ k) :
    (numB 26).coeff (k - 1) * (numB 26).coeff (k + 1) ≤
      ((numB 26).coeff k) ^ 2 := by
  rw [← Bases.numerator026]
  exact listPoly_logconcave Bases.p026 (by decide +kernel) k hk

theorem lc028 (k : ℕ) (hk : 1 ≤ k) :
    (numB 28).coeff (k - 1) * (numB 28).coeff (k + 1) ≤
      ((numB 28).coeff k) ^ 2 := by
  rw [← Bases.numerator028]
  exact listPoly_logconcave Bases.p028 (by decide +kernel) k hk

theorem lc030 (k : ℕ) (hk : 1 ≤ k) :
    (numB 30).coeff (k - 1) * (numB 30).coeff (k + 1) ≤
      ((numB 30).coeff k) ^ 2 := by
  rw [← Bases.numerator030]
  exact listPoly_logconcave Bases.p030 (by decide +kernel) k hk

theorem lc032 (k : ℕ) (hk : 1 ≤ k) :
    (numB 32).coeff (k - 1) * (numB 32).coeff (k + 1) ≤
      ((numB 32).coeff k) ^ 2 := by
  rw [← Bases.numerator032]
  exact listPoly_logconcave Bases.p032 (by decide +kernel) k hk

theorem lc034 (k : ℕ) (hk : 1 ≤ k) :
    (numB 34).coeff (k - 1) * (numB 34).coeff (k + 1) ≤
      ((numB 34).coeff k) ^ 2 := by
  rw [← Bases.numerator034]
  exact listPoly_logconcave Bases.p034 (by decide +kernel) k hk

theorem lc036 (k : ℕ) (hk : 1 ≤ k) :
    (numB 36).coeff (k - 1) * (numB 36).coeff (k + 1) ≤
      ((numB 36).coeff k) ^ 2 := by
  rw [← Bases.numerator036]
  exact listPoly_logconcave Bases.p036 (by decide +kernel) k hk

theorem lc038 (k : ℕ) (hk : 1 ≤ k) :
    (numB 38).coeff (k - 1) * (numB 38).coeff (k + 1) ≤
      ((numB 38).coeff k) ^ 2 := by
  rw [← Bases.numerator038]
  exact listPoly_logconcave Bases.p038 (by decide +kernel) k hk

theorem lc040 (k : ℕ) (hk : 1 ≤ k) :
    (numB 40).coeff (k - 1) * (numB 40).coeff (k + 1) ≤
      ((numB 40).coeff k) ^ 2 := by
  rw [← Bases.numerator040]
  exact listPoly_logconcave Bases.p040 (by decide +kernel) k hk

theorem lc042 (k : ℕ) (hk : 1 ≤ k) :
    (numB 42).coeff (k - 1) * (numB 42).coeff (k + 1) ≤
      ((numB 42).coeff k) ^ 2 := by
  rw [← Bases.numerator042]
  exact listPoly_logconcave Bases.p042 (by decide +kernel) k hk

theorem lc044 (k : ℕ) (hk : 1 ≤ k) :
    (numB 44).coeff (k - 1) * (numB 44).coeff (k + 1) ≤
      ((numB 44).coeff k) ^ 2 := by
  rw [← Bases.numerator044]
  exact listPoly_logconcave Bases.p044 (by decide +kernel) k hk

theorem lc046 (k : ℕ) (hk : 1 ≤ k) :
    (numB 46).coeff (k - 1) * (numB 46).coeff (k + 1) ≤
      ((numB 46).coeff k) ^ 2 := by
  rw [← Bases.numerator046]
  exact listPoly_logconcave Bases.p046 (by decide +kernel) k hk

theorem lc048 (k : ℕ) (hk : 1 ≤ k) :
    (numB 48).coeff (k - 1) * (numB 48).coeff (k + 1) ≤
      ((numB 48).coeff k) ^ 2 := by
  rw [← Bases.numerator048]
  exact listPoly_logconcave Bases.p048 (by decide +kernel) k hk

theorem lc050 (k : ℕ) (hk : 1 ≤ k) :
    (numB 50).coeff (k - 1) * (numB 50).coeff (k + 1) ≤
      ((numB 50).coeff k) ^ 2 := by
  rw [← Bases.numerator050]
  exact listPoly_logconcave Bases.p050 (by decide +kernel) k hk

theorem lc052 (k : ℕ) (hk : 1 ≤ k) :
    (numB 52).coeff (k - 1) * (numB 52).coeff (k + 1) ≤
      ((numB 52).coeff k) ^ 2 := by
  rw [← Bases.numerator052]
  exact listPoly_logconcave Bases.p052 (by decide +kernel) k hk

theorem lc054 (k : ℕ) (hk : 1 ≤ k) :
    (numB 54).coeff (k - 1) * (numB 54).coeff (k + 1) ≤
      ((numB 54).coeff k) ^ 2 := by
  rw [← Bases.numerator054]
  exact listPoly_logconcave Bases.p054 (by decide +kernel) k hk

theorem lc056 (k : ℕ) (hk : 1 ≤ k) :
    (numB 56).coeff (k - 1) * (numB 56).coeff (k + 1) ≤
      ((numB 56).coeff k) ^ 2 := by
  rw [← Bases.numerator056]
  exact listPoly_logconcave Bases.p056 (by decide +kernel) k hk

theorem lc058 (k : ℕ) (hk : 1 ≤ k) :
    (numB 58).coeff (k - 1) * (numB 58).coeff (k + 1) ≤
      ((numB 58).coeff k) ^ 2 := by
  rw [← Bases.numerator058]
  exact listPoly_logconcave Bases.p058 (by decide +kernel) k hk

theorem lc060 (k : ℕ) (hk : 1 ≤ k) :
    (numB 60).coeff (k - 1) * (numB 60).coeff (k + 1) ≤
      ((numB 60).coeff k) ^ 2 := by
  rw [← Bases.numerator060]
  exact listPoly_logconcave Bases.p060 (by decide +kernel) k hk

theorem lc062 (k : ℕ) (hk : 1 ≤ k) :
    (numB 62).coeff (k - 1) * (numB 62).coeff (k + 1) ≤
      ((numB 62).coeff k) ^ 2 := by
  rw [← Bases.numerator062]
  exact listPoly_logconcave Bases.p062 (by decide +kernel) k hk

theorem lc064 (k : ℕ) (hk : 1 ≤ k) :
    (numB 64).coeff (k - 1) * (numB 64).coeff (k + 1) ≤
      ((numB 64).coeff k) ^ 2 := by
  rw [← Bases.numerator064]
  exact listPoly_logconcave Bases.p064 (by decide +kernel) k hk

theorem lc066 (k : ℕ) (hk : 1 ≤ k) :
    (numB 66).coeff (k - 1) * (numB 66).coeff (k + 1) ≤
      ((numB 66).coeff k) ^ 2 := by
  rw [← Bases.numerator066]
  exact listPoly_logconcave Bases.p066 (by decide +kernel) k hk

theorem lc068 (k : ℕ) (hk : 1 ≤ k) :
    (numB 68).coeff (k - 1) * (numB 68).coeff (k + 1) ≤
      ((numB 68).coeff k) ^ 2 := by
  rw [← Bases.numerator068]
  exact listPoly_logconcave Bases.p068 (by decide +kernel) k hk

theorem lc070 (k : ℕ) (hk : 1 ≤ k) :
    (numB 70).coeff (k - 1) * (numB 70).coeff (k + 1) ≤
      ((numB 70).coeff k) ^ 2 := by
  rw [← Bases.numerator070]
  exact listPoly_logconcave Bases.p070 (by decide +kernel) k hk

theorem lc072 (k : ℕ) (hk : 1 ≤ k) :
    (numB 72).coeff (k - 1) * (numB 72).coeff (k + 1) ≤
      ((numB 72).coeff k) ^ 2 := by
  rw [← Bases.numerator072]
  exact listPoly_logconcave Bases.p072 (by decide +kernel) k hk

theorem lc074 (k : ℕ) (hk : 1 ≤ k) :
    (numB 74).coeff (k - 1) * (numB 74).coeff (k + 1) ≤
      ((numB 74).coeff k) ^ 2 := by
  rw [← Bases.numerator074]
  exact listPoly_logconcave Bases.p074 (by decide +kernel) k hk

theorem lc076 (k : ℕ) (hk : 1 ≤ k) :
    (numB 76).coeff (k - 1) * (numB 76).coeff (k + 1) ≤
      ((numB 76).coeff k) ^ 2 := by
  rw [← Bases.numerator076]
  exact listPoly_logconcave Bases.p076 (by decide +kernel) k hk

theorem lc078 (k : ℕ) (hk : 1 ≤ k) :
    (numB 78).coeff (k - 1) * (numB 78).coeff (k + 1) ≤
      ((numB 78).coeff k) ^ 2 := by
  rw [← Bases.numerator078]
  exact listPoly_logconcave Bases.p078 (by decide +kernel) k hk

theorem lc080 (k : ℕ) (hk : 1 ≤ k) :
    (numB 80).coeff (k - 1) * (numB 80).coeff (k + 1) ≤
      ((numB 80).coeff k) ^ 2 := by
  rw [← Bases.numerator080]
  exact listPoly_logconcave Bases.p080 (by decide +kernel) k hk

theorem lc082 (k : ℕ) (hk : 1 ≤ k) :
    (numB 82).coeff (k - 1) * (numB 82).coeff (k + 1) ≤
      ((numB 82).coeff k) ^ 2 := by
  rw [← Bases.numerator082]
  exact listPoly_logconcave Bases.p082 (by decide +kernel) k hk

theorem lc084 (k : ℕ) (hk : 1 ≤ k) :
    (numB 84).coeff (k - 1) * (numB 84).coeff (k + 1) ≤
      ((numB 84).coeff k) ^ 2 := by
  rw [← Bases.numerator084]
  exact listPoly_logconcave Bases.p084 (by decide +kernel) k hk

theorem lc086 (k : ℕ) (hk : 1 ≤ k) :
    (numB 86).coeff (k - 1) * (numB 86).coeff (k + 1) ≤
      ((numB 86).coeff k) ^ 2 := by
  rw [← Bases.numerator086]
  exact listPoly_logconcave Bases.p086 (by decide +kernel) k hk

theorem lc088 (k : ℕ) (hk : 1 ≤ k) :
    (numB 88).coeff (k - 1) * (numB 88).coeff (k + 1) ≤
      ((numB 88).coeff k) ^ 2 := by
  rw [← Bases.numerator088]
  exact listPoly_logconcave Bases.p088 (by decide +kernel) k hk

theorem lc090 (k : ℕ) (hk : 1 ≤ k) :
    (numB 90).coeff (k - 1) * (numB 90).coeff (k + 1) ≤
      ((numB 90).coeff k) ^ 2 := by
  rw [← Bases.numerator090]
  exact listPoly_logconcave Bases.p090 (by decide +kernel) k hk

theorem lc092 (k : ℕ) (hk : 1 ≤ k) :
    (numB 92).coeff (k - 1) * (numB 92).coeff (k + 1) ≤
      ((numB 92).coeff k) ^ 2 := by
  rw [← Bases.numerator092]
  exact listPoly_logconcave Bases.p092 (by decide +kernel) k hk

theorem lc094 (k : ℕ) (hk : 1 ≤ k) :
    (numB 94).coeff (k - 1) * (numB 94).coeff (k + 1) ≤
      ((numB 94).coeff k) ^ 2 := by
  rw [← Bases.numerator094]
  exact listPoly_logconcave Bases.p094 (by decide +kernel) k hk

theorem lc096 (k : ℕ) (hk : 1 ≤ k) :
    (numB 96).coeff (k - 1) * (numB 96).coeff (k + 1) ≤
      ((numB 96).coeff k) ^ 2 := by
  rw [← Bases.numerator096]
  exact listPoly_logconcave Bases.p096 (by decide +kernel) k hk

/-- All coefficients of every even source parameter from 6 through 96. -/
theorem even_logconcave_through96 (m : ℕ) (hm : 3 ≤ m) (hm' : m ≤ 48)
    (k : ℕ) (hk : 1 ≤ k) :
    (numB (2 * m)).coeff (k - 1) * (numB (2 * m)).coeff (k + 1) ≤
      ((numB (2 * m)).coeff k) ^ 2 := by
  interval_cases m
  · exact lc006 k hk
  · exact lc008 k hk
  · exact lc010 k hk
  · exact lc012 k hk
  · exact lc014 k hk
  · exact lc016 k hk
  · exact lc018 k hk
  · exact lc020 k hk
  · exact lc022 k hk
  · exact lc024 k hk
  · exact lc026 k hk
  · exact lc028 k hk
  · exact lc030 k hk
  · exact lc032 k hk
  · exact lc034 k hk
  · exact lc036 k hk
  · exact lc038 k hk
  · exact lc040 k hk
  · exact lc042 k hk
  · exact lc044 k hk
  · exact lc046 k hk
  · exact lc048 k hk
  · exact lc050 k hk
  · exact lc052 k hk
  · exact lc054 k hk
  · exact lc056 k hk
  · exact lc058 k hk
  · exact lc060 k hk
  · exact lc062 k hk
  · exact lc064 k hk
  · exact lc066 k hk
  · exact lc068 k hk
  · exact lc070 k hk
  · exact lc072 k hk
  · exact lc074 k hk
  · exact lc076 k hk
  · exact lc078 k hk
  · exact lc080 k hk
  · exact lc082 k hk
  · exact lc084 k hk
  · exact lc086 k hk
  · exact lc088 k hk
  · exact lc090 k hk
  · exact lc092 k hk
  · exact lc094 k hk
  · exact lc096 k hk

/-- All coefficient inequalities for all parameters 6 through 97. -/
theorem logconcave_through97 (n : ℕ) (hn : 6 ≤ n) (hn' : n ≤ 97)
    (k : ℕ) (hk : 1 ≤ k) :
    (numB n).coeff (k - 1) * (numB n).coeff (k + 1) ≤
      ((numB n).coeff k) ^ 2 := by
  rw [numB_even_part n]
  exact even_logconcave_through96 (n / 2) (by omega) (by omega) k hk

end Swarm.ChatGPTBBFM7
