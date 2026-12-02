import BBFM.Binary.PrefixBudget
import BBFM.Binary.Unimodality.Bases.N024
import BBFM.Binary.Unimodality.Bases.N050

open Polynomial Finset BinaryResearch BinaryCertificate

namespace Swarm.BBFM7.MiddleBlockMixedLC
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem val_eq (a v : ℕ) (ha : a ≠ 0)
    (hd : 2 ^ v ∣ a) (hn : ¬ 2 ^ (v + 1) ∣ a) :
    padicValNat 2 a = v := by
  have h1 := (padicValNat_dvd_iff_le_of_ne_one (n := v)
    (by norm_num : 2 ≠ 1) ha).mp hd
  have h2 : ¬ v + 1 ≤ padicValNat 2 a := by
    intro h
    exact hn ((padicValNat_dvd_iff_le_of_ne_one (n := v + 1)
      (by norm_num : 2 ≠ 1) ha).mpr h)
  omega

private theorem tail25 :
    (tailFactor 25 25).coeff 0 = 1 ∧
    (tailFactor 25 25).coeff 1 = 0 ∧
    (tailFactor 25 25).coeff 2 = 0 ∧
    (tailFactor 25 25).coeff 3 = 0 ∧
    (tailFactor 25 25).coeff 4 = 0 ∧
    (tailFactor 25 25).coeff 5 = 0 ∧
    (tailFactor 25 25).coeff 6 = 0 := by
  norm_num [tailFactor_self, coeff_one]

private theorem jump25_low :
    (jump 25).coeff 0 = 1 ∧
    (jump 25).coeff 1 = 0 ∧
    (jump 25).coeff 2 = 1 ∧
    (jump 25).coeff 3 = 0 ∧
    (jump 25).coeff 4 = 1 ∧
    (jump 25).coeff 5 = 0 ∧
    (jump 25).coeff 6 = 1 := by
  have hL : jumpLength 25 = 4 := by
    unfold jumpLength
    rw [show (25 : ℕ) + 1 = 26 by decide,
      val_eq 26 1 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail26 :
    (tailFactor 26 25).coeff 0 = 1 ∧
    (tailFactor 26 25).coeff 1 = 0 ∧
    (tailFactor 26 25).coeff 2 = 1 ∧
    (tailFactor 26 25).coeff 3 = 0 ∧
    (tailFactor 26 25).coeff 4 = 1 ∧
    (tailFactor 26 25).coeff 5 = 0 ∧
    (tailFactor 26 25).coeff 6 = 1 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail25
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump25_low
  norm_num [tailFactor_top_step 25 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump26_low :
    (jump 26).coeff 0 = 1 ∧
    (jump 26).coeff 1 = 0 ∧
    (jump 26).coeff 2 = 1 ∧
    (jump 26).coeff 3 = 0 ∧
    (jump 26).coeff 4 = 0 ∧
    (jump 26).coeff 5 = 0 ∧
    (jump 26).coeff 6 = 0 := by
  have hL : jumpLength 26 = 2 := by
    unfold jumpLength
    rw [show (26 : ℕ) + 1 = 27 by decide,
      val_eq 27 0 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail27 :
    (tailFactor 27 25).coeff 0 = 1 ∧
    (tailFactor 27 25).coeff 1 = 0 ∧
    (tailFactor 27 25).coeff 2 = 2 ∧
    (tailFactor 27 25).coeff 3 = 0 ∧
    (tailFactor 27 25).coeff 4 = 2 ∧
    (tailFactor 27 25).coeff 5 = 0 ∧
    (tailFactor 27 25).coeff 6 = 2 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail26
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump26_low
  norm_num [tailFactor_top_step 26 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump27_low :
    (jump 27).coeff 0 = 1 ∧
    (jump 27).coeff 1 = 0 ∧
    (jump 27).coeff 2 = 1 ∧
    (jump 27).coeff 3 = 0 ∧
    (jump 27).coeff 4 = 1 ∧
    (jump 27).coeff 5 = 0 ∧
    (jump 27).coeff 6 = 1 := by
  have hL : jumpLength 27 = 8 := by
    unfold jumpLength
    rw [show (27 : ℕ) + 1 = 28 by decide,
      val_eq 28 2 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail28 :
    (tailFactor 28 25).coeff 0 = 1 ∧
    (tailFactor 28 25).coeff 1 = 0 ∧
    (tailFactor 28 25).coeff 2 = 3 ∧
    (tailFactor 28 25).coeff 3 = 0 ∧
    (tailFactor 28 25).coeff 4 = 5 ∧
    (tailFactor 28 25).coeff 5 = 0 ∧
    (tailFactor 28 25).coeff 6 = 7 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail27
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump27_low
  norm_num [tailFactor_top_step 27 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump28_low :
    (jump 28).coeff 0 = 1 ∧
    (jump 28).coeff 1 = 0 ∧
    (jump 28).coeff 2 = 1 ∧
    (jump 28).coeff 3 = 0 ∧
    (jump 28).coeff 4 = 0 ∧
    (jump 28).coeff 5 = 0 ∧
    (jump 28).coeff 6 = 0 := by
  have hL : jumpLength 28 = 2 := by
    unfold jumpLength
    rw [show (28 : ℕ) + 1 = 29 by decide,
      val_eq 29 0 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail29 :
    (tailFactor 29 25).coeff 0 = 1 ∧
    (tailFactor 29 25).coeff 1 = 0 ∧
    (tailFactor 29 25).coeff 2 = 4 ∧
    (tailFactor 29 25).coeff 3 = 0 ∧
    (tailFactor 29 25).coeff 4 = 8 ∧
    (tailFactor 29 25).coeff 5 = 0 ∧
    (tailFactor 29 25).coeff 6 = 12 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail28
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump28_low
  norm_num [tailFactor_top_step 28 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump29_low :
    (jump 29).coeff 0 = 1 ∧
    (jump 29).coeff 1 = 0 ∧
    (jump 29).coeff 2 = 1 ∧
    (jump 29).coeff 3 = 0 ∧
    (jump 29).coeff 4 = 1 ∧
    (jump 29).coeff 5 = 0 ∧
    (jump 29).coeff 6 = 1 := by
  have hL : jumpLength 29 = 4 := by
    unfold jumpLength
    rw [show (29 : ℕ) + 1 = 30 by decide,
      val_eq 30 1 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail30 :
    (tailFactor 30 25).coeff 0 = 1 ∧
    (tailFactor 30 25).coeff 1 = 0 ∧
    (tailFactor 30 25).coeff 2 = 5 ∧
    (tailFactor 30 25).coeff 3 = 0 ∧
    (tailFactor 30 25).coeff 4 = 13 ∧
    (tailFactor 30 25).coeff 5 = 0 ∧
    (tailFactor 30 25).coeff 6 = 25 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail29
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump29_low
  norm_num [tailFactor_top_step 29 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump30_low :
    (jump 30).coeff 0 = 1 ∧
    (jump 30).coeff 1 = 0 ∧
    (jump 30).coeff 2 = 1 ∧
    (jump 30).coeff 3 = 0 ∧
    (jump 30).coeff 4 = 0 ∧
    (jump 30).coeff 5 = 0 ∧
    (jump 30).coeff 6 = 0 := by
  have hL : jumpLength 30 = 2 := by
    unfold jumpLength
    rw [show (30 : ℕ) + 1 = 31 by decide,
      val_eq 31 0 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail31 :
    (tailFactor 31 25).coeff 0 = 1 ∧
    (tailFactor 31 25).coeff 1 = 0 ∧
    (tailFactor 31 25).coeff 2 = 6 ∧
    (tailFactor 31 25).coeff 3 = 0 ∧
    (tailFactor 31 25).coeff 4 = 18 ∧
    (tailFactor 31 25).coeff 5 = 0 ∧
    (tailFactor 31 25).coeff 6 = 38 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail30
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump30_low
  norm_num [tailFactor_top_step 30 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump31_low :
    (jump 31).coeff 0 = 1 ∧
    (jump 31).coeff 1 = 0 ∧
    (jump 31).coeff 2 = 1 ∧
    (jump 31).coeff 3 = 0 ∧
    (jump 31).coeff 4 = 1 ∧
    (jump 31).coeff 5 = 0 ∧
    (jump 31).coeff 6 = 1 := by
  have hL : jumpLength 31 = 64 := by
    unfold jumpLength
    rw [show (31 : ℕ) + 1 = 32 by decide,
      val_eq 32 5 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail32 :
    (tailFactor 32 25).coeff 0 = 1 ∧
    (tailFactor 32 25).coeff 1 = 0 ∧
    (tailFactor 32 25).coeff 2 = 7 ∧
    (tailFactor 32 25).coeff 3 = 0 ∧
    (tailFactor 32 25).coeff 4 = 25 ∧
    (tailFactor 32 25).coeff 5 = 0 ∧
    (tailFactor 32 25).coeff 6 = 63 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail31
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump31_low
  norm_num [tailFactor_top_step 31 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump32_low :
    (jump 32).coeff 0 = 1 ∧
    (jump 32).coeff 1 = 0 ∧
    (jump 32).coeff 2 = 1 ∧
    (jump 32).coeff 3 = 0 ∧
    (jump 32).coeff 4 = 0 ∧
    (jump 32).coeff 5 = 0 ∧
    (jump 32).coeff 6 = 0 := by
  have hL : jumpLength 32 = 2 := by
    unfold jumpLength
    rw [show (32 : ℕ) + 1 = 33 by decide,
      val_eq 33 0 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail33 :
    (tailFactor 33 25).coeff 0 = 1 ∧
    (tailFactor 33 25).coeff 1 = 0 ∧
    (tailFactor 33 25).coeff 2 = 8 ∧
    (tailFactor 33 25).coeff 3 = 0 ∧
    (tailFactor 33 25).coeff 4 = 32 ∧
    (tailFactor 33 25).coeff 5 = 0 ∧
    (tailFactor 33 25).coeff 6 = 88 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail32
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump32_low
  norm_num [tailFactor_top_step 32 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump33_low :
    (jump 33).coeff 0 = 1 ∧
    (jump 33).coeff 1 = 0 ∧
    (jump 33).coeff 2 = 1 ∧
    (jump 33).coeff 3 = 0 ∧
    (jump 33).coeff 4 = 1 ∧
    (jump 33).coeff 5 = 0 ∧
    (jump 33).coeff 6 = 1 := by
  have hL : jumpLength 33 = 4 := by
    unfold jumpLength
    rw [show (33 : ℕ) + 1 = 34 by decide,
      val_eq 34 1 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail34 :
    (tailFactor 34 25).coeff 0 = 1 ∧
    (tailFactor 34 25).coeff 1 = 0 ∧
    (tailFactor 34 25).coeff 2 = 9 ∧
    (tailFactor 34 25).coeff 3 = 0 ∧
    (tailFactor 34 25).coeff 4 = 41 ∧
    (tailFactor 34 25).coeff 5 = 0 ∧
    (tailFactor 34 25).coeff 6 = 129 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail33
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump33_low
  norm_num [tailFactor_top_step 33 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump34_low :
    (jump 34).coeff 0 = 1 ∧
    (jump 34).coeff 1 = 0 ∧
    (jump 34).coeff 2 = 1 ∧
    (jump 34).coeff 3 = 0 ∧
    (jump 34).coeff 4 = 0 ∧
    (jump 34).coeff 5 = 0 ∧
    (jump 34).coeff 6 = 0 := by
  have hL : jumpLength 34 = 2 := by
    unfold jumpLength
    rw [show (34 : ℕ) + 1 = 35 by decide,
      val_eq 35 0 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail35 :
    (tailFactor 35 25).coeff 0 = 1 ∧
    (tailFactor 35 25).coeff 1 = 0 ∧
    (tailFactor 35 25).coeff 2 = 10 ∧
    (tailFactor 35 25).coeff 3 = 0 ∧
    (tailFactor 35 25).coeff 4 = 50 ∧
    (tailFactor 35 25).coeff 5 = 0 ∧
    (tailFactor 35 25).coeff 6 = 170 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail34
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump34_low
  norm_num [tailFactor_top_step 34 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump35_low :
    (jump 35).coeff 0 = 1 ∧
    (jump 35).coeff 1 = 0 ∧
    (jump 35).coeff 2 = 1 ∧
    (jump 35).coeff 3 = 0 ∧
    (jump 35).coeff 4 = 1 ∧
    (jump 35).coeff 5 = 0 ∧
    (jump 35).coeff 6 = 1 := by
  have hL : jumpLength 35 = 8 := by
    unfold jumpLength
    rw [show (35 : ℕ) + 1 = 36 by decide,
      val_eq 36 2 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail36 :
    (tailFactor 36 25).coeff 0 = 1 ∧
    (tailFactor 36 25).coeff 1 = 0 ∧
    (tailFactor 36 25).coeff 2 = 11 ∧
    (tailFactor 36 25).coeff 3 = 0 ∧
    (tailFactor 36 25).coeff 4 = 61 ∧
    (tailFactor 36 25).coeff 5 = 0 ∧
    (tailFactor 36 25).coeff 6 = 231 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail35
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump35_low
  norm_num [tailFactor_top_step 35 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump36_low :
    (jump 36).coeff 0 = 1 ∧
    (jump 36).coeff 1 = 0 ∧
    (jump 36).coeff 2 = 1 ∧
    (jump 36).coeff 3 = 0 ∧
    (jump 36).coeff 4 = 0 ∧
    (jump 36).coeff 5 = 0 ∧
    (jump 36).coeff 6 = 0 := by
  have hL : jumpLength 36 = 2 := by
    unfold jumpLength
    rw [show (36 : ℕ) + 1 = 37 by decide,
      val_eq 37 0 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail37 :
    (tailFactor 37 25).coeff 0 = 1 ∧
    (tailFactor 37 25).coeff 1 = 0 ∧
    (tailFactor 37 25).coeff 2 = 12 ∧
    (tailFactor 37 25).coeff 3 = 0 ∧
    (tailFactor 37 25).coeff 4 = 72 ∧
    (tailFactor 37 25).coeff 5 = 0 ∧
    (tailFactor 37 25).coeff 6 = 292 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail36
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump36_low
  norm_num [tailFactor_top_step 36 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump37_low :
    (jump 37).coeff 0 = 1 ∧
    (jump 37).coeff 1 = 0 ∧
    (jump 37).coeff 2 = 1 ∧
    (jump 37).coeff 3 = 0 ∧
    (jump 37).coeff 4 = 1 ∧
    (jump 37).coeff 5 = 0 ∧
    (jump 37).coeff 6 = 1 := by
  have hL : jumpLength 37 = 4 := by
    unfold jumpLength
    rw [show (37 : ℕ) + 1 = 38 by decide,
      val_eq 38 1 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail38 :
    (tailFactor 38 25).coeff 0 = 1 ∧
    (tailFactor 38 25).coeff 1 = 0 ∧
    (tailFactor 38 25).coeff 2 = 13 ∧
    (tailFactor 38 25).coeff 3 = 0 ∧
    (tailFactor 38 25).coeff 4 = 85 ∧
    (tailFactor 38 25).coeff 5 = 0 ∧
    (tailFactor 38 25).coeff 6 = 377 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail37
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump37_low
  norm_num [tailFactor_top_step 37 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump38_low :
    (jump 38).coeff 0 = 1 ∧
    (jump 38).coeff 1 = 0 ∧
    (jump 38).coeff 2 = 1 ∧
    (jump 38).coeff 3 = 0 ∧
    (jump 38).coeff 4 = 0 ∧
    (jump 38).coeff 5 = 0 ∧
    (jump 38).coeff 6 = 0 := by
  have hL : jumpLength 38 = 2 := by
    unfold jumpLength
    rw [show (38 : ℕ) + 1 = 39 by decide,
      val_eq 39 0 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail39 :
    (tailFactor 39 25).coeff 0 = 1 ∧
    (tailFactor 39 25).coeff 1 = 0 ∧
    (tailFactor 39 25).coeff 2 = 14 ∧
    (tailFactor 39 25).coeff 3 = 0 ∧
    (tailFactor 39 25).coeff 4 = 98 ∧
    (tailFactor 39 25).coeff 5 = 0 ∧
    (tailFactor 39 25).coeff 6 = 462 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail38
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump38_low
  norm_num [tailFactor_top_step 38 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump39_low :
    (jump 39).coeff 0 = 1 ∧
    (jump 39).coeff 1 = 0 ∧
    (jump 39).coeff 2 = 1 ∧
    (jump 39).coeff 3 = 0 ∧
    (jump 39).coeff 4 = 1 ∧
    (jump 39).coeff 5 = 0 ∧
    (jump 39).coeff 6 = 1 := by
  have hL : jumpLength 39 = 16 := by
    unfold jumpLength
    rw [show (39 : ℕ) + 1 = 40 by decide,
      val_eq 40 3 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail40 :
    (tailFactor 40 25).coeff 0 = 1 ∧
    (tailFactor 40 25).coeff 1 = 0 ∧
    (tailFactor 40 25).coeff 2 = 15 ∧
    (tailFactor 40 25).coeff 3 = 0 ∧
    (tailFactor 40 25).coeff 4 = 113 ∧
    (tailFactor 40 25).coeff 5 = 0 ∧
    (tailFactor 40 25).coeff 6 = 575 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail39
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump39_low
  norm_num [tailFactor_top_step 39 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump40_low :
    (jump 40).coeff 0 = 1 ∧
    (jump 40).coeff 1 = 0 ∧
    (jump 40).coeff 2 = 1 ∧
    (jump 40).coeff 3 = 0 ∧
    (jump 40).coeff 4 = 0 ∧
    (jump 40).coeff 5 = 0 ∧
    (jump 40).coeff 6 = 0 := by
  have hL : jumpLength 40 = 2 := by
    unfold jumpLength
    rw [show (40 : ℕ) + 1 = 41 by decide,
      val_eq 41 0 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail41 :
    (tailFactor 41 25).coeff 0 = 1 ∧
    (tailFactor 41 25).coeff 1 = 0 ∧
    (tailFactor 41 25).coeff 2 = 16 ∧
    (tailFactor 41 25).coeff 3 = 0 ∧
    (tailFactor 41 25).coeff 4 = 128 ∧
    (tailFactor 41 25).coeff 5 = 0 ∧
    (tailFactor 41 25).coeff 6 = 688 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail40
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump40_low
  norm_num [tailFactor_top_step 40 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump41_low :
    (jump 41).coeff 0 = 1 ∧
    (jump 41).coeff 1 = 0 ∧
    (jump 41).coeff 2 = 1 ∧
    (jump 41).coeff 3 = 0 ∧
    (jump 41).coeff 4 = 1 ∧
    (jump 41).coeff 5 = 0 ∧
    (jump 41).coeff 6 = 1 := by
  have hL : jumpLength 41 = 4 := by
    unfold jumpLength
    rw [show (41 : ℕ) + 1 = 42 by decide,
      val_eq 42 1 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail42 :
    (tailFactor 42 25).coeff 0 = 1 ∧
    (tailFactor 42 25).coeff 1 = 0 ∧
    (tailFactor 42 25).coeff 2 = 17 ∧
    (tailFactor 42 25).coeff 3 = 0 ∧
    (tailFactor 42 25).coeff 4 = 145 ∧
    (tailFactor 42 25).coeff 5 = 0 ∧
    (tailFactor 42 25).coeff 6 = 833 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail41
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump41_low
  norm_num [tailFactor_top_step 41 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump42_low :
    (jump 42).coeff 0 = 1 ∧
    (jump 42).coeff 1 = 0 ∧
    (jump 42).coeff 2 = 1 ∧
    (jump 42).coeff 3 = 0 ∧
    (jump 42).coeff 4 = 0 ∧
    (jump 42).coeff 5 = 0 ∧
    (jump 42).coeff 6 = 0 := by
  have hL : jumpLength 42 = 2 := by
    unfold jumpLength
    rw [show (42 : ℕ) + 1 = 43 by decide,
      val_eq 43 0 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail43 :
    (tailFactor 43 25).coeff 0 = 1 ∧
    (tailFactor 43 25).coeff 1 = 0 ∧
    (tailFactor 43 25).coeff 2 = 18 ∧
    (tailFactor 43 25).coeff 3 = 0 ∧
    (tailFactor 43 25).coeff 4 = 162 ∧
    (tailFactor 43 25).coeff 5 = 0 ∧
    (tailFactor 43 25).coeff 6 = 978 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail42
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump42_low
  norm_num [tailFactor_top_step 42 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump43_low :
    (jump 43).coeff 0 = 1 ∧
    (jump 43).coeff 1 = 0 ∧
    (jump 43).coeff 2 = 1 ∧
    (jump 43).coeff 3 = 0 ∧
    (jump 43).coeff 4 = 1 ∧
    (jump 43).coeff 5 = 0 ∧
    (jump 43).coeff 6 = 1 := by
  have hL : jumpLength 43 = 8 := by
    unfold jumpLength
    rw [show (43 : ℕ) + 1 = 44 by decide,
      val_eq 44 2 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail44 :
    (tailFactor 44 25).coeff 0 = 1 ∧
    (tailFactor 44 25).coeff 1 = 0 ∧
    (tailFactor 44 25).coeff 2 = 19 ∧
    (tailFactor 44 25).coeff 3 = 0 ∧
    (tailFactor 44 25).coeff 4 = 181 ∧
    (tailFactor 44 25).coeff 5 = 0 ∧
    (tailFactor 44 25).coeff 6 = 1159 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail43
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump43_low
  norm_num [tailFactor_top_step 43 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump44_low :
    (jump 44).coeff 0 = 1 ∧
    (jump 44).coeff 1 = 0 ∧
    (jump 44).coeff 2 = 1 ∧
    (jump 44).coeff 3 = 0 ∧
    (jump 44).coeff 4 = 0 ∧
    (jump 44).coeff 5 = 0 ∧
    (jump 44).coeff 6 = 0 := by
  have hL : jumpLength 44 = 2 := by
    unfold jumpLength
    rw [show (44 : ℕ) + 1 = 45 by decide,
      val_eq 45 0 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail45 :
    (tailFactor 45 25).coeff 0 = 1 ∧
    (tailFactor 45 25).coeff 1 = 0 ∧
    (tailFactor 45 25).coeff 2 = 20 ∧
    (tailFactor 45 25).coeff 3 = 0 ∧
    (tailFactor 45 25).coeff 4 = 200 ∧
    (tailFactor 45 25).coeff 5 = 0 ∧
    (tailFactor 45 25).coeff 6 = 1340 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail44
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump44_low
  norm_num [tailFactor_top_step 44 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump45_low :
    (jump 45).coeff 0 = 1 ∧
    (jump 45).coeff 1 = 0 ∧
    (jump 45).coeff 2 = 1 ∧
    (jump 45).coeff 3 = 0 ∧
    (jump 45).coeff 4 = 1 ∧
    (jump 45).coeff 5 = 0 ∧
    (jump 45).coeff 6 = 1 := by
  have hL : jumpLength 45 = 4 := by
    unfold jumpLength
    rw [show (45 : ℕ) + 1 = 46 by decide,
      val_eq 46 1 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail46 :
    (tailFactor 46 25).coeff 0 = 1 ∧
    (tailFactor 46 25).coeff 1 = 0 ∧
    (tailFactor 46 25).coeff 2 = 21 ∧
    (tailFactor 46 25).coeff 3 = 0 ∧
    (tailFactor 46 25).coeff 4 = 221 ∧
    (tailFactor 46 25).coeff 5 = 0 ∧
    (tailFactor 46 25).coeff 6 = 1561 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail45
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump45_low
  norm_num [tailFactor_top_step 45 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump46_low :
    (jump 46).coeff 0 = 1 ∧
    (jump 46).coeff 1 = 0 ∧
    (jump 46).coeff 2 = 1 ∧
    (jump 46).coeff 3 = 0 ∧
    (jump 46).coeff 4 = 0 ∧
    (jump 46).coeff 5 = 0 ∧
    (jump 46).coeff 6 = 0 := by
  have hL : jumpLength 46 = 2 := by
    unfold jumpLength
    rw [show (46 : ℕ) + 1 = 47 by decide,
      val_eq 47 0 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail47 :
    (tailFactor 47 25).coeff 0 = 1 ∧
    (tailFactor 47 25).coeff 1 = 0 ∧
    (tailFactor 47 25).coeff 2 = 22 ∧
    (tailFactor 47 25).coeff 3 = 0 ∧
    (tailFactor 47 25).coeff 4 = 242 ∧
    (tailFactor 47 25).coeff 5 = 0 ∧
    (tailFactor 47 25).coeff 6 = 1782 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail46
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump46_low
  norm_num [tailFactor_top_step 46 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump47_low :
    (jump 47).coeff 0 = 1 ∧
    (jump 47).coeff 1 = 0 ∧
    (jump 47).coeff 2 = 1 ∧
    (jump 47).coeff 3 = 0 ∧
    (jump 47).coeff 4 = 1 ∧
    (jump 47).coeff 5 = 0 ∧
    (jump 47).coeff 6 = 1 := by
  have hL : jumpLength 47 = 32 := by
    unfold jumpLength
    rw [show (47 : ℕ) + 1 = 48 by decide,
      val_eq 48 4 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail48 :
    (tailFactor 48 25).coeff 0 = 1 ∧
    (tailFactor 48 25).coeff 1 = 0 ∧
    (tailFactor 48 25).coeff 2 = 23 ∧
    (tailFactor 48 25).coeff 3 = 0 ∧
    (tailFactor 48 25).coeff 4 = 265 ∧
    (tailFactor 48 25).coeff 5 = 0 ∧
    (tailFactor 48 25).coeff 6 = 2047 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail47
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump47_low
  norm_num [tailFactor_top_step 47 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump48_low :
    (jump 48).coeff 0 = 1 ∧
    (jump 48).coeff 1 = 0 ∧
    (jump 48).coeff 2 = 1 ∧
    (jump 48).coeff 3 = 0 ∧
    (jump 48).coeff 4 = 0 ∧
    (jump 48).coeff 5 = 0 ∧
    (jump 48).coeff 6 = 0 := by
  have hL : jumpLength 48 = 2 := by
    unfold jumpLength
    rw [show (48 : ℕ) + 1 = 49 by decide,
      val_eq 49 0 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail49 :
    (tailFactor 49 25).coeff 0 = 1 ∧
    (tailFactor 49 25).coeff 1 = 0 ∧
    (tailFactor 49 25).coeff 2 = 24 ∧
    (tailFactor 49 25).coeff 3 = 0 ∧
    (tailFactor 49 25).coeff 4 = 288 ∧
    (tailFactor 49 25).coeff 5 = 0 ∧
    (tailFactor 49 25).coeff 6 = 2312 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail48
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump48_low
  norm_num [tailFactor_top_step 48 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem jump49_low :
    (jump 49).coeff 0 = 1 ∧
    (jump 49).coeff 1 = 0 ∧
    (jump 49).coeff 2 = 1 ∧
    (jump 49).coeff 3 = 0 ∧
    (jump 49).coeff 4 = 1 ∧
    (jump 49).coeff 5 = 0 ∧
    (jump 49).coeff 6 = 1 := by
  have hL : jumpLength 49 = 4 := by
    unfold jumpLength
    rw [show (49 : ℕ) + 1 = 50 by decide,
      val_eq 50 1 (by decide) (by decide) (by decide)]
    decide
  norm_num [jump_geometric, hL, finsetSum_coeff, Finset.sum_range_succ, coeff_X_pow, coeff_one]

private theorem tail50 :
    (tailFactor 50 25).coeff 0 = 1 ∧
    (tailFactor 50 25).coeff 1 = 0 ∧
    (tailFactor 50 25).coeff 2 = 25 ∧
    (tailFactor 50 25).coeff 3 = 0 ∧
    (tailFactor 50 25).coeff 4 = 313 ∧
    (tailFactor 50 25).coeff 5 = 0 ∧
    (tailFactor 50 25).coeff 6 = 2625 := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := tail49
  obtain ⟨b0,b1,b2,b3,b4,b5,b6⟩ := jump49_low
  norm_num [tailFactor_top_step 49 25 (by decide), coeff_mul,
    Nat.antidiagonal_succ, a0,a1,a2,a3,a4,a5,a6,b0,b1,b2,b3,b4,b5,b6]

private theorem block25 :
    (sourceBlock 50 25).coeff 4 = 26645122 ∧
    (sourceBlock 50 25).coeff 5 = 282076340 ∧
    (sourceBlock 50 25).coeff 6 = 2524774806 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := tail50
  have h25 : numB 25 = numB 24 := numB_odd 12
  unfold sourceBlock
  rw [h25, ← Bases.numerator024]
  norm_num [coeff_mul, Nat.antidiagonal_succ, h0,h1,h2,h3,h4,h5,h6,
    comp_square_coeff, coeff_one_add_X_pow, listPoly_coeff, Bases.p024]
  decide +kernel

private theorem block50 :
    (sourceBlock 50 50).coeff 4 = 3232483744 ∧
    (sourceBlock 50 50).coeff 5 = 64131088720 ∧
    (sourceBlock 50 50).coeff 6 = 1058698267758 := by
  unfold sourceBlock
  rw [tailFactor_self, one_mul, ← Bases.numerator050]
  norm_num [coeff_mul, Nat.antidiagonal_succ, comp_square_coeff,
    coeff_one_add_X_pow, listPoly_coeff, Bases.p050]
  decide +kernel

/-- The two genuine upper blocks are both strictly LC at this triple,
but their ordinary mixed LC defect is negative. No claim is made that
this is a counterexample to the sum or to RevisedConjecture7. -/
theorem ordinary_mixed_lc_counterexample :
    let A := sourceBlock 50 25
    let B := sourceBlock 50 50
    A.coeff 4 * A.coeff 6 < A.coeff 5 ^ 2 ∧
    B.coeff 4 * B.coeff 6 < B.coeff 5 ^ 2 ∧
    2 * A.coeff 5 * B.coeff 5 < A.coeff 4 * B.coeff 6 + B.coeff 4 * A.coeff 6 := by
  dsimp only
  obtain ⟨a4,a5,a6⟩ := block25
  obtain ⟨b4,b5,b6⟩ := block50
  norm_num [a4,a5,a6,b4,b5,b6]

#print axioms ordinary_mixed_lc_counterexample
end Swarm.BBFM7.MiddleBlockMixedLC
