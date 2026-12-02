import BBFM.Binary.Results
import Mathlib.Tactic

/-! The actual partition-count premise in the positive-core route,
with a compact certificate using only monotonicity and the protected
binary partition recurrence. No externally evaluated b-value is assumed. -/

open BinaryResearch

namespace Swarm.BBFM7.CompactCountAbsorption

private lemma count_block (a d : ℕ) :
    b (2*a) + (d : ℤ)*b a ≤ b (2*(a+d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2*(a+(d+1)) = 2*(a+d)+2 by omega, b_even, Nat.cast_succ,
      add_mul, one_mul]
    have h := b_mono (show a ≤ a+d+1 by omega)
    linarith only [ih, h]

set_option maxHeartbeats 0 in
/-- Lower bounds for two selected base rows, not exact partition counts.
The intermediate inequalities are a monotonic block-sum certificate. -/
theorem compact_bases :
    (2671435043152415415 : ℤ) ≤ b 16384 ∧ (119278488093313514167 : ℤ) ≤ b 24576 := by
  have h0 : (1 : ℤ) ≤ b 0 := by rw [b_zero]
  have s2 : b 0 + (1 : ℤ) * b 0 ≤ b 2 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (0 : ℕ) = 0 by decide,
      show 2 * (0 + 1 : ℕ) = 2 by decide] using count_block 0 1
  have h2 : (2 : ℤ) ≤ b 2 := by
    linarith only [s2, h0]
  have s4 : b 2 + (1 : ℤ) * b 1 ≤ b 4 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (1 : ℕ) = 2 by decide,
      show 2 * (1 + 1 : ℕ) = 4 by decide] using count_block 1 1
  have t4 : b 0 ≤ b 1 := b_mono (by decide)
  have h4 : (3 : ℤ) ≤ b 4 := by
    linarith only [s4, h2, h0, t4]
  have s6 : b 4 + (1 : ℤ) * b 2 ≤ b 6 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (2 : ℕ) = 4 by decide,
      show 2 * (2 + 1 : ℕ) = 6 by decide] using count_block 2 1
  have h6 : (5 : ℤ) ≤ b 6 := by
    linarith only [s6, h4, h2]
  have s8 : b 6 + (1 : ℤ) * b 3 ≤ b 8 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (3 : ℕ) = 6 by decide,
      show 2 * (3 + 1 : ℕ) = 8 by decide] using count_block 3 1
  have t8 : b 2 ≤ b 3 := b_mono (by decide)
  have h8 : (7 : ℤ) ≤ b 8 := by
    linarith only [s8, h6, h2, t8]
  have s10 : b 8 + (1 : ℤ) * b 4 ≤ b 10 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (4 : ℕ) = 8 by decide,
      show 2 * (4 + 1 : ℕ) = 10 by decide] using count_block 4 1
  have h10 : (10 : ℤ) ≤ b 10 := by
    linarith only [s10, h8, h4]
  have s12 : b 10 + (1 : ℤ) * b 5 ≤ b 12 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (5 : ℕ) = 10 by decide,
      show 2 * (5 + 1 : ℕ) = 12 by decide] using count_block 5 1
  have t12 : b 4 ≤ b 5 := b_mono (by decide)
  have h12 : (13 : ℤ) ≤ b 12 := by
    linarith only [s12, h10, h4, t12]
  have s14 : b 12 + (1 : ℤ) * b 6 ≤ b 14 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (6 : ℕ) = 12 by decide,
      show 2 * (6 + 1 : ℕ) = 14 by decide] using count_block 6 1
  have h14 : (18 : ℤ) ≤ b 14 := by
    linarith only [s14, h12, h6]
  have s16 : b 14 + (1 : ℤ) * b 7 ≤ b 16 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (7 : ℕ) = 14 by decide,
      show 2 * (7 + 1 : ℕ) = 16 by decide] using count_block 7 1
  have t16 : b 6 ≤ b 7 := b_mono (by decide)
  have h16 : (23 : ℤ) ≤ b 16 := by
    linarith only [s16, h14, h6, t16]
  have s18 : b 16 + (1 : ℤ) * b 8 ≤ b 18 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (8 : ℕ) = 16 by decide,
      show 2 * (8 + 1 : ℕ) = 18 by decide] using count_block 8 1
  have h18 : (30 : ℤ) ≤ b 18 := by
    linarith only [s18, h16, h8]
  have s20 : b 18 + (1 : ℤ) * b 9 ≤ b 20 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (9 : ℕ) = 18 by decide,
      show 2 * (9 + 1 : ℕ) = 20 by decide] using count_block 9 1
  have t20 : b 8 ≤ b 9 := b_mono (by decide)
  have h20 : (37 : ℤ) ≤ b 20 := by
    linarith only [s20, h18, h8, t20]
  have s22 : b 20 + (1 : ℤ) * b 10 ≤ b 22 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (10 : ℕ) = 20 by decide,
      show 2 * (10 + 1 : ℕ) = 22 by decide] using count_block 10 1
  have h22 : (47 : ℤ) ≤ b 22 := by
    linarith only [s22, h20, h10]
  have s24 : b 22 + (1 : ℤ) * b 11 ≤ b 24 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (11 : ℕ) = 22 by decide,
      show 2 * (11 + 1 : ℕ) = 24 by decide] using count_block 11 1
  have t24 : b 10 ≤ b 11 := b_mono (by decide)
  have h24 : (57 : ℤ) ≤ b 24 := by
    linarith only [s24, h22, h10, t24]
  have s26 : b 24 + (1 : ℤ) * b 12 ≤ b 26 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (12 : ℕ) = 24 by decide,
      show 2 * (12 + 1 : ℕ) = 26 by decide] using count_block 12 1
  have h26 : (70 : ℤ) ≤ b 26 := by
    linarith only [s26, h24, h12]
  have s28 : b 26 + (1 : ℤ) * b 13 ≤ b 28 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (13 : ℕ) = 26 by decide,
      show 2 * (13 + 1 : ℕ) = 28 by decide] using count_block 13 1
  have t28 : b 12 ≤ b 13 := b_mono (by decide)
  have h28 : (83 : ℤ) ≤ b 28 := by
    linarith only [s28, h26, h12, t28]
  have s30 : b 28 + (1 : ℤ) * b 14 ≤ b 30 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (14 : ℕ) = 28 by decide,
      show 2 * (14 + 1 : ℕ) = 30 by decide] using count_block 14 1
  have h30 : (101 : ℤ) ≤ b 30 := by
    linarith only [s30, h28, h14]
  have s32 : b 30 + (1 : ℤ) * b 15 ≤ b 32 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (15 : ℕ) = 30 by decide,
      show 2 * (15 + 1 : ℕ) = 32 by decide] using count_block 15 1
  have t32 : b 14 ≤ b 15 := b_mono (by decide)
  have h32 : (119 : ℤ) ≤ b 32 := by
    linarith only [s32, h30, h14, t32]
  have s36 : b 32 + (2 : ℤ) * b 16 ≤ b 36 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (16 : ℕ) = 32 by decide,
      show 2 * (16 + 2 : ℕ) = 36 by decide] using count_block 16 2
  have h36 : (165 : ℤ) ≤ b 36 := by
    linarith only [s36, h32, h16]
  have s40 : b 36 + (2 : ℤ) * b 18 ≤ b 40 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (18 : ℕ) = 36 by decide,
      show 2 * (18 + 2 : ℕ) = 40 by decide] using count_block 18 2
  have h40 : (225 : ℤ) ≤ b 40 := by
    linarith only [s40, h36, h18]
  have s44 : b 40 + (2 : ℤ) * b 20 ≤ b 44 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (20 : ℕ) = 40 by decide,
      show 2 * (20 + 2 : ℕ) = 44 by decide] using count_block 20 2
  have h44 : (299 : ℤ) ≤ b 44 := by
    linarith only [s44, h40, h20]
  have s48 : b 44 + (2 : ℤ) * b 22 ≤ b 48 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (22 : ℕ) = 44 by decide,
      show 2 * (22 + 2 : ℕ) = 48 by decide] using count_block 22 2
  have h48 : (393 : ℤ) ≤ b 48 := by
    linarith only [s48, h44, h22]
  have s52 : b 48 + (2 : ℤ) * b 24 ≤ b 52 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (24 : ℕ) = 48 by decide,
      show 2 * (24 + 2 : ℕ) = 52 by decide] using count_block 24 2
  have h52 : (507 : ℤ) ≤ b 52 := by
    linarith only [s52, h48, h24]
  have s56 : b 52 + (2 : ℤ) * b 26 ≤ b 56 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (26 : ℕ) = 52 by decide,
      show 2 * (26 + 2 : ℕ) = 56 by decide] using count_block 26 2
  have h56 : (647 : ℤ) ≤ b 56 := by
    linarith only [s56, h52, h26]
  have s60 : b 56 + (2 : ℤ) * b 28 ≤ b 60 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (28 : ℕ) = 56 by decide,
      show 2 * (28 + 2 : ℕ) = 60 by decide] using count_block 28 2
  have h60 : (813 : ℤ) ≤ b 60 := by
    linarith only [s60, h56, h28]
  have s64 : b 60 + (2 : ℤ) * b 30 ≤ b 64 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (30 : ℕ) = 60 by decide,
      show 2 * (30 + 2 : ℕ) = 64 by decide] using count_block 30 2
  have h64 : (1015 : ℤ) ≤ b 64 := by
    linarith only [s64, h60, h30]
  have s72 : b 64 + (4 : ℤ) * b 32 ≤ b 72 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (32 : ℕ) = 64 by decide,
      show 2 * (32 + 4 : ℕ) = 72 by decide] using count_block 32 4
  have h72 : (1491 : ℤ) ≤ b 72 := by
    linarith only [s72, h64, h32]
  have s80 : b 72 + (4 : ℤ) * b 36 ≤ b 80 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (36 : ℕ) = 72 by decide,
      show 2 * (36 + 4 : ℕ) = 80 by decide] using count_block 36 4
  have h80 : (2151 : ℤ) ≤ b 80 := by
    linarith only [s80, h72, h36]
  have s88 : b 80 + (4 : ℤ) * b 40 ≤ b 88 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (40 : ℕ) = 80 by decide,
      show 2 * (40 + 4 : ℕ) = 88 by decide] using count_block 40 4
  have h88 : (3051 : ℤ) ≤ b 88 := by
    linarith only [s88, h80, h40]
  have s96 : b 88 + (4 : ℤ) * b 44 ≤ b 96 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (44 : ℕ) = 88 by decide,
      show 2 * (44 + 4 : ℕ) = 96 by decide] using count_block 44 4
  have h96 : (4247 : ℤ) ≤ b 96 := by
    linarith only [s96, h88, h44]
  have s104 : b 96 + (4 : ℤ) * b 48 ≤ b 104 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (48 : ℕ) = 96 by decide,
      show 2 * (48 + 4 : ℕ) = 104 by decide] using count_block 48 4
  have h104 : (5819 : ℤ) ≤ b 104 := by
    linarith only [s104, h96, h48]
  have s112 : b 104 + (4 : ℤ) * b 52 ≤ b 112 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (52 : ℕ) = 104 by decide,
      show 2 * (52 + 4 : ℕ) = 112 by decide] using count_block 52 4
  have h112 : (7847 : ℤ) ≤ b 112 := by
    linarith only [s112, h104, h52]
  have s120 : b 112 + (4 : ℤ) * b 56 ≤ b 120 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (56 : ℕ) = 112 by decide,
      show 2 * (56 + 4 : ℕ) = 120 by decide] using count_block 56 4
  have h120 : (10435 : ℤ) ≤ b 120 := by
    linarith only [s120, h112, h56]
  have s128 : b 120 + (4 : ℤ) * b 60 ≤ b 128 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (60 : ℕ) = 120 by decide,
      show 2 * (60 + 4 : ℕ) = 128 by decide] using count_block 60 4
  have h128 : (13687 : ℤ) ≤ b 128 := by
    linarith only [s128, h120, h60]
  have s144 : b 128 + (8 : ℤ) * b 64 ≤ b 144 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (64 : ℕ) = 128 by decide,
      show 2 * (64 + 8 : ℕ) = 144 by decide] using count_block 64 8
  have h144 : (21807 : ℤ) ≤ b 144 := by
    linarith only [s144, h128, h64]
  have s160 : b 144 + (8 : ℤ) * b 72 ≤ b 160 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (72 : ℕ) = 144 by decide,
      show 2 * (72 + 8 : ℕ) = 160 by decide] using count_block 72 8
  have h160 : (33735 : ℤ) ≤ b 160 := by
    linarith only [s160, h144, h72]
  have s176 : b 160 + (8 : ℤ) * b 80 ≤ b 176 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (80 : ℕ) = 160 by decide,
      show 2 * (80 + 8 : ℕ) = 176 by decide] using count_block 80 8
  have h176 : (50943 : ℤ) ≤ b 176 := by
    linarith only [s176, h160, h80]
  have s192 : b 176 + (8 : ℤ) * b 88 ≤ b 192 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (88 : ℕ) = 176 by decide,
      show 2 * (88 + 8 : ℕ) = 192 by decide] using count_block 88 8
  have h192 : (75351 : ℤ) ≤ b 192 := by
    linarith only [s192, h176, h88]
  have s208 : b 192 + (8 : ℤ) * b 96 ≤ b 208 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (96 : ℕ) = 192 by decide,
      show 2 * (96 + 8 : ℕ) = 208 by decide] using count_block 96 8
  have h208 : (109327 : ℤ) ≤ b 208 := by
    linarith only [s208, h192, h96]
  have s224 : b 208 + (8 : ℤ) * b 104 ≤ b 224 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (104 : ℕ) = 208 by decide,
      show 2 * (104 + 8 : ℕ) = 224 by decide] using count_block 104 8
  have h224 : (155879 : ℤ) ≤ b 224 := by
    linarith only [s224, h208, h104]
  have s240 : b 224 + (8 : ℤ) * b 112 ≤ b 240 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (112 : ℕ) = 224 by decide,
      show 2 * (112 + 8 : ℕ) = 240 by decide] using count_block 112 8
  have h240 : (218655 : ℤ) ≤ b 240 := by
    linarith only [s240, h224, h112]
  have s256 : b 240 + (8 : ℤ) * b 120 ≤ b 256 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (120 : ℕ) = 240 by decide,
      show 2 * (120 + 8 : ℕ) = 256 by decide] using count_block 120 8
  have h256 : (302135 : ℤ) ≤ b 256 := by
    linarith only [s256, h240, h120]
  have s288 : b 256 + (16 : ℤ) * b 128 ≤ b 288 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (128 : ℕ) = 256 by decide,
      show 2 * (128 + 16 : ℕ) = 288 by decide] using count_block 128 16
  have h288 : (521127 : ℤ) ≤ b 288 := by
    linarith only [s288, h256, h128]
  have s320 : b 288 + (16 : ℤ) * b 144 ≤ b 320 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (144 : ℕ) = 288 by decide,
      show 2 * (144 + 16 : ℕ) = 320 by decide] using count_block 144 16
  have h320 : (870039 : ℤ) ≤ b 320 := by
    linarith only [s320, h288, h144]
  have s352 : b 320 + (16 : ℤ) * b 160 ≤ b 352 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (160 : ℕ) = 320 by decide,
      show 2 * (160 + 16 : ℕ) = 352 by decide] using count_block 160 16
  have h352 : (1409799 : ℤ) ≤ b 352 := by
    linarith only [s352, h320, h160]
  have s384 : b 352 + (16 : ℤ) * b 176 ≤ b 384 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (176 : ℕ) = 352 by decide,
      show 2 * (176 + 16 : ℕ) = 384 by decide] using count_block 176 16
  have h384 : (2224887 : ℤ) ≤ b 384 := by
    linarith only [s384, h352, h176]
  have s416 : b 384 + (16 : ℤ) * b 192 ≤ b 416 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (192 : ℕ) = 384 by decide,
      show 2 * (192 + 16 : ℕ) = 416 by decide] using count_block 192 16
  have h416 : (3430503 : ℤ) ≤ b 416 := by
    linarith only [s416, h384, h192]
  have s448 : b 416 + (16 : ℤ) * b 208 ≤ b 448 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (208 : ℕ) = 416 by decide,
      show 2 * (208 + 16 : ℕ) = 448 by decide] using count_block 208 16
  have h448 : (5179735 : ℤ) ≤ b 448 := by
    linarith only [s448, h416, h208]
  have s480 : b 448 + (16 : ℤ) * b 224 ≤ b 480 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (224 : ℕ) = 448 by decide,
      show 2 * (224 + 16 : ℕ) = 480 by decide] using count_block 224 16
  have h480 : (7673799 : ℤ) ≤ b 480 := by
    linarith only [s480, h448, h224]
  have s512 : b 480 + (16 : ℤ) * b 240 ≤ b 512 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (240 : ℕ) = 480 by decide,
      show 2 * (240 + 16 : ℕ) = 512 by decide] using count_block 240 16
  have h512 : (11172279 : ℤ) ≤ b 512 := by
    linarith only [s512, h480, h240]
  have s576 : b 512 + (32 : ℤ) * b 256 ≤ b 576 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (256 : ℕ) = 512 by decide,
      show 2 * (256 + 32 : ℕ) = 576 by decide] using count_block 256 32
  have h576 : (20840599 : ℤ) ≤ b 576 := by
    linarith only [s576, h512, h256]
  have s640 : b 576 + (32 : ℤ) * b 288 ≤ b 640 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (288 : ℕ) = 576 by decide,
      show 2 * (288 + 32 : ℕ) = 640 by decide] using count_block 288 32
  have h640 : (37516663 : ℤ) ≤ b 640 := by
    linarith only [s640, h576, h288]
  have s704 : b 640 + (32 : ℤ) * b 320 ≤ b 704 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (320 : ℕ) = 640 by decide,
      show 2 * (320 + 32 : ℕ) = 704 by decide] using count_block 320 32
  have h704 : (65357911 : ℤ) ≤ b 704 := by
    linarith only [s704, h640, h320]
  have s768 : b 704 + (32 : ℤ) * b 352 ≤ b 768 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (352 : ℕ) = 704 by decide,
      show 2 * (352 + 32 : ℕ) = 768 by decide] using count_block 352 32
  have h768 : (110471479 : ℤ) ≤ b 768 := by
    linarith only [s768, h704, h352]
  have s832 : b 768 + (32 : ℤ) * b 384 ≤ b 832 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (384 : ℕ) = 768 by decide,
      show 2 * (384 + 32 : ℕ) = 832 by decide] using count_block 384 32
  have h832 : (181667863 : ℤ) ≤ b 832 := by
    linarith only [s832, h768, h384]
  have s896 : b 832 + (32 : ℤ) * b 416 ≤ b 896 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (416 : ℕ) = 832 by decide,
      show 2 * (416 + 32 : ℕ) = 896 by decide] using count_block 416 32
  have h896 : (291443959 : ℤ) ≤ b 896 := by
    linarith only [s896, h832, h416]
  have s960 : b 896 + (32 : ℤ) * b 448 ≤ b 960 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (448 : ℕ) = 896 by decide,
      show 2 * (448 + 32 : ℕ) = 960 by decide] using count_block 448 32
  have h960 : (457195479 : ℤ) ≤ b 960 := by
    linarith only [s960, h896, h448]
  have s1024 : b 960 + (32 : ℤ) * b 480 ≤ b 1024 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (480 : ℕ) = 960 by decide,
      show 2 * (480 + 32 : ℕ) = 1024 by decide] using count_block 480 32
  have h1024 : (702757047 : ℤ) ≤ b 1024 := by
    linarith only [s1024, h960, h480]
  have s1152 : b 1024 + (64 : ℤ) * b 512 ≤ b 1152 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (512 : ℕ) = 1024 by decide,
      show 2 * (512 + 64 : ℕ) = 1152 by decide] using count_block 512 64
  have h1152 : (1417782903 : ℤ) ≤ b 1152 := by
    linarith only [s1152, h1024, h512]
  have s1280 : b 1152 + (64 : ℤ) * b 576 ≤ b 1280 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (576 : ℕ) = 1152 by decide,
      show 2 * (576 + 64 : ℕ) = 1280 by decide] using count_block 576 64
  have h1280 : (2751581239 : ℤ) ≤ b 1280 := by
    linarith only [s1280, h1152, h576]
  have s1408 : b 1280 + (64 : ℤ) * b 640 ≤ b 1408 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (640 : ℕ) = 1280 by decide,
      show 2 * (640 + 64 : ℕ) = 1408 by decide] using count_block 640 64
  have h1408 : (5152647671 : ℤ) ≤ b 1408 := by
    linarith only [s1408, h1280, h640]
  have s1536 : b 1408 + (64 : ℤ) * b 704 ≤ b 1536 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (704 : ℕ) = 1408 by decide,
      show 2 * (704 + 64 : ℕ) = 1536 by decide] using count_block 704 64
  have h1536 : (9335553975 : ℤ) ≤ b 1536 := by
    linarith only [s1536, h1408, h704]
  have s1664 : b 1536 + (64 : ℤ) * b 768 ≤ b 1664 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (768 : ℕ) = 1536 by decide,
      show 2 * (768 + 64 : ℕ) = 1664 by decide] using count_block 768 64
  have h1664 : (16405728631 : ℤ) ≤ b 1664 := by
    linarith only [s1664, h1536, h768]
  have s1792 : b 1664 + (64 : ℤ) * b 832 ≤ b 1792 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (832 : ℕ) = 1664 by decide,
      show 2 * (832 + 64 : ℕ) = 1792 by decide] using count_block 832 64
  have h1792 : (28032471863 : ℤ) ≤ b 1792 := by
    linarith only [s1792, h1664, h832]
  have s1920 : b 1792 + (64 : ℤ) * b 896 ≤ b 1920 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (896 : ℕ) = 1792 by decide,
      show 2 * (896 + 64 : ℕ) = 1920 by decide] using count_block 896 64
  have h1920 : (46684885239 : ℤ) ≤ b 1920 := by
    linarith only [s1920, h1792, h896]
  have s2048 : b 1920 + (64 : ℤ) * b 960 ≤ b 2048 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (960 : ℕ) = 1920 by decide,
      show 2 * (960 + 64 : ℕ) = 2048 by decide] using count_block 960 64
  have h2048 : (75945395895 : ℤ) ≤ b 2048 := by
    linarith only [s2048, h1920, h960]
  have s2304 : b 2048 + (128 : ℤ) * b 1024 ≤ b 2304 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (1024 : ℕ) = 2048 by decide,
      show 2 * (1024 + 128 : ℕ) = 2304 by decide] using count_block 1024 128
  have h2304 : (165898297911 : ℤ) ≤ b 2304 := by
    linarith only [s2304, h2048, h1024]
  have s2560 : b 2304 + (128 : ℤ) * b 1152 ≤ b 2560 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (1152 : ℕ) = 2304 by decide,
      show 2 * (1152 + 128 : ℕ) = 2560 by decide] using count_block 1152 128
  have h2560 : (347374509495 : ℤ) ≤ b 2560 := by
    linarith only [s2560, h2304, h1152]
  have s2816 : b 2560 + (128 : ℤ) * b 1280 ≤ b 2816 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (1280 : ℕ) = 2560 by decide,
      show 2 * (1280 + 128 : ℕ) = 2816 by decide] using count_block 1280 128
  have h2816 : (699576908087 : ℤ) ≤ b 2816 := by
    linarith only [s2816, h2560, h1280]
  have s3072 : b 2816 + (128 : ℤ) * b 1408 ≤ b 3072 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (1408 : ℕ) = 2816 by decide,
      show 2 * (1408 + 128 : ℕ) = 3072 by decide] using count_block 1408 128
  have h3072 : (1359115809975 : ℤ) ≤ b 3072 := by
    linarith only [s3072, h2816, h1408]
  have s3328 : b 3072 + (128 : ℤ) * b 1536 ≤ b 3328 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (1536 : ℕ) = 3072 by decide,
      show 2 * (1536 + 128 : ℕ) = 3328 by decide] using count_block 1536 128
  have h3328 : (2554066718775 : ℤ) ≤ b 3328 := by
    linarith only [s3328, h3072, h1536]
  have s3584 : b 3328 + (128 : ℤ) * b 1664 ≤ b 3584 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (1664 : ℕ) = 3328 by decide,
      show 2 * (1664 + 128 : ℕ) = 3584 by decide] using count_block 1664 128
  have h3584 : (4653999983543 : ℤ) ≤ b 3584 := by
    linarith only [s3584, h3328, h1664]
  have s3840 : b 3584 + (128 : ℤ) * b 1792 ≤ b 3840 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (1792 : ℕ) = 3584 by decide,
      show 2 * (1792 + 128 : ℕ) = 3840 by decide] using count_block 1792 128
  have h3840 : (8242156382007 : ℤ) ≤ b 3840 := by
    linarith only [s3840, h3584, h1792]
  have s4096 : b 3840 + (128 : ℤ) * b 1920 ≤ b 4096 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (1920 : ℕ) = 3840 by decide,
      show 2 * (1920 + 128 : ℕ) = 4096 by decide] using count_block 1920 128
  have h4096 : (14217821692599 : ℤ) ≤ b 4096 := by
    linarith only [s4096, h3840, h1920]
  have s4608 : b 4096 + (256 : ℤ) * b 2048 ≤ b 4608 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (2048 : ℕ) = 4096 by decide,
      show 2 * (2048 + 256 : ℕ) = 4608 by decide] using count_block 2048 256
  have h4608 : (33659843041719 : ℤ) ≤ b 4608 := by
    linarith only [s4608, h4096, h2048]
  have s5120 : b 4608 + (256 : ℤ) * b 2304 ≤ b 5120 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (2304 : ℕ) = 4608 by decide,
      show 2 * (2304 + 256 : ℕ) = 5120 by decide] using count_block 2304 256
  have h5120 : (76129807306935 : ℤ) ≤ b 5120 := by
    linarith only [s5120, h4608, h2304]
  have s5632 : b 5120 + (256 : ℤ) * b 2560 ≤ b 5632 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (2560 : ℕ) = 5120 by decide,
      show 2 * (2560 + 256 : ℕ) = 5632 by decide] using count_block 2560 256
  have h5632 : (165057681737655 : ℤ) ≤ b 5632 := by
    linarith only [s5632, h5120, h2560]
  have s6144 : b 5632 + (256 : ℤ) * b 2816 ≤ b 6144 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (2816 : ℕ) = 5632 by decide,
      show 2 * (2816 + 256 : ℕ) = 6144 by decide] using count_block 2816 256
  have h6144 : (344149370207927 : ℤ) ≤ b 6144 := by
    linarith only [s6144, h5632, h2816]
  have s6656 : b 6144 + (256 : ℤ) * b 3072 ≤ b 6656 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (3072 : ℕ) = 6144 by decide,
      show 2 * (3072 + 256 : ℕ) = 6656 by decide] using count_block 3072 256
  have h6656 : (692083017561527 : ℤ) ≤ b 6656 := by
    linarith only [s6656, h6144, h3072]
  have s7168 : b 6656 + (256 : ℤ) * b 3328 ≤ b 7168 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (3328 : ℕ) = 6656 by decide,
      show 2 * (3328 + 256 : ℕ) = 7168 by decide] using count_block 3328 256
  have h7168 : (1345924097567927 : ℤ) ≤ b 7168 := by
    linarith only [s7168, h6656, h3328]
  have s7680 : b 7168 + (256 : ℤ) * b 3584 ≤ b 7680 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (3584 : ℕ) = 7168 by decide,
      show 2 * (3584 + 256 : ℕ) = 7680 by decide] using count_block 3584 256
  have h7680 : (2537348093354935 : ℤ) ≤ b 7680 := by
    linarith only [s7680, h7168, h3584]
  have s8192 : b 7680 + (256 : ℤ) * b 3840 ≤ b 8192 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (3840 : ℕ) = 7680 by decide,
      show 2 * (3840 + 256 : ℕ) = 8192 by decide] using count_block 3840 256
  have h8192 : (4647340127148727 : ℤ) ≤ b 8192 := by
    linarith only [s8192, h7680, h3840]
  have s9216 : b 8192 + (512 : ℤ) * b 4096 ≤ b 9216 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (4096 : ℕ) = 8192 by decide,
      show 2 * (4096 + 512 : ℕ) = 9216 by decide] using count_block 4096 512
  have h9216 : (11926864833759415 : ℤ) ≤ b 9216 := by
    linarith only [s9216, h8192, h4096]
  have s10240 : b 9216 + (512 : ℤ) * b 4608 ≤ b 10240 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (4608 : ℕ) = 9216 by decide,
      show 2 * (4608 + 512 : ℕ) = 10240 by decide] using count_block 4608 512
  have h10240 : (29160704471119543 : ℤ) ≤ b 10240 := by
    linarith only [s10240, h9216, h4608]
  have s11264 : b 10240 + (512 : ℤ) * b 5120 ≤ b 11264 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (5120 : ℕ) = 10240 by decide,
      show 2 * (5120 + 512 : ℕ) = 11264 by decide] using count_block 5120 512
  have h11264 : (68139165812270263 : ℤ) ≤ b 11264 := by
    linarith only [s11264, h10240, h5120]
  have s12288 : b 11264 + (512 : ℤ) * b 5632 ≤ b 12288 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (5632 : ℕ) = 11264 by decide,
      show 2 * (5632 + 512 : ℕ) = 12288 by decide] using count_block 5632 512
  have h12288 : (152648698861949623 : ℤ) ≤ b 12288 := by
    linarith only [s12288, h11264, h5632]
  have s13312 : b 12288 + (512 : ℤ) * b 6144 ≤ b 13312 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (6144 : ℕ) = 12288 by decide,
      show 2 * (6144 + 512 : ℕ) = 13312 by decide] using count_block 6144 512
  have h13312 : (328853176408408247 : ℤ) ≤ b 13312 := by
    linarith only [s13312, h12288, h6144]
  have s14336 : b 13312 + (512 : ℤ) * b 6656 ≤ b 14336 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (6656 : ℕ) = 13312 by decide,
      show 2 * (6656 + 512 : ℕ) = 14336 by decide] using count_block 6656 512
  have h14336 : (683199681399910071 : ℤ) ≤ b 14336 := by
    linarith only [s14336, h13312, h6656]
  have s15360 : b 14336 + (512 : ℤ) * b 7168 ≤ b 15360 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (7168 : ℕ) = 14336 by decide,
      show 2 * (7168 + 512 : ℕ) = 15360 by decide] using count_block 7168 512
  have h15360 : (1372312819354688695 : ℤ) ≤ b 15360 := by
    linarith only [s15360, h14336, h7168]
  have s16384 : b 15360 + (512 : ℤ) * b 7680 ≤ b 16384 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (7680 : ℕ) = 15360 by decide,
      show 2 * (7680 + 512 : ℕ) = 16384 by decide] using count_block 7680 512
  have h16384 : (2671435043152415415 : ℤ) ≤ b 16384 := by
    linarith only [s16384, h15360, h7680]
  have s18432 : b 16384 + (1024 : ℤ) * b 8192 ≤ b 18432 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (8192 : ℕ) = 16384 by decide,
      show 2 * (8192 + 1024 : ℕ) = 18432 by decide] using count_block 8192 1024
  have h18432 : (7430311333352711863 : ℤ) ≤ b 18432 := by
    linarith only [s18432, h16384, h8192]
  have s20480 : b 18432 + (1024 : ℤ) * b 9216 ≤ b 20480 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (9216 : ℕ) = 18432 by decide,
      show 2 * (9216 + 1024 : ℕ) = 20480 by decide] using count_block 9216 1024
  have h20480 : (19643420923122352823 : ℤ) ≤ b 20480 := by
    linarith only [s20480, h18432, h9216]
  have s22528 : b 20480 + (1024 : ℤ) * b 10240 ≤ b 22528 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (10240 : ℕ) = 20480 by decide,
      show 2 * (10240 + 1024 : ℕ) = 22528 by decide] using count_block 10240 1024
  have h22528 : (49503982301548764855 : ℤ) ≤ b 22528 := by
    linarith only [s22528, h20480, h10240]
  have s24576 : b 22528 + (1024 : ℤ) * b 11264 ≤ b 24576 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, show 2 * (11264 : ℕ) = 22528 by decide,
      show 2 * (11264 + 1024 : ℕ) = 24576 by decide] using count_block 11264 1024
  have h24576 : (119278488093313514167 : ℤ) ≤ b 24576 := by
    linarith only [s24576, h22528, h11264]
  exact ⟨h16384, h24576⟩

private lemma square_bound (a c : ℤ) (ha : 0 ≤ a) (hac : a ≤ c) :
    a^2 ≤ c^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hac) (show 0 ≤ c+a by omega)]

/-- Count absorption for the weakest proposed central margin, for the
whole infinite parameter range. This is independent of all analytic
and finite coefficient log-concavity certificates. -/
theorem count_absorption (m : ℕ) (hm : 8192 ≤ m) :
    (2:ℤ)^34 * (m:ℤ)^2 ≤ b (2*m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hs : m < 12288
    · have hb := compact_bases.1
      have hmono := b_mono (show 16384 ≤ 2*m by omega)
      have hz : (m:ℤ) ≤ 12288 := by omega
      have hsq := square_bound (m:ℤ) 12288 (by positivity) hz
      have hp := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (2:ℤ)^34 by positivity)
      norm_num at hp
      linarith only [hb, hmono, hp]
    · by_cases ht : m < 32768
      · have hb := compact_bases.2
        have hmono := b_mono (show 24576 ≤ 2*m by omega)
        have hz : (m:ℤ) ≤ 32768 := by omega
        have hsq := square_bound (m:ℤ) 32768 (by positivity) hz
        have hp := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (2:ℤ)^34 by positivity)
        norm_num at hp
        linarith only [hb, hmono, hp]
      · let q := m/4
        have hq : 8192 ≤ q := by dsimp [q]; omega
        have hqlt : q < m := by dsimp [q]; omega
        have hIH := ih q hqlt hq
        have hqle : 2*q ≤ m/2 := by dsimp [q]; omega
        have hmono := b_mono hqle
        have hstep := count_block (m/2) (m-m/2)
        rw [show m/2+(m-m/2)=m by omega] at hstep
        have hmult : (25:ℤ)*b (2*q) ≤ ((m-m/2:ℕ):ℤ)*b (m/2) :=
          mul_le_mul (by omega) hmono (b_nonneg _) (by positivity)
        have hcount : (25:ℤ)*b (2*q) ≤ b (2*m) := by
          linarith only [hstep, hmult, b_nonneg (2*(m/2))]
        have hmq : (m:ℤ) ≤ 5*(q:ℤ) := by
          dsimp [q]
          omega
        have hsq := square_bound (m:ℤ) (5*(q:ℤ)) (by positivity) hmq
        have hp := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (2:ℤ)^34 by positivity)
        have hscaled := mul_le_mul_of_nonneg_left hIH (show 0 ≤ (25:ℤ) by norm_num)
        nlinarith only [hp, hscaled, hcount]

theorem literal_count_absorption (m : ℕ) (hm : 8192 ≤ m) :
    8 * ((2:ℤ)^31 * (m:ℤ)^2) ≤ b (2*m) := by
  convert count_absorption m hm using 1
  ring

#print axioms compact_bases
#print axioms literal_count_absorption

end Swarm.BBFM7.CompactCountAbsorption
