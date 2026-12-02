import Swarm.Contributions.BBFM7LazyCarryRollingData5

namespace Swarm.BBFM7.LazyCarry.RollingBits

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- The two concrete bridge applications use radix^1058.
set_option exponentiation.threshold 2048

def radix : ℕ := 2^544
def modulus : ℕ := radix^1058

def mass128 : Stream := advance 1 0 128 0 (Stream.start 1 0 8)
def value128 : Stream := advance radix modulus 128 0 (Stream.start radix modulus 8)

def mass132 : Stream := ⟨0x5fe73db8c2f572a424391a879ab5f09b761788dad4a9476a3997b085969adee24dc00000000000000000000000000000000000000000000000000000000000000000,
  [⟨0x51e813c31803e7ca797b085969adee24dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x4⟩,
   ⟨0x40be03b366b7b89370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x40⟩,
   ⟨0x2a3d3126e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x4000⟩,
   ⟨0x9b9b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x40000000⟩,
   ⟨0x8b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x4000000000000000⟩,
   ⟨0x78000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x40000000000000000000000000000000⟩,
   ⟨0x60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x4000000000000000000000000000000000000000000000000000000000000000⟩,
   ⟨0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩]⟩
def value132 : Stream := ⟨root132, [⟨word132_0,fixed_0⟩, ⟨word132_1,fixed_1⟩, ⟨word132_2,fixed_2⟩, ⟨word132_3,fixed_3⟩, ⟨word132_4,fixed_4⟩, ⟨word132_5,fixed_5⟩, ⟨word132_6,fixed_6⟩, ⟨word132_7,fixed_7⟩]⟩

theorem mass128_length : mass128.cache.length=8 := by
  simp [mass128, advance_length, Stream.start, initial_length]

theorem value128_length : value128.cache.length=8 := by
  simp [value128, advance_length, Stream.start, initial_length]

theorem mass128_rep : mass128.Rep 1 0 128 := by
  unfold mass128
  have hc : 0+128<2^(Stream.start 1 0 8).cache.length := by
    rw [show (Stream.start 1 0 8).cache.length=8 by
      simp [Stream.start,initial_length]]
    decide
  simpa only [Nat.zero_add] using
    advance_rep 1 0 128 0 (Stream.start 1 0 8) (Stream.start_rep 1 0 8) hc

theorem value128_rep : value128.Rep radix modulus 128 := by
  unfold value128
  have hc : 0+128<2^(Stream.start radix modulus 8).cache.length := by
    rw [show (Stream.start radix modulus 8).cache.length=8 by
      simp [Stream.start,initial_length]]
    decide
  simpa only [Nat.zero_add] using
    advance_rep radix modulus 128 0 (Stream.start radix modulus 8)
      (Stream.start_rep radix modulus 8) hc

/-- The only regenerated prefix in this pilot is the bootstrap at m=128.
The decision validates the entire state at 132 and all four row checks. -/
theorem run128 : run 544 1058 4 128 mass128 value128 =
    (mass132,value132,true) := by
  decide +kernel

theorem mass132_rep : mass132.Rep 1 0 132 := by
  have h := (checked_transition 544 1058 4 128 mass128 value128 mass132 value132 run128).1
  rw [← h]
  exact advance_rep 1 0 4 128 mass128 mass128_rep
    (by rw [mass128_length]; decide)

theorem value132_rep : value132.Rep radix modulus 132 := by
  have h : advance radix modulus 4 128 value128 = value132 :=
    (checked_transition 544 1058 4 128 mass128 value128 mass132 value132 run128).2.1
  rw [← h]
  exact advance_rep radix modulus 4 128 value128 value128_rep
    (by rw [value128_length]; decide)

/-- Starts from the checked literal state, not from advance at row zero. -/
theorem run132 : (run 544 1058 4 132 mass132 value132).2.2 = true := by
  decide +kernel

theorem even_through136 (m k : ℕ) (hm : 3≤m) (hhi : m≤136) (hk : 1≤k) :
    (numB (2*m)).coeff (k-1)*(numB (2*m)).coeff (k+1)≤
      ((numB (2*m)).coeff k)^2 := by
  by_cases h128 : m≤128
  · exact rangeCertificate_sound 0 128 512 1026 8 (by decide) accept128
      m k hm (by omega) h128 hk
  by_cases h132 : m≤132
  · exact window_sound 544 1058 4 128 mass128 value128 mass128_rep value128_rep
      (by rw [mass128_length]; decide) (by rw [value128_length]; decide)
      (by rw [run128]) m k hm (by omega) h132 hk
  · have hml : mass132.cache.length=8 := rfl
    have hvl : value132.cache.length=8 := rfl
    exact window_sound 544 1058 4 132 mass132 value132 mass132_rep value132_rep
      (by rw [hml]; decide) (by rw [hvl]; decide)
      run132 m k hm (by omega) hhi hk

theorem source_through273 (n k : ℕ) (hn : 6≤n) (hhi : n≤273) (hk : 1≤k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1)≤
      ((numB n).coeff k)^2 := by
  rw [BinaryCertificate.numB_reduce_half n]
  exact even_through136 (n/2) k (by omega) (by omega) hk

end Swarm.BBFM7.LazyCarry.RollingBits

#print axioms Swarm.BBFM7.LazyCarry.RollingBits.source_through273
