import Swarm.Contributions.BBFM7LiteralCheckpoint

namespace Swarm.BBFM7.LazyCarry.LiteralCheckpoint

abbrev radix : ℕ := radixAt 1024
abbrev modulus : ℕ := modulusAt 1024 2306

def fixed (r : ℕ) : ℕ := factor r radix % modulus

/-- The root is a direct numeral, rather than a repacked word. A child
uses its small unweighted source core, spread only at the necessary
dyadic stride, and the original fixed smoothing factor. -/
def childWord (r q w h x : ℕ) : ℕ :=
  RollingBits.clip (1024*2306) (modPowBits (1024*2306) (fixed r) 9 q *
    spread w (1024*2^(r+1)) h x)

def mass0 : Stream := Stream.start 1 0 9
def value0 : Stream := Stream.start radix modulus 9

theorem massPrefix0 : advance 1 0 0 0 (Stream.start 1 0 9)=mass0 := rfl
theorem valuePrefix0 : advance radix modulus 0 0 (Stream.start radix modulus 9)=value0 := rfl

end Swarm.BBFM7.LazyCarry.LiteralCheckpoint
