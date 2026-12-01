import Swarm.Contributions.BBFM7LiteralCheckpoint

namespace Swarm.BBFM7.LazyCarry.LiteralCheckpoint

def radix : ℕ := 2^1024
def modulus : ℕ := radix^2306

def fixed (r : ℕ) : ℕ := factor r radix % modulus

/-- The root is a direct numeral, rather than a repacked word. A child
uses its small unweighted source core, spread only at the necessary
dyadic stride, and the original fixed smoothing factor. -/
def childWord (r q w h x : ℕ) : ℕ :=
  (modPow (fixed r) modulus 9 q *
    spread w (1024*2^(r+1)) h x)%modulus

def mass0 : Stream := Stream.start 1 0 9
def value0 : Stream := Stream.start radix modulus 9

theorem massPrefix0 : advance 1 0 0 0 (Stream.start 1 0 9)=mass0 := rfl
theorem valuePrefix0 : advance radix modulus 0 0 (Stream.start radix modulus 9)=value0 := rfl

end Swarm.BBFM7.LazyCarry.LiteralCheckpoint
