import Swarm.Contributions.BBFM7LiteralCheckpointState256

namespace Swarm.BBFM7.LazyCarry.LiteralCheckpoint
set_option maxHeartbeats 0
set_option exponentiation.threshold 3000

/-- Same first failing range and parameters as the original accept256.
Every segment is closed, with its complete starting state reachable by
the preceding checked transitions. -/
theorem accept256 : rangeCertificate 128 256 1024 2306 9=true := by
  have h136 := segAccept136
  have h144 := join_range_checked 128 136 144 1024 2306 9
    (by decide) (by decide) h136 segAccept144
  have h152 := join_range_checked 128 144 152 1024 2306 9
    (by decide) (by decide) h144 segAccept152
  have h160 := join_range_checked 128 152 160 1024 2306 9
    (by decide) (by decide) h152 segAccept160
  have h168 := join_range_checked 128 160 168 1024 2306 9
    (by decide) (by decide) h160 segAccept168
  have h176 := join_range_checked 128 168 176 1024 2306 9
    (by decide) (by decide) h168 segAccept176
  have h184 := join_range_checked 128 176 184 1024 2306 9
    (by decide) (by decide) h176 segAccept184
  have h192 := join_range_checked 128 184 192 1024 2306 9
    (by decide) (by decide) h184 segAccept192
  have h200 := join_range_checked 128 192 200 1024 2306 9
    (by decide) (by decide) h192 segAccept200
  have h208 := join_range_checked 128 200 208 1024 2306 9
    (by decide) (by decide) h200 segAccept208
  have h216 := join_range_checked 128 208 216 1024 2306 9
    (by decide) (by decide) h208 segAccept216
  have h224 := join_range_checked 128 216 224 1024 2306 9
    (by decide) (by decide) h216 segAccept224
  have h232 := join_range_checked 128 224 232 1024 2306 9
    (by decide) (by decide) h224 segAccept232
  have h240 := join_range_checked 128 232 240 1024 2306 9
    (by decide) (by decide) h232 segAccept240
  have h248 := join_range_checked 128 240 248 1024 2306 9
    (by decide) (by decide) h240 segAccept248
  have h256 := join_range_checked 128 248 256 1024 2306 9
    (by decide) (by decide) h248 segAccept256
  exact h256

end Swarm.BBFM7.LazyCarry.LiteralCheckpoint

namespace Swarm.BBFM7.LazyCarry

theorem source_through513 (n k : ℕ) (hn : 6≤n) (hhi : n≤513) (hk : 1≤k) :
    (numB n).coeff (k-1)*(numB n).coeff (k+1)≤
      ((numB n).coeff k)^2 := by
  by_cases hs : n≤257
  · exact source_through257 n k hn hs hk
  · rw [BinaryCertificate.numB_reduce_half n]
    exact rangeCertificate_sound 128 256 1024 2306 9 (by decide)
      LiteralCheckpoint.accept256 (n/2) k (by omega) (by omega) (by omega) hk

end Swarm.BBFM7.LazyCarry

#print axioms Swarm.BBFM7.LazyCarry.LiteralCheckpoint.accept256
#print axioms Swarm.BBFM7.LazyCarry.source_through513
