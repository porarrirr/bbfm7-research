# Exact finite replay beyond m = 256

This extends #575 at `4250cf4cff8c09e99fa6a4bb975e67b39a162a74` for
#166. The full-row windows use `BitReplay.rangeBits_eq` and
`rangeCertificate_sound` to reach the protected `numB` coefficients.
Each window starts from the original recurrence state and carries the
mass guard and both halo digits through the existing checker.

`window272` checks `257 ≤ m ≤ 272` with `rangeBits 256 272 1088 2386 9`.
With Lean and Mathlib 4.36.0, the serial Lake build spent 20 s compiling
that module. The timed command, including cached build setup, took
27.45 s wall time and reported maximum RSS 4,045,275,136 bytes (3.77 GiB)
on macOS arm64. The repository's Lean process limit was `-M6144`.

`source_interval_of_window` uses `BinaryCertificate.numB_reduce_half`
to transport each checked even row to its odd successor. In particular,
`source_between514_545` covers all `514 ≤ n ≤ 545` and `1 ≤ k`.
The independent `leanchecker` replay of `window272` took 18.03 s wall
and reported maximum RSS 4,239,589,376 bytes (3.95 GiB). Replay of the
source bridge passed, and the axioms printed for `source_through545`
were `propext`, `Classical.choice`, and `Quot.sound`.

The remaining ordinary-kernel windows have widths 16 through `m = 384`,
then widths 8 through `m = 504`, and width 7 for the final window. A
serial build with the `m = 272` window cached took 741.72 s wall and
reported maximum RSS 4,999,397,376 bytes (4.66 GiB). The composed theorem
`source_through1023` covers every `6 ≤ n ≤ 1023` and every `1 ≤ k`, with
the same three axioms.

## Strict cutoff replay from m = 512

The cutoff replay checks centers `1 ≤ k < finiteCut m`. It tests
`finiteCut m - 1` centers, requires `finiteCut m + 1` digits when the
cutoff is positive, and retains both halos at every tree split. The mass
and value stream invariants link the three tested digits to the protected
source coefficients. The cutoff is used only from `m = 512` onward.

`BitReplay.finiteCut` spells out the executable expression from #439.
A Lean 4.36.0 check importing the replay and the #574 version of
`BBFM7TerminalCutAudit` accepted the following equality.

```lean
example : Swarm.BBFM7.LazyCarry.BitReplay.finiteCut =
    Swarm.BBFM7.TerminalCutAudit.finiteCut := rfl
```

The first cutoff module, `cutWindow527`, checks `512 ≤ m ≤ 527` at radix
exponent 2108 and capacity 1346. Lake compiled the window in 16 s. Its
timed serial command also built the soundness module and took 54.01 s
wall with maximum RSS 4,268,097,536 bytes (3.98 GiB).

The contiguous cutoff windows reach `m = 755`. A 16-row window ending at
735 exceeded the kernel memory limit. Two 8-row windows covered the same
rows. The next 8-row window, ending at 743, also reached the limit.
Four-row windows extended the range through 755. A 4-row attempt ending
at 759 and a 2-row attempt ending at 757 reached the limit.

The single-row expression `rangeBelow finiteCut 755 756 3018 2296 10`
also exceeded the kernel memory limit under `-M6144`. A standalone
`decide +kernel` probe replacing `finiteCut` by `fun _ => 2` at the
same radix and capacity still exceeded the limit. That probe exercises
the same recurrence state and checks only the first coefficient triple.
It took 13.55 s wall with maximum RSS 6,449,659,904 bytes (6.01 GiB).

`source_finite_cut_through755` provides the source inequality at every
`m = 3..511` and `k ≥ 1`, and at `m = 512..755` and
`1 ≤ k < finiteCut m`. The remaining reduced finite interval begins at
`m = 756` and ends at `m = 2047`.
