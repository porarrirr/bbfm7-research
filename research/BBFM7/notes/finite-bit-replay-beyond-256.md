# Exact finite replay beyond m = 256

This extends #575 at `4250cf4cff8c09e99fa6a4bb975e67b39a162a74` for
#166. The closed windows use `BitReplay.rangeBits_eq` and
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
