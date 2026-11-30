# Exact scan evidence for the two terminal obstructions

Date: 2026-11-30. Branch evidence only; this is computation, not a proof.

After commit `076a1cd` compressed the terminal problem to
`Swarm.BBFM7.VariationSlopeReduction.VariationAndSlopeObstructions`, the two
remaining families were scanned with exact integer arithmetic and exact rational
envelope gaps by `research/BBFM7/terminal_obstruction_scan.py`.

## Corrected-source variation

For `P=(1+X)*residual (2*r)` (equivalently the center-corrected source), the
scan tested every lower-half index required by
`residual_pc_of_corrected_variation`, for `10 ≤ r ≤ 80` at the required strength
`p=4*r+2` (the `m=r+1` instance uses `p=4*m-2`).  All 71 values passed; there
were no failing indices and no nonpositive budgets.  The largest variation/budget
ratio was usually exactly `1/3` at the boundary `k=0`; interior ratios were below
that in the non-dyadic cases tested.  In particular the first genuinely terminal
input `r=49` (`n=98`, `p=198`) passed all 273 tested indices, and the dyadic case
`r=64` (`n=128`, `p=258`) passed all 448 tested indices.

## Slope proximity

The exact integer scan of the second obstruction tested all `1 ≤ k ≤ center(2*m)`
for `10 ≤ m ≤ 80`.  There were no failures.  The maximum observed LHS/RHS ratio
was about `0.2748240339` (`m=10`, `k=3`); for `50 ≤ m ≤ 80` it decreased from
about `0.1386068359` to `0.1194234802`, with worst edge index typically `k=4`.
Dyadic central spikes occurred at `m=32` (`ratio≈0.2205475893`, `k=131`) and
`m=64` (`ratio≈0.1888385075`, `k=329`), but remained far below the required
threshold `1`.

## Consequence

The scans do not prove either obstruction.  They do rule out a near-tight
obstruction in the tested range: a uniform proof can tolerate roughly a factor
of three slack in slope proximity, while the variation boundary ratio `1/3` is
an exact algebraic feature of `k=0` rather than evidence of failure.  The
remaining proof problem is therefore structural/dyadic control, not rescue by a
marginally stronger parameter.
