# Terminal obstruction reduction and unconditional central residual band

Root #1. This note records the current exact kernel-checked frontier.

## Growing-slope terminal reduction

`Swarm.BBFM7.TerminalObstructionReduction.correctedBinaryLogConcavity_of_inductiveNegativeVariation_and_growingSlopeComplement`
threads reverse-residual transfer and the proved growing slope envelope through
one strong double-PC induction.  The remaining inputs are exactly:

1. `InductiveNegativeVariationObstruction`: interior reverse-Bernoulli negative
   variation of `(1+X)*residual(2*(m-1))`; and
2. `GrowingSlopeComplement`: relative slope proximity below index `512`,
   outside the linear ratio region, outside the cube error budget, or at the
   center boundary.

This is a reduction, not a terminal proof.

## Unconditional central residual band

The candidate modules from draft PR #90 were independently repaired and
kernel-checked in this branch.  Their endpoints are now axiom-clean:

- `MassNormalization.M_le`: exact normalized source mass satisfies
  `M_m <= A_m*5^m`;
- `ResidualCentralBlocks.residualBlock_central_curvature`: every upper residual
  block has nonnegative curvature in the growing central band;
- `ResidualCentralBudget.binomial_pays_prefix`: the top block's binomial
  curvature pays the entire exponential prefix-error budget;
- `ResidualCentral.top_residual_margin` and
  `ResidualCentral.residual_central_curvature`: for `m >= 144`, `1 <= u`, and
  `32*(u+1)^2 <= m`, the literal first residual has nonnegative curvature at
  `center(2*m)-1-u`;
- `ResidualCentral.residual_central_pc`: the same band is power-concave for
  every parameter `p >= 1` using the proved symmetric unimodal residual shape.

The absorbed alternating prefix bound is only exponential (`5^(m/2)` after
normalization), but the top block's `3^(m-1)` central slope dominates it by an
explicit power budget.  No reverse-variation hypothesis is used in this central
band.

Open work: adapt the reverse-transfer proof so negative variation is required
only outside this now-proved central band; extend the band or find a separate
transport argument for the remaining interior; and eliminate the growing-slope
complement.

## Central-band-restricted variation frontier

`Swarm.BBFM7.CentralVariationReduction.correctedBinaryLogConcavity_of_outsideCentralNegativeVariation_and_growingSlopeComplement`
now sharpens the terminal reduction further.  At indices covered by the
unconditional central residual band (`m-1 >= 144`, `u = center(2*(m-1))-1-k`,
`1 <= u`, and `32*(u+1)^2 <= m-1`), residual PC is supplied directly by
`residual_central_pc_at_index`; reverse-Bernoulli negative variation is required
only when `m-1 < 144`, when the central-band distance is zero, or when the
quadratic band inequality fails.  The growing-slope complement is unchanged.

## Central chord bypass

This branch now also includes the verified linear midpoint-chord modules from
PR #103 (preserving their commits) and bridges them to power-concavity in
`Swarm.BBFM7CentralPower`.  In particular:

- `CentralPower.powerConcaveAt_center_of_shape` proves power-concavity at the
  exact center of every symmetric unimodal polynomial, with no slope input;
- `CentralPower.linear_band_powerConcaveAt` proves power-concavity at interior
  lower-half indices in the dyadic linear central chord band;
- `CentralTerminalReduction.correctedBinaryLogConcavity_of_outsideCentralNegativeVariation_and_centralAwareSlope`
  threads that bypass through the strong double-PC induction.

The remaining slope input is now `CentralAwareGrowingSlopeComplement`: the
previously isolated low/cube/boundary positions, but only outside the dyadic
linear central band.  Exact integer checks through `m=128` show the mixed-slope
ratio below one in the sampled range, including dyadic centers; an earlier
manual scan using the wrong `jumpLength(m-1)` index was discarded after the
exact recurrence decomposition was checked against `numB`.
