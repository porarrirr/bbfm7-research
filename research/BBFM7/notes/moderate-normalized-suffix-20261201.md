# Literal normalized suffix soundness for the existing moderate cells

Refs #1, #397, #446, #454, #478, #498, #500, #510, #534, #537, #539, #541, #542.
Claim 7313783760. Pinned audited #410 base ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6.
Main observed at 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
This does not replace any existing cell or introduce an independent actual lag law.

## Actual marginal cap: remove the remaining stochastic suffix premise

For the literal joint law at exhausting depth d and i<d put

    w_i = 2^i, t_i = levelTilt i z = z^(2^i),
    p_i = t_i/(1+t_i), L_i = actual lag,
    X_i = p_i L_i,
    W_i = 2 w_i (p_i-p(t_i^2)),
    F_i = W_i L_i.

All expectations below concern the SAME jointExpect with parameters
d,m,m,0,z. The audited actual_scaled_lag_moments and joint_marginal give
E X_i <= 3/2 and E X_i^2 <= 3, and CapOK gives
0 <= X_i <= p_i m/w_i. Pointwise on that same support,

    X_i^2 <= (p_i m/w_i) X_i,
    E X_i^2 <= (3/2) p_i m/w_i.

This is sharper than multiplying two different L2 caps with the
7/4 constant of #397, and is exactly the 3/2 constant in #541's
tailPayment. No variance monotonicity is invoked.

Let B be a cell upper weight, pLo <= p_i <= pHi be cell probability
bounds, and define c = 2w_i if pLo=0, otherwise
min(2w_i, B/pLo). Both W_i <= 2w_i p_i and W_i <= B imply
0 <= W_i <= c p_i, including the zero rounded lower probability.
For M <= m and, where present, m <= U, the following all hold:

    E F_i / sqrt(m) <= c * (3/2)/sqrt(M)
    ||F_i||_2 / sqrt(m) <= c * sqrt(3/M)
    ||F_i||_2 / sqrt(m) <= c * sqrt((3/2)*pHi/w_i)
    ||F_i||_2 / sqrt(m) <= B * sqrt(U)/w_i       (finite U only).

The last follows directly from W_i L_i <= B m/w_i. The first
moment can also use each L2 cap by the audited
joint_expect_le_sqrt_sq. Take minima of these bounds independently.
This is precisely the real, unrounded formula of the existing
tailPayment, not a replacement for it. In the final band no U is
used, and the same inequalities hold for arbitrarily large m.

The new candidate theorems are actual_scaled_layer_bounds,
actual_layer_weighted_bounds, normalized_layer_root,
normalized_layer_lower_row, normalized_layer_upper_row,
cellC_bounds, and normalized_cell_tail. Rational square root and
directed up/down soundness still must be instantiated with #541 rows.

## Uniform literal omitted suffix beyond the ninth level

A finite-cap estimate B*m/w_i on its own would be invalid as an
m-uniform normalized bound for the omitted levels. Instead use the
sharp joint marginal bound above.

For i=9+j, z in [1/3,8/9], t_9 <= (8/9)^512 < 10^-25.
The strict inequality was checked by comparing the exact integers
8^512 * 10^25 and 9^512. For all j, t_(9+j) <= 1/8.
Since w doubles and t squares,

    w_(9+j) t_(9+j) <= (512/10^25) 4^-j.

Using c=2 w_i and pHi=t_i gives

    ||F_(9+j)||_2^2 / m <= 6 w_(9+j) t_(9+j)
                        <= (3072/10^25) 4^-j
                        <= 10^-20 * 4^-j.

The last comparison is exactly 3072 * 10^20 <= 10^25.
Hence ||F_(9+j)||_2/sqrt(m) <= 10^-10 * 2^-j.
For every finite exhausting depth d, Minkowski on the actual law
and the finite geometric telescope give

    ||sum_{i=9}^{d-1} F_i||_2 / sqrt(m) <= 2*10^-10 < 10^-9
    E[sum_{i=9}^{d-1} F_i] / sqrt(m) <= 2*10^-10 < 10^-9.

No independence or artificial row bound is used. This proves at
paper level exactly the two 10^-9 pads in momentAt of #541.
meanLoss_split_nine identifies the omitted variable with the literal
meanLoss difference, rather than a surrogate. The candidate
normalized_high_suffix states the bound for any d>=9+n.

## CI findings / handoff

Exact #541 head 9b521819b86ef04c5d3346d2a3222748e6f9c8f0
Research run 46660349803 job 142687903386:
* The ledger and all four Band0/1/2/3 modules individually built.
* allAccepted, tilt_cell_cover, row_band_cover printed only
  propext, Classical.choice, Quot.sound.
* accept_spec fails at LedgerCover line 76: expected some v = some v,
  but supplied he : marginData M U c = some v. In that dependent case
  the equality witness is rfl, not he. This is a separate repair;
  the original module was not edited here.
* SingleGeometricMoments lines 201 and 214 failed the unnecessary
  sequence-focus linter. The reported moment endpoints themselves
  printed standard axioms.
The entire run FAILED; do not report successful full kernel replay or
source-level proof.
#534 run 46659037950 fails at SingleGeometricMoments 201/214.
#537 run 46659553216 fails the sequence-focus linter at those lines.
#539 run 46660154883 fails the same inherited diagnostics.
#542 run 46660876640 fails in ModeratePolarFactors at 91,136,166,371.
None of these failing branches is imported by the new module.

Local Lean/Lake/gh were absent; direct Git DNS failed. No local
check_research.py or new kernel audit was possible. Static scan found
no forbidden proof shortcuts. Exact-head CI and review are required.

Still open: complete directed real-to-rational momentAt/momentBudget
soundness and high reference moment pads, J/Qref, normalized
signed low arc and exterior integral, and moderateShift/refMean seam.
This is a concrete suffix subgoal, not the complete moderate LC or
registered BBFM7 proposition. Keep #454/#446/#1 open.
