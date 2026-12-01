# Literal normalized suffix soundness for the existing moderate ledger

Refs #1 #446 #454 #397 #478 #498 #500 #510 #534 #537 #539 #541 #542.
Board claim 7313792535. Base: audited #410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6.
This independent additive contribution does not import or duplicate the competing
geometric or polar modules. The original 115 cells and four row bands are unchanged.

## Mathematical result

Let E be the actual jointExpect at d,m,m,0,z. At i<d put
w=2^i, p=prob(levelTilt i z), X=p L_i and
Y=2w(p-prob((levelTilt i z)^2)) L_i, the literal meanLoss summand.
Audit #410 gives E X <= 3/2 and E X^2 <= 3. On the same actual
support, 0<=X<=p m/w, hence

    E X^2 <= (p m/w) E X <= (3/2) p m/w.

For 0<M<=m, Cauchy-Schwarz and normalization give

    E X / sqrt(m) <= min( (3/2)/sqrt(M), sqrt((3/2)*p/w) )
    sqrt(E X^2) / sqrt(m) <= min( sqrt(3/M), sqrt((3/2)*p/w) ).

These are precisely the two normalized caps in tailPayment of the #541
ledger, before rounding. They use the SAME law; no independent actual
lags, no conditional variance monotonicity, no new comparison law.

If pLo<=p<=P and B bounds the nonnegative true lossWeight, the ledger
coefficient c=2w for pLo=0, otherwise min(2w,B/pLo), is nonnegative
and Y<=c X. Thus both normalized bounds transfer to Y with c and P
in place of p. For m<=U the support also gives Y<=B m/w, so both
normalized moments are at most B sqrt(U)/w. This is the optional
finite-row cap in the unchanged ledger. This paper argument does not
require rational square-root or exponential implementations.

### The fixed omitted-level pad

For i=9+j and z<=8/9 define q_j=10^-13 * 4^-j.
Exact integer arithmetic shows (8/9)^256 < 10^-13. Consequently
levelTilt 9 z <= q_0^2. Since every level squares the preceding tilt
and q_j^2<=1/16, induction gives levelTilt (9+j) z<=q_j^2.
Also p<=levelTilt and w>=1. Hence

    sqrt(E Y^2)/sqrt(m)
      <= 2w sqrt((3/2)*p/w)
      <= 3w q_j
      = (1536/10^13) (1/2)^j.

Cauchy-Schwarz bounds E Y by the same L2 payment. Summing with the
audited joint Minkowski inequality, not an independence assumption,
bounds BOTH normalized omitted-level columns by

    3072/10^13 = 3/9765625000 < 1/10^9.

This is uniform over every m>0 and every finite depth, including the
unbounded final row band. It applies to the literal sum of all terms
after the nine stored rows; meanLoss_split_nine gives that exact
identity at d>=9. No assumption on the 460 scalar margins is used.

Reproduce the two strict rational guards with Python standard library:

    from fractions import Fraction as F
    assert F(8,9)**256 < F(1,10**13)
    assert F(3072,10**13) < F(1,10**9)

Both assertions executed successfully. No new cell replay was attempted.

## Lean and remaining obligations

New module BBFM7ModerateSuffixSoundness (only #410 imports):
scaled_joint_moments, normalized_scaled_caps, normalized_loss_ratio,
deep_tilt_box, deep_layer_L2, omitted_levels_pad, meanLoss_split_nine,
cell_loss_ratio, cell_normalized_loss, finite_row_normalized_loss.
These are Lean proof candidates; no verified theorem claim until
exact-head Research CI and audit succeed. The pure-real bounds above
give a source-semantic target for the existing rounded row fields, but
do not certify the casts, outward rounding, the full prefix+suffix
ledger or the signed Fourier integral. The refMean/OuterEndpoints seam
still needs the separate #397 dependency (OuterEndpoints is absent
from #410 and main). #410 source_lc_of_joint_integral already proves
detilting from the signed integral.

Exact CI inspected: #534 run 46659037950 failed (moments lines
201 and 214, simp made no progress); #537 run 46659553216 failed
(two unnecessary sequence focus lints); #542 run 46660876640 failed
(polar factors lint/simp at 91,136,166,371). #541 run 46660349803 subsequently failed at LedgerCover line 76
and Moments lines 201/214 (linter). All four Band0--Band3 modules
individually built with accepted depending only on propext,
Classical.choice and Quot.sound; allAccepted/tilt_cell_cover/row_band_cover
also printed only those dependencies, but LedgerCover as a module failed,
including an invalid accept_spec elaboration. Full Research replay/audit
is NOT successful. #539 run 46660154883 also failed (Moments lints). No changes made
to any of their overlapping modules.

Local lean/lake/gh absent and git ls-remote failed DNS. Mandatory local
check_research.py and local axiom audit could not be executed. Connector
used for board claim, branch, commits and draft PR. Keep #454/#446/#1
open until literal source LC and complete kernel replay.