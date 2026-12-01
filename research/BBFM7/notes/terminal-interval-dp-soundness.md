# Directed interval soundness of terminal carry classes

Issue #446; builds on #463 and #466, with exact parent
93c234e5cb9970172b54e18e00ad85dd8b74ab8d. Related literal source
transport: #468. This is not a terminal proof or a claim of successful
Lean compilation.

## Obstruction and mathematical invariant

The middle-tilt evaluator has to bound an actual carry law, not just
return a positive rational scalar for each of the 55 cells. Even after
source reindexing, every cumulative class has to carry a valid bound on
its normalized first and second moments. This is a separate soundness
obligation from the literal reverse expectation transport.

For depth h, put d_i = 2^(h-1-i) and let a_i range over [0,d_i).
For the fixed row parity, the forced carry f_i at i>0 is 1 precisely
when a_(i-1) > 2*a_i+e_(i-1), with f_0=0. If r_i is the exact
positive ratio, P_i=prod_(j>=i) r_j^d_j, c_i is the nonnegative
upper score coefficient, and C_i=sum_(j>=i) c_j*d_j, the exact residue
weight and upper score are

    w(a) = prod_i r_i^a_i * P_i^f_i
    X(a) = sum_i (c_i*a_i + C_i*f_i).

Bucket (count,a_i) contains the raw moment triple (W,T,U) given by
summing w, w*X, w*X^2 over exactly these paths. When adjoining digit b,
the predecessor array is cut at k=2*b+e+1. The prefix of the current
count has no forced carry; the suffix of the previous count has one
forced carry. These possibilities are disjoint and exhaustive.
An extension by weight v and score x acts by

    (W,T,U) -> (v*W, v*(T+x*W), v*(U+2*x*T+x*x*W)).

All operations in this expression are positive; no subtraction or
cancellation is needed inside the DP. This is why outward rounding of
each operation suffices, including empty buckets and the endpoints of
the cut. Cumulative classes are prefix sums over the count index.

For a class with W.lo>0, the exact normalized mean and variance satisfy

    mu = T/W in [mu.lo,mu.hi],
    var = U/W - mu^2 <= second.hi - mu.lo^2.

The nonnegative lower mean is important in the last subtraction.
The geometric completion comparator adds C_i*P_i/(1-P_i) to the
mean and C_i^2*P_i/(1-P_i)^2 to the variance. Both functions are
monotone in P_i in [0,1); this gives the classMoment bound without
assuming independent actual source lags.

For a whole cell zl<=z<=zu<=8/9, at stride w=2^i put x=zl^w,
y=zu^w, t=z^w. The Bernoulli probability p(t)=t/(1+t) and variance
p(t)*(1-p(t)) are increasing on this domain. The actual ratio is
1-2*p(t)*(1-p(t)); the actual merge-score coefficient is
2*w*(p(t)-p(t^2)), nonnegative. Both bounds used by rawRow for the
score are valid:

    p(t)-p(t^2) <= p(y)-p(x^2),
    p(t)-p(t^2) = t*(1-t)/((1+t)*(1+t*t))
                 <= y*(1-x)/((1+x)*(1+x*x)).

Taking the minimum of directed upper bounds is sound. The suffix ratio
is a product of positive powers and is enclosed by the same interval
fold.

## Lean proof candidates

- BBFM7TerminalIntervalDP.lean: Encl, positive arithmetic, realBuckets,
  residueBuckets_sound, cumulative_buckets_sound, normalized_variance_sound.
  The real reference recurrence has the exact same state shape, cuts,
  weights and score coefficients as the submitted evaluator.
- BBFM7TerminalIntervalMoments.lean: classMoment_sound; accepted
  classMoment output encloses the exact completed mean and bounds variance,
  with explicit interval hypotheses.
- BBFM7TerminalIntervalRows.lean: rawRow_sound and suffixRatio_sound;
  continuous bounds for the actual ratio and actual merge-score coefficient.

These modules are new; no protected or existing source is modified.
No numerical certificate values or terminal claims are introduced.
The mathematical reasoning does not depend on the sample checks below.
In particular the exact recurrence-to-finite-path sum identification and
its connection to jointExpect, assembling all hypotheses from the
literal cells, the final classCosts/curvature integral soundness and
the unconditional middle-tilt LC theorem are still open.

## Independent diagnostics (not kernel evidence)

Python Fraction, grid 10^20, fine grid 10^48. All 55 existing cells at
their exact rational midpoints; all parities for h<=4, and the zero,
all-one and alternating parity representatives for h>=5. Direct
Cartesian enumeration for h<=4 also compared the exact residue
moment triples with the exact DP. Results:

    cells 55
    state enclosure checks 9284
    cumulative class checks 1122
    normalization checks 1122
    geometric completion checks 1122
    explicitly enumerated residue tuples 7840
    assertion failures 0

Method: construct exact r_i=(1+t^(2*w))/(1+t^w)^2 and the row bounds
from the existing rational evaluator. At each bucket evaluate the above
moment extension twice: in exact rational arithmetic and with directed
interval operations (floor for lower, ceiling for upper, at fine grid
after each multiplication). Assert 0<=lo<=exact<=hi for every
coordinate. For each cumulative class with positive lower mass, divide
the interval moments, subtract the squared lower mean from the upper
second moment, and compare the geometric sums using both exact ratios
and their directed endpoints. Finally apply grid rounding to the
completed mean and variance bounds.

Local environment has no Lean, lake, elan or gh; direct GitHub DNS
resolution for git ls-remote failed. GitHub connector used for issue
claim and isolated branch commits. The mandatory local
python3 scripts/check_research.py --base origin/main could not be
executed. Exact-head Research CI and independent review are required
before any merge; these are uncompiled Lean proof candidates, not
kernel-verified theorems. Do not close #446 or #1 on this evidence.
