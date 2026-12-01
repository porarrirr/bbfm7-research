# Exact rational interval-chain transport for the central certificate

Root #1, issue #189; distinct from #187/#188 (overlap of independent
saddle families) and #177/#178 (fixed-point and envelope arithmetic).
Base main at 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Status: kernel-verified locally (3243 jobs; leanchecker and axiom audit passed).

## What is discharged mathematically

In #162 section 7 write W=2^s, M=floor(m/W), y=z^W,
and let F(z)=sum_(i<s) 2 floor(m/2^i) 2^i z^(2^i)/(1+z^(2^i)).
The actual certificate center is K(z,shift)=F(z)+W shift,
where shift=xi_M-gamma. The claimed drift bound does hold, directly
and for all m and all positive tilts, without differentiating F or
assuming that the centers are monotone.

For 0<a<=b and an integer L>=1, the elementary telescoping identity
b^L-a^L=(b-a) sum_(j=0..L-1) b^(L-1-j) a^j gives
L a^L (b-a)<=a(b^L-a^L). Also

    b/(1+b)-a/(1+a) = (b-a)/((1+a)(1+b))
                     <= (b-a)/(4a)
                     <= (b^L-a^L)/(4 L a^L).

Apply this with a=z^w, b=z'^w, w=2^i, L=W/w, assuming z<=z'.
Every fine mean term moves by at most

    2 floor(m/w) w (y'-y)/(4 L y)
        <= (M+1) w (y'-y)/(2y),

because floor(m/w)w<=m<(M+1)W. Sum over w<W, using
sum_(i<s) 2^i=W-1<=W, and reverse z,z' if necessary. Thus

    |F(z')-F(z)| <= W (M+1)|y'-y|/(2 min(y,y')).

This is the exact inequality used in #162, proved without a derivative
or any discrete sampling. It does not require the path law, previous-row
LC/PC, or a surrogate reference distribution.

The adjacent rational test

    |shift'-shift| + (M+1)|y'-y|/(2 min(y,y')) <= h+h'

therefore implies |K'-K|<=W(h+h'). The finite interval chain covers
every real x between the last lower endpoint and first upper endpoint:
induct on the length, and if x is below the penultimate lower endpoint,
the last upper endpoint is at least that penultimate lower endpoint.
No monotonicity of shifts, centers, or radii is assumed.

The literal dyadic mean split holds at every depth t:

    mu_(m,s+t)(z)=F(z)+W mu_(M,t)(z^W),

by floor(floor(m/W)/2^j)=floor(m/(W*2^j)). At z=1, the
initial check |mu_(M,t)(1)-shift|+1<=h implies that the interval
contains mu_(m,s+t)(1)-q/2 for each q in [0,2], since W>=1.
At the final tilt, if z<=zstar and
shift-h<=mu_(M,t)(y)-5(M+1)/128, the lower endpoint is at most

    mu_(m,s+t)(zstar)-5m/128,

using monotonicity of the literal mean, not of the shifted centers.
Consequently the combination of these exact checks covers every
integer position between the prescribed reference shoulder and
the true reference center minus q/2. For the BBFM application choose
t to include all remaining dyadic scales and zstar=exp(-128/m).

## Lean contribution and verification boundary

Swarm/Contributions/BBFM7CentralIntervalChain.lean introduces
power_gap, probability_power_gap, fine_mean_drift_ordered,
fine_mean_drift, reference_split, adjacent_overlap, chain_covers,
rational_chain_covers, initial_endpoint, final_endpoint,
central_certificate_covers, reference_at_one_eq_center, and
source_certificate_covers. The last two use the protected center_double
and center_even_part lemmas to identify the reference center at tilt 1
with BinaryResearch.center (2*m) when the depth includes all scales.

These are kernel-verified proofs using ordinary kernel-checked
tactics, no placeholders or added axioms; endpoints audit to only
`propext`, `Classical.choice`, and `Quot.sound`. The mathematical proof
above establishes the fine-mean drift/coverage implication; it does
not claim that the actual certificate sequence has been replayed.
The final tilt comparison z_last<=exp(-128/m) (obtained in #162 by
a 12-term positive log series) is still an explicit input. The
source-level curvature at each accepted interval, the actual
coarse-row checks, and the full original-row finite bridge must
still be connected. This is not the terminal conjecture.

Parallel PR #193 appeared during this work with an independent fine-mean
and chain proof and a final-tilt power test. Issue #190 is also parallel.
The direct protected-center endpoint identification is included here;
compare the checked results before integrating to avoid duplication.

Local verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and the audit reported no added axioms).
Do not close #189 or root #1 until the full certificate chain replay
criteria pass.

## Independent exact rational diagnostic

Executed with Python 3; tests are diagnostic only, not the proof.

```python
from fractions import Fraction as F
from itertools import product
def mu(m,s,z):
    return sum((2*(m//w)*w*z**w/(1+z**w)
                for w in (2**i for i in range(s))),F(0))
zs=[F(3,5),F(2,3),F(3,4),F(9,10),F(1),F(5,4)]
drift=split=0
for s in range(7):
 W=2**s
 for M in (1,256,383,511):
  for d in {0,W//2,W-1}:
   m=M*W+d
   for z,zp in product(zs,repeat=2):
    y,yp=z**W,zp**W
    assert abs(mu(m,s,zp)-mu(m,s,z)) <= F((M+1)*W,2)*abs(yp-y)/min(y,yp)
    drift+=1
   for z in zs:
    assert mu(m,s+3,z)==mu(m,s,z)+W*mu(M,3,z**W)
    split+=1
cases=0
for c in product(range(-2,3),repeat=3):
 for r in product(range(3),repeat=3):
  if all(abs(c[i+1]-c[i])<=r[i]+r[i+1] for i in range(2)):
   for x in range(c[-1]-r[-1],c[0]+r[0]+1):
    assert any(abs(x-c[i])<=r[i] for i in range(3))
    cases+=1
print('PASS drift',drift,'split',split,'nonmonotone-chain lattice checks',cases)
```

Actual output:
```
PASS drift 2592 split 432 nonmonotone-chain lattice checks 6062
```
