# Single-step capped geometric moments suffice for full moderate scalar ledger

Refs #1, #446, #454, #478, #493, #498, #500. Claim 7309884689.
Pinned audited source base #410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6.
Reuse `BBFM7MultiBitLaw.lean` byte-for-byte from #493 head
d6ce44a55b7490fd2f01314fa932084a5bf133b6 (blob
0bbc22c6396f8e559867dcdbd911f0b6397ca067).
It individually built and printed only propext, Classical.choice, Quot.sound
in #500 Research run 46633772434, job 142594826653; the full run failed
in other modules. No import of MultiBitBlocks or MultiBitReward.
The generic reward induction in SingleGeometricMoments is adapted from
MultiBitReward with explicit Nat binders addressing the three reported
type mismatches. The new file is not locally compiled.

## Mathematical simplification

The all-scale conditional survival law of #493 is unnecessary. At layer i
put R_i >= rho(levelTilt i z), 0 <= R_i <= 1. The audited source tail
actual_excess_tail and monotone tail summation give, on the actual conditional
law, domination by the finite capped geometric variable G_i with

    Pr(G_i >= h) = R_i^h    (0 <= h <= K_i),
    Pr(G_i >= h) = 0        (h > K_i),
    K_i = floor(U/2^i), U >= m.

Mass at the cap is retained, not discarded and renormalized. Apply the
already-built actual conditional comparison with D_i=0 at every layer.
The artificial G_i's may be independent in the comparison; the actual
dependent lags are NOT asserted independent. The floor carry gives
L_i <= (L_(i-1)+1)/2 + E_i (L_0=E_0). The same affine domination as #493
then transports arbitrary increasing payoffs of the low-prefix lag sum to

    Z = sum_i B_i(1-2^(-i)) + sum_j c_j G_j,
    c_j = sum_{i>=j} B_i 2^(j-i).

For geometric ratio r and cap K, denote its mean and variance by mu_K,v_K.
The finite distribution for K+1 is zero with probability 1-r, and
1+G_K with probability r. Therefore

    mu_0=v_0=0,
    mu_(K+1)=r(1+mu_K),
    v_(K+1)=r*v_K + r*(1-r)*(1+mu_K)^2.

Induction yields, for 0<=r<1,

    mu_K <= r/(1-r),   v_K <= r/(1-r)^2.

For all r in [0,1] the support [0,K] gives mu_K<=K and
v_K<=K^2/4: E[(G_K-K/2)^2]<=K^2/4 and variance is this expectation
minus (mu_K-K/2)^2. At r=1 the law is deterministic at K. Use

    muUp = min(K,r/(1-r)),
    varUp = min(K^2/4,r/(1-r)^2)

for finite row bands, with the deterministic r=1 case handled separately.
For the final unbounded row band choose U=m in the Lean comparison
(the actual m, not a fixed upper bound), and use only r/(1-r) and
r/(1-r)^2. The bounds hold for every finite cap; NO infinite probability
law, no geometric-series completion, no dyadic block factorization,
no numerical evaluation of large capped geometric powers is necessary.
If an outward rounded ratio is exactly 1 in the unbounded band, reject
that prefix and use a shorter one. The selected prefix lengths are <=6
for the simplified ledger.

With mu>=E Z and v>=Var Z, the adverse square bound is
E[(Z-S)_+^2] <= v+(mu-S)_+^2. The first positive part has a fully algebraic
directed evaluation: choose t>0 with t^2>=v+(mu-S)^2. For all real y,

    (y-S)_+ <= (y+mu-E Z-S+t)^2/(4t).

This follows by increasing the argument by mu-E Z>=0 and applying
max(0,x) <= (x+t)^2/(4t). Taking comparison expectation gives

    E[(Z-S)_+] <= ((mu-S+t)^2+v)/(4t) <= (t+mu-S)/2.

Thus the square root in the scalar ledger need only be an outward upper
bound. No Cauchy-Schwarz/independence assertion about the actual law or
variance comparison between different stochastically ordered laws is used.
Use the #493 tail L1/L2 bounds and Minkowski to add omitted lag levels.
The reference merge-cost expectation is replaced by the deterministic
#498 bound C(z)=2*z^2/(1-z^2)^2. The #500 deterministic group reserve
removes exceptional angular paths and angular MGFs entirely.

## Executed exact Fraction experiment

Same 115 closed tilt cells, same cutoffs as #493/#500. Four row bands.
All evaluations below use directed 10^20 rounding and integer square roots.
With only the single-stage ratio and exact directed finite capped moments
(no multiscale survival), the four minima are:
- [2048,2560]: 1328298473136629767/5000000000000000000
- [2560,4096]: 7658877819224404847/20000000000000000000
- [4096,6144]: 2876773438065743217/5000000000000000000
- [6144,infinity): 5133233418869920937/20000000000000000000
All 460 > 1/4.

Replacing exact finite moments by the elementary min caps above also passes
all 460; the four exact minima are:

| row band | accepted | minimum |
| --- | ---: | ---: |
| [2048,2560] | 115/115 | 7952134437810532969/100000000000000000000 |
| [2560,4096] | 115/115 | 14992556103197798111/100000000000000000000 |
| [4096,6144] | 115/115 | 14418610750266255253/50000000000000000000 |
| [6144,infinity) | 115/115 | 5133233418869920937/20000000000000000000 |

Minimum > 79/1000. A single uncapped band starting at 2048 fails
108/115 cells (minimum -72703050001272514473/10^20); do not extrapolate
the final unbounded band downwards. No floating-point acceptance.

Reproduce from the Python block in
research/BBFM7/notes/multiscale-binary-survival-moments.md at
d6ce44a55b7490fd2f01314fa932084a5bf133b6. Make the #500 change
(d=d0, remove recovery and 2*bad*I(d0,2)); use #498's E replacement
`E=up(2*hi**2/(M*(1-hi**2)**2))` instead of initializing E=pad and
adding the per-layer E terms. Qref,J unchanged. The moment code continues
to use the same low-prefix/suffix splitting, but replace blockmom entirely
by the following function (it deliberately ignores every ratio but r[0]):

```python
@lru_cache(None)
def blockmom(r,K):
    x=r[0]
    assert 0<=x<=1
    if K is None and x>=1: return None
    if K is None: return F(0),up(x/(1-x)),up(x/(1-x)**2)
    if x==1: return F(K),F(K),F(0)
    return F(0),up(min(F(K),x/(1-x))),up(min(F(K*K,4),x/(1-x)**2))

for M,U in [(2048,2560),(2560,4096),(4096,6144),(6144,None)]:
    out=[cell(F(1,3)+F(5*l,9*4096),F(1,3)+F(5*u,9*4096),a,b,M,U)
         for l,u,a,b in CELLS]
    assert len(out)==115
    assert all(x[0]>F(79,1000) for x in out)
    print(M,U,min(x[0] for x in out))
```

For the exact single-ratio diagnostic instead retain the original blockmom
and replace rr=tuple(...) in moments with rr=(rs[i][10],).
The locally executed variant shared the same directed functions and used
a factored arc evaluator with precisely the changed E,d,err,ref/tails.

## What this does and does not close

The new module proposes finite geometric mean/variance induction,
actual_geom_root_le_dom, actual_geom_positive_sq and
actual_geom_positive_first (first moment using a directed square-root
guard). These are candidates for the real source moment route, not
a kernel-verified result yet. The reused generic law built in existing
CI. No extra probability premise is introduced. The upper-ratio, cap,
weight and arithmetic conditions remain deterministic.

Remaining: exact-head Lean build/kernel/axiom audit; directed ratio/weight
and reward recursion to real row-band bounds; literal meanLoss
prefix/suffix and moment transports; #498 amplitude and #478 signed
phase (still unverified), #500 deterministic angular lower bound and
signed integral/detilt, and kernel replay of all scalar cells. Then use
source_lc_of_joint_integral (#410) and identify refMean with
OuterEndpoints.mean at exhausting depth to supply the #397 region theorem.
This is NOT a proof of the source LC or BBFM.RevisedConjecture7.

Local lean/lake/elan/gh unavailable, direct GitHub DNS fails; local
mandatory check_research.py cannot be run. Connector used for board
claim after exploratory computation, branch and draft PR.
No protected or existing main files changed; copied source dependency
byte-identical. Do not merge until Research verification and review pass,
and do not mark #454/#446/#1 complete on external arithmetic.
