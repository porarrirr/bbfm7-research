# Full moderate scalar curvature without stochastic angular recovery

Refs #1, #446, #454, #478, #487, #493. This contribution uses the multiscale
conditional survival comparison of #493 and the signed reference polar
ledger of #478, but removes the entire recovered-angle and bad-event
calculation. No stronger estimate of the angular loss MGF is needed.
The actual moment comparison, signed polar identity and full source
transport still have to be verified. Parent #493 pinned at
d6ce44a55b7490fd2f01314fa932084a5bf133b6 (repair of its earlier head
4c7d259d7db78514d46bd8a96ab1704d9bc115ac); its audited common base is
#410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6. The signed-polar
ledger is pinned at #478 087e74dd050ef3f9f7e23ef6df5245fff3d44b61.
The deterministic group-minimum argument builds on the verified #410
dyadic_allpath_damping and generalizes #487's fixed-M reserve
calculation. Neither #478 nor #487 is an imported Lean dependency.

## Main mathematical change

For a lower tilt l and an upper angular endpoint a, write w=2^i and
v_i,u_i for directed lower bounds on the original and merged logistic
variances. Define the deterministic reserve

    R(M,l,a) = sum_(i<9,w*a<=2)
        w*(1-w/M)*min(2*v_i*(1-(a*w/2)^2/6)^2,
                     4*u_i*(1-(a*w)^2/6)^2)/2.

For every m>=M>=2048, the floor identity implies
m*(1-w/M)<=w*floor(m/w). The cubic sine inequality bounds both
angular costs throughout 0<=theta<=a. The group minimum therefore
bounds each supported literal path, including the worst possible lag.
The retained-zero modulus theorem gives

    |charProduct(path,theta)| <= exp(-m*R(M,l,a)*theta^2).

The new source module states and proves candidate versions of these
floor, angular and complex-modulus inequalities. Averaging any
nonnegative clipped adverse payment P under the actual jointExpect
gives

    E[ |charProduct| min(2,P) ]
      <= exp(-m*R*theta^2) E[P].

This is valid for the full dependent law, not just for a good event.
For the #478 signed polar path amplitude, |charProduct| is its exact
modulus by the polar identity. The same inequality bounds the signed
phase deficit without either the recovered angular gain or the bad
event term. In normalized frequency the rate d0=down(R/vu) suffices
when V<=m*vu. The error ledger becomes exactly

    err = up(q/(2*vl)*I(d0,4)
             +p*J/(6*sqrtDown(M)*vl^2)*I(d0,6)
             +J^2/(72*M*vl^3)*I(d0,8)).

All reference and exterior payments are unchanged from #493.
This eliminates the stochastic angular recovery family entirely from
the mathematical certificate, rather than adding another alternative
bound for it. The deterministic group reserve remains necessary.

## Executed exact diagnostics

Independently executed the #493 Fraction arithmetic with its original
115 tilt cells and its original cutoffs. The unmodified three-band
baseline reproduced all three reported exact minima. Removing angular
recovery with the original three bands gives 344/345 positive
margins; the uncapped band starting at 4096 fails at grid [2432,2560]
with margin -9373373971898530629/10^20. Searching the existing
integer cutoff family did not rescue that cell.

The mathematical resolution is a fourth row band, not a new bound
on the actual row size. Use closed bands [2048,2560], [2560,4096],
[4096,6144], [6144,infinity). The finite comparison is clipped at
the upper endpoint in the first three, and the uncapped multiscale
survival comparison is used in the last. All four use the same
115 closed tilt cells (1/3 <= z <= 8/9), all original cutoffs, and
the same saddle shift S=4/(1-z).

Exact minimum margins (standard-library Fraction, no float acceptance):

| M | U | accepted | minimum |
|---:|---:|---:|---:|
| 2048 | 2560 | 115/115 | 37483451678906078663/100000000000000000000 |
| 2560 | 4096 | 115/115 | 22742241181014385989/50000000000000000000 |
| 4096 | 6144 | 115/115 | 31144698685640012259/50000000000000000000 |
| 6144 | infinity | 115/115 | 3711115025759403489/12500000000000000000 |

Thus 460/460 exact arithmetic margins exceed 1/4. Also tested the
alternative split at 8192 (both additional bands pass); 6144 was
chosen to keep the uncapped proof threshold smaller. No extrapolation
from sampled m or z is made: the underlying interval ledger is
unchanged except for the removal of both angular recovery terms and
the explicit row-band split.

Reproduction: extract the Python code in #493
research/BBFM7/notes/multiscale-binary-survival-moments.md at
4c7d259d7db78514d46bd8a96ab1704d9bc115ac. In cell(), delete the
gain/bad loop, set d=d0, and delete +2*bad*I(d0,2) from err.
Use the four bands above and retain every other definition.
Assert len(CELLS)==115, and for each band assert all(cell(...)[0] >
F(1,4) for every original cell). The table above was independently
reproduced this way. Failed trial and chosen split are both recorded.

## Lean formalization and limits

BBFM7DeterministicModerateReplay encodes the complete directed
arithmetic (including dyadic block moments, finite/uncapped bands,
Gaussian moments and exterior slabs) as exact rational computations.
No stored margin or external Boolean is used. Four modules each
supply 115 separate ordinary kernel-decision candidates; the
allAccepted endpoint has no acceptance premise. This is a **scalar**
endpoint, not the source LC endpoint. BBFM7DeterministicModerateSource
supplies the all-path modulus and actual clipped-payoff proof
candidates. The following remain:
- exact-head Research CI review, including the parent (local compilation and kernel audit now pass);
- directed real moment and row/rate transport for the scalar code;
- literal signed reference polar bounds and signed integral/detilt;
- full moderate LC endpoint and other regimes.

The repaired branch was compiled locally with `lake build Swarm` and
replayed with `python3 scripts/.check_research_isolated.py --base
origin/main`; all 56 contribution modules were replayed in fresh kernel
processes and the endpoint/axiom audit reported `BBFM7: open`. The
isolated replay script is a local memory-bounding harness only and is
intentionally untracked; it does not skip any contribution module.
Do not merge until exact-head Research CI and review succeed. Do not close #454, #446, or #1. No terminal proof is claimed.
