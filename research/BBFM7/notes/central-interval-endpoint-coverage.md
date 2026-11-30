# Exact endpoint logarithm, source center, and central interval coverage

Root #1; task #190; base 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Related #162, #177, #178, #182, #184, #188. Concurrent #193 and #195
independently developed non-differential fine-mean bounds and interval
chaining after this claim. This branch additionally proves candidate
lemmas for the *original* 12-term logarithm endpoint test and the
protected source center; it uses a derivative argument for an independent
cross-check rather than claiming a novel fine-mean bound.

## Mathematical proof

For W=2^s, M=floor(m/W), put delta_i=2^i/W and
L(x)=1/(1+exp(x)). In units W the fine reference mean is

    F(t)=sum_(i<s) 2 floor(m/2^i) delta_i L(delta_i t),
    t=-log(y).

Since |L'(x)|=exp(x)/(1+exp(x))^2<=1/4, the mean-value
theorem gives |L(x)-L(x')|<=|x-x'|/4. Each fine term's
Lipschitz constant is at most (m/W) delta_i/2, because
floor(m/2^i)*delta_i <= m/W. Sum delta_i=1-1/W to
obtain |F(t)-F(t')|<= (m/W)|t-t'|/2 <= (M+1)|t-t'|/2.
For rational tilts a>=b>0, log(a/b)<=a/b-1, hence the exact
rational sufficient condition used by the reproducer follows:

    |F(-log a)-F(-log b)| <= (M+1)(a-b)/(2b).

The full reference sum splits exactly at i=s, using
floor(floor(m/2^s)/2^i)=floor(m/2^(s+i)). For 256<=M<512,
log_2(m)+1=s+9. Coarse L(2^i*(-log y)) is exactly
y^(2^i)/(1+y^(2^i)); no logarithm or root is evaluated to
check the coarse endpoint.

At zero log-tilt, the unscaled reference mean is
sum_i 2^i floor(m/2^i), which is precisely the protected
BinaryResearch.center (2*m), since floor(2*m/2^(i+1)) =
floor(m/2^i) and all terms beyond floor(log_2 m) vanish.
This also justifies the initial center endpoint without treating the
degree of an external coefficient array as an independent premise.

For the actual final-tilt check, let x=1-y in [0,1).
For arbitrary n define G_n(x)=sum_(j=1..n) x^j/j+log(1-x).
Then G'_n(x)=-x^n/(1-x)<=0 and G_n(0)=0. Consequently
the original 12-term rational sum is a lower bound on -log y,
with no need to replace the reproducer's endpoint selection.
If this sum >=128/M then -log y >=128/(m/W). The
fine and coarse reference means are decreasing in the log-tilt.
The endpoint lower bound from the certificate therefore lies below
the full reference mean at N=128 minus 5m/128 (in physical units).
The start endpoint lies above the true center minus q/2 for q>=0.

The fitted centers b_i=xi_M-gamma are not assumed monotone.
With normalized centers C_i=F(-log y_i)+b_i, the rational
adjacent inequalities imply C_i-h_i <= C_(i+1)+h_(i+1).
By induction every real k between the final lower and first upper
endpoint belongs to one interval: if k>=the previous lower endpoint
use the shorter chain; otherwise k lies in the last interval by
the overlap. Thus the certificate's accepted intervals cover every
integer source position, not a sampled grid.

## Lean contribution and precise boundary

Swarm/Contributions/BBFM7CentralIntervalCoverage.lean:
- fine_lipschitz / fine_rational_step
- scaledMean_split / log_range
- log_partial_lower (the actual rational-series check)
- actual_center (protected center) / coarse_rational / scaled_reference
- actual_central_coverage (source-scale endpoint and chaining theorem).

The last theorem uses only rational tilt/overlap/endpoint comparisons
as hypotheses; it does NOT establish that the full coarse-curvature
certificate has been accepted, nor that its envelope applies to actual
source coefficients. This is a mathematical proof and Lean candidate,
not a verified terminal result. Independent #193/#195 provide overlapping
alternative proofs of the drift/chain layer; use the strongest verified
combination rather than counting these as independent unresolved tasks.

Diagnostics (Python standard library, exact rational comparisons after
the Decimal choice of proposed final tilt, not a kernel certificate):

    from fractions import Fraction as Q
    from decimal import Decimal, localcontext
    for M in range(256,512):
        with localcontext() as ctx:
            ctx.prec=80
            n=int(4096*(-Decimal(132)/M).exp())
        y=Q(max(1536,n),4096)
        assert sum(((1-y)**j/Q(j) for j in range(1,13)),Q(0))>=Q(128,M)
    for s in range(8):
        W=2**s
        for M in range(256,512):
            for r in sorted({0,W//2,W-1}):
                m=M*W+r
                n=m.bit_length()
                assert n==s+9
                full=sum(2**i*(m//2**i) for i in range(n))
                c=sum(2**i*((2*m)//(2**(i+1))) for i in range(n))
                fine=sum(2**i*(m//2**i) for i in range(s))
                coarse=sum(2**i*(M//2**i) for i in range(9))
                assert full==c==fine+W*coarse

PASS 256/256 endpoint inequalities (minimum slack >0.0079 at
M=507, numerator 3157), 5376 exact scale/center checks.
The diagnostics do not replay the actual full central certificate.

Local environment has no lean, lake, elan or gh; git ls-remote failed
DNS resolution. Required pinned check_research.py could not be executed
locally. Connector-equivalent claim/branch/commit/PR used; await pinned
Research CI, then use the accepted module to compose the certificate
checker and path moment theorem. No protected files modified, no new
axiom, proof placeholder, native shortcut, or terminal theorem.
