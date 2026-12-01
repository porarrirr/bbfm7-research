# Signed reference polar curvature, moderate tilt

Claim: #446 (7307576117). Base: audited #410, ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6.
Related: #462 (exact polar, z <= 1/3), #463/#466 (carry moments), #468 (source normalization).
This is a different mathematical approach, not a completed proof of #1.

## 1. Direct signed comparison

For the actual dependent path, let D = meanLoss, S = 4/(1-z), and k = refMean-S.
Write A_l for the product of the literal Bernoulli moduli and e_l for the sum of
the centered arctangent errors. With p <= 8/17, the real part of every Bernoulli
factor is positive. The exact rotated real part is A_l cos((S-D)theta+e_l).
If v=p(1-p), then the centered phase derivative is
    -v(1-2p)(1-cos t)/(1-2v(1-cos t)).
Hence -T_l <= e_l <= 0, with T_l the sum of
    v(1-2p)t^3/(6(1-v min(4,t^2))).

For 0 <= a <= pi and y >= 0,
    cos(a-y) >= cos(a) - max(0,y(y-2a))/2.
For y <= 2a use cosine evenness and monotonicity on [0,pi]; otherwise use
monotonicity of cos(x)+x^2/2 on [0,infinity).
Putting a=S theta and y=D theta-e_l, and using
    [ (x+y)(x+y-2S) ]_+ <= [x(x-2S)]_+ + 2y(x-S)_+ + y^2 (y>=0),
gives the adverse payment
    P_l = theta^2 [D(D-2S)]_+/2 + theta T_l (D-S)_+ + T_l^2/2.
Clip P_l at 2, using the exact range of cosine.
In particular, a mean displacement within [0,2S] is not automatically charged
as a quadratic error. This differs from bounding the absolute centered shift.

## 2. One-sided exact loss on merging

Let v and u be variances at z and z^2, and A,B the original and merged
moduli at angles t and 2t. Exactly
    B^2-A^4 = (4v-8u)(1-cos t)+4(u-v^2)(1-cos t)^2,
where u>=v^2. For
    L=(2u-v)_+ t^2/(1-u min(4,(2t)^2)),
A^4 <= B^2(1+2L) <= B^2 exp(2L).
Consequently A^2 exp(-L)<=B, even when the merge decreases the modulus.
Summing the losses C_l over all merges and using the elementary log bound
on the original factors gives
    A_l >= exp(-V theta^2/2-Q_ref-C_l).
Here Q_ref is the sum of the reference quartic costs from amplitudeCost.
For S theta <= pi/2, use the nonnegative reference cosine and the product
deficit inequality for cos(S theta), exp(-Q_ref), exp(-C_l), all in [0,1].
This yields the literal source lower bound
    phase >= exp(-V theta^2/2) *
      (1-(S theta)^2/2-Q_ref-E C_l) - E[A_l min(2,P_l)].
No conditional variance ratio, conditional Gaussian approximation, supporting
plane, prior-row log concavity or independent lag model enters this statement.

## 3. Actual good-event recovery

Write M_i=floor(m/2^i), w_i=2^i, p_i=prob(z^w_i).
By #410, E exp(p_i l_i/2)<=3. For any selected finite set s,
the probability that some p_i l_i>b is <=3 |s| exp(-b/2).
The angular cost at one layer is (M_i-l_i) A_i+l_i B_i, where
A_i=2 angularCost(p_i,w_i theta), B_i=angularCost(p_{i+1},2w_i theta).
It is always >= M_i min(A_i,B_i), and on p_i l_i<=b it is >=
    M_i min(A_i,B_i)+(A_i-B_i)_+ (M_i-b/p_i)_+.
Sum over the actual layers. Thus
    E[A_l min(2,P_l)] <= exp(-goodAngular) E P_l
         + 2 exp(-allAngular) * 3 |s| exp(-b/2).
No fourth moment, independent law, or extra good-event hypothesis is needed.
The bad event is controlled by the clipped range, not by an absolute fourth
moment estimate. The submitted Lean candidates derive this on jointExpect.

## 4. Directed scalar replay (mathematical diagnostic, not Lean acceptance)

Set M=2048. Split z in [1/3,8/9] into cells and retain h low carry levels.
Use positive residue moment DP over all cumulative forced-carry classes as
in #463/#466, with outward rounding; bound the high remainder with #410
marginal moments and capacity. This uses the paper-level carry comparison,
not a theorem imported from the still-unverified #463/#466.
For low-score mean upper mu and variance upper v, adverse second payment
is <= v+(mu-S)_+^2, adverse first payment <=
(sqrt(v+(mu-S)^2)+mu-S)/2. The upper mean can be used because both
expressions are nondecreasing in mean. For tail L2 norm r, the cross term
in the adverse second payment is <=2r sqrt(S^2+low adverse second payment)
by Cauchy-Schwarz. Use upper S for that cross term, lower S for the low
adverse payments. Normalize q >= E[D(D-2S)]_+/m and
p >= E(D-S)_+/sqrt(m). All denominators involving m use M.

Let vl <= V/m <= vu, J bound six times T_l/(m theta^3),
E bound E C_l/(m theta^2), and Q bound Q_ref/(m theta^4).
On a low arc theta<=a, use sin(x)>=x(1-x^2/6) for selected w_i a<=2.
For each such i use coefficient lower bounds
    A=2 v_lo (1-(w_i a/2)^2/6)^2,
    B=4 u_lo (1-(w_i a)^2/6)^2.
The unconditional normalized damping rate d0 sums
w_i(1-w_i/M) min(A,B)/(2 vu). Recover the positive gain
w_i(1-w_i/M-w_i b/(M p_lo))(A-B)/(2 vu)
only when both factors are positive. Let d be d0 plus the gains.
Charge 3 exp(-b/2) per selected layer. Denote this total bound by bad.

For I(d,r)=integral_0^infty t^r exp(-d t^2) dt, the low-arc error
after scaling by V^(3/2) is bounded by
    q/(2 vl) I(d,4) + p J/(6 sqrt(M) vl^2) I(d,6)
      + J^2/(72 M vl^3) I(d,8) + 2 bad I(d0,2).
Reference charge:
    (S_hi^2/(2 vl M)+E/vl+1/(12 vl M)) I(1/2,4)
      + Q/(vl^2 M) I(1/2,6) + TG(1/2,a sqrt(vl M)).
The lattice correction follows from
theta^2-theta^4/12 <= 2(1-cos theta) <= theta^2.
TG is an upper bound for the second-moment Gaussian tail via the tangent
t^2 >= b^2+2b(t-b) for t>=b:
    exp(-d b^2) (b^2/c+2b/c^2+2/c^3), c=2db.
Subtract the middle-arc dyadic tail charges and high-arc root/exception
charges as in #458. The high-arc volume bound uses
(22/7)^3 (vu M)^(3/2) exp(-cM)/3, valid for m>=M if cM>=2.
The reference Gaussian integral sqrt(pi/2)>5/4. The omitted dyadic
levels w>=512 are bounded by geometric tails with z<=8/9 (the replay
uses 10^-12 for reference and group coefficients and 10^-9 for mean/L2
remainders). Formal transport of these tail bounds and directed arithmetic
to the integral is still required.

Exact Python Fraction replay used only positive DP arithmetic with directed
rounding at 10^48 (moments) and 10^20 (scalar values), integer square roots,
and exp(-x) <= (1+x/2^32)^(-2^32) rounded outwards by repeated squaring.
Floats proposed parameters only; no floating-point value entered acceptance.
The selected cover comprises 115 consecutive closed cells, endpoints
1/3+5*j/(9*4096), spanning j=0 to 4096. Every rational margin exceeds 1/100.
The adaptive search tested 198 cells and accepted:
    FINAL 0 4096 115 0 198 1263150111535398489/100000000000000000000
This is a paper-level candidate for the whole unbounded moderate range
m>=2048 and 1/3<=z<=8/9, not a proof of a kernel-checked positivity theorem.
The range is already addressed by #463; the advance is removing its
conditional-Gaussian/variance-reserve/supporting-plane mechanism.

## Verification status

Three new Lean modules contain the analytic factor, source comparison,
and clipped actual-law damping proof candidates. No existing module or
registered target changed. No new axioms or proof placeholders introduced.
Local Lean/lake/gh and a working git checkout were unavailable, so the
required check_research.py --base origin/main and the Lean kernel audit could
not be run locally. #462 failed CI; the generalized factor module adapts
its proof and attempts fixes, but cannot be treated as verified.
Remaining: compile/audit the new modules, formalize directed carry moments
and scalar/tail/integral soundness, and prove the moderate-domain endpoint
from actual_source_polar_signed and actual_clipped_damping.
Keep #446 and #1 open. Do not interpret the rational diagnostic as a Lean
proof or close the full conjecture.
