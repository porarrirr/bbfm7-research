# Literal tilted recurrence envelope and linear Turan certificate

Refs #1, #86, #105, #126, #134, #136, #139, #141, #142, #143.
Base 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. Mathematical partial
proof candidate, with executed exact arithmetic. NOT a Lean-certified
source theorem or terminal proof/refutation.

## Result

Put P_m = numB(2m), c = center(2m), H = 2^floor(log2 m),
and C_m = core m in the exact positive-core identity of #86,
P_m = zeroBlock(2m) + (1+X)^2 C_m.
For F=P_m, C_m, (1+X)C_m, put q=0,2,1 respectively,
x=|k-(c-q/2)|/H. For all H>=2^18, the argument below establishes
F[k]>0 and 1-F[k-1]F[k+1]/F[k]^2 > 1/H^2
on the following closed bands, with no lower-row LC/PC, mixed-slope,
or reverse-variation premise:

* all mantissas m/H in [1,2): 4 <= x <= 39/8;
* m/H in [1,272/256): 4 <= x <= 1340/256;
* m/H in [272/256,288/256): 4 <= x <= 1358/256;
* m/H in [288/256,304/256): 4 <= x <= 1408/256;
* m/H in [304/256,320/256): 4 <= x <= 1420/256;
* m/H in [192/128,2): 4 <= x <= 5.

In particular all mantissas below 5/4 reach beyond 4m from the center,
the smallest uniform radius there being (71/16)m = 4.4375m.
The concurrent #141 has the stronger 4m radius for many other
mantissas, with threshold m>=2^20; do not claim that our band
dominates it uniformly. The #142/#143 saddle improvements were
discovered while this attempt was running. This contribution
does not close the remaining outer shoulder or finite-row gap.

## 1. Exact path family and good-event cutoff

Iterate sourceBlock_twoLevel and prefixNumerator_eq_blocks from #105
as in #126/#136. Set m_i=floor(m/2^i), delta_i=2^i/H,
l_i=m_i-j_i. The summands are
prod_i (1+X^(2^i))^(2j_i) (1+X^(2^(i+1)))^l_i,
0<=j_0<=m, 0<=j_(i+1)<=floor(j_i/2).
Their common center is c. For C_m and (1+X)C_m discard the unique
path j_0=0 and remove q=2 or 1 unit factors; this is the literal
positive polynomial, not a formal signed inverse quotient.
The other path weights are multiplied by the same factor at z>0.

Use upper tilt z=exp(tau/H), tau=N log(R), N=128 or 256,
R=rational >1, Delta=1/N. Let s=log2(H/N), M=m_s.
Each fine level i<s has |a|=tau delta_i/2<=1/64 for the
used pairs (N,tau upper bound)=(128,4),(128,6),(256,8),(256,12).
The tilted lag law is proportional to prod_i rho_i^l_i,
rho_i=(1+tanh^2(tau delta_i/2))/2<=alpha=501/1000
on these fine levels. Completion weights are antitone in the lag;
shifting the conditional excess tail gives Pr(excess>=j)<=alpha^j.
The minimum lag at the next step is <=(l_prev+1)/2.
The moment induction of #136 Section 2 applies also to the positive
family (truncating l_0 at m-1 only decreases the geometric tail).
Thus E r^l_i <= ((1-alpha)/(1-alpha*r))^3 for 1<=r<1/alpha
and E l_i<=31/10. In particular Pr(l_(s-1)>64)<10^-15.

Given the fine path, the remaining polynomial is exactly
prefixNumerator(M,a)(X^(2^s)), a=floor(j_(s-1)/2).
On the good event a is in [M-32,M]. Its normalized tilted centered
characteristic function D_(M,a)(t) is on the grid Delta.
Keep the ACTUAL weights of these cutoffs conditional on the good
event. All good paths have j_0>=1.

## 2. New recurrence bound: no difference-norm envelope needed

For coarse tilt R=u_0/v_0>1, write u=v_0^w, v=u_0^w, w=2^i.
At level i, the homogeneous mass of P_j at v/u is W_(j,i).
From the literal recurrence

P_j = J_j P_(j-1) + (1+X)^(2j) P_floor(j/2)(X^2),
J_j = sum_(h=0..L_j-1) X^(2h), L_j=2*lowbit(j),

the two positive masses are
A = ((v^(2L_j)-u^(2L_j))/(v^2-u^2)) W_(j-1,i),
B = (u+v)^(2j) W_(floor(j/2),i+1),
and W=A+B. The homogeneous degrees agree exactly.
Thus the normalized tilted characteristic modulus satisfies

U_(j,i) <= (A/W) U_(j-1,i)
       + (B/W) (1 - (4uv/(u+v)^2) sin^2(t w/(2N)))^j
                 U_(floor(j/2),i+1).

Here the jump modulus was bounded by 1, not replaced by an
unverified shape estimate. Set U_(0,i)=1 and iterate from the
deepest level and smaller j. For each frequency interval
[t/32,(t+1)/32], take upper bounds A/W, B/W and a lower
bound for sin^2 on the entire phase interval. The code uses
pi in [3141592653589793238,3141592653589793239]/10^18,
a lower distance d to the two adjacent multiples of pi
(or zero if the interval can cross a multiple),
and sin d >= d-d^3/6, 0<=d<=pi/2. Every multiplication and
division is outward-rounded on the denominator 10^18;
clamp the resulting upper bounds at 1.

Since prefixNumerator(M,a)=tailFactor(M,a) P_a, its normalized
modulus is <= U_(a,0) (the tail factor has nonnegative coefficients).
The maximum over N-32<=a<=2N-1 yields a single step-function
E(t) valid for ALL permitted coarse rows and cutoffs. This is an
actual positive-recursion envelope, not an assumed smoothness bound
or a finite sample of frequencies. It may be refined further by
including the exact normalized jump modulus or using row-specific
cutoff ranges.

## 3. Damped comparison on the actual fine path

For a centered tilted bit write T(a,b)=cosh(a+ib)/cosh(a),
a=tau delta/2,b=t delta/2. The reference at each cutoff is
T(tau Delta/2,t Delta/2)^(2M) sinc(t Delta/2)^6 D_(M,a)(t).
Let G be their mixture with the conditional good cutoff weights.
Let phi be the tilted characteristic function of the actual F.
For every |t|<=T0=2N,

|phi-G| <= E(t) exp(-t^2/(12N)) L(t) + 2*10^-15,       (1)

where
L(t) = Delta^2(.26 t^2+.52 tau |t|)
 + (tau |t|/2+t^2/4)(Delta^2+2/H)
 + .3 Delta^2 t^2+t^2/(4H^2)+tau |t|/(2H^2)
 + (3/28) Delta^3 ((tau+|t|)^4-tau^4).

We use #136's elementary complex-log comparison, not its finite
certificate: T(2a,2b)-T(a,b)^2=(T(a,b)^2-1)/cosh(2a),
|T(a,b)^2-1|<=(1+a^2)b^2+2|ab|. Telescope the lag replacements,
with E l_i<=3.1 and sum delta_i^2<=Delta^2/3. Removing q<=2
unit factors costs at most t^2/(4H^2)+tau|t|/(2H^2).

NEW: the top fine level on every good path retains at least
2m_(s-1)-128 >=3N stride-delta_(s-1) factors, including in each
single lag-replacement telescope summand. If that level itself
is being changed, these factors are the unchanged original
unit factors. If another level is changed, the same count
survives. The q unit deletions occur at a different level
(s>=10). On |t|<=2N, its |b|<=1/2, |a|<=1/64, and
|T|^2=1-sech(a)^2 sin^2 b gives |T|<=exp(-.45 b^2):
sin b>=b(1-b^2/6)>=23b/24 and cosh(a)<=1001/1000.
Consequently all these lag and unit-deletion telescope errors
retain exp(-t^2/(12N)), since 3*.45/16>1/12.

For the zero-lag fine to coarse-binomial comparison, the
complex logarithm bound from #136 is valid on |Im v|<=1,
|Re v|<=1/32: |cosh v|>=1/2 and |sinh v|<=cosh(1/32)|v|,
so |tanh v|<=(21/10)|v|. Integrating (tanh v-v)'=-tanh(v)^2
and then vertically yields
|log cosh(a+ib)-log cosh(a)-(iab-b^2/2)|
 <= (3/8)((|a|+|b|)^4-|a|^4).
The quadratic variance difference is <=Delta^2+2/H;
sum m_i delta_i^4<=2 Delta^3/7 and M Delta^4<=2 Delta^3.
These give the remaining terms of L, including the unbiased
sinc smoothing cost <=.3 Delta^2 t^2.
Both log sums have real part <=-t^2/(12N): for the fine
sum use its top level; for the coarse binomial use M>=N,
sin b>=5b/6, cosh(a)<=cosh(1/32).
The complex exponential is Lipschitz with this damping on the
line segment between the log sums, by integrating its derivative.
The same damping pays the sinc factor error. Average on the
good event using UNconditional lag moments; removal of the bad
event and renormalization cost <=2*10^-15. This proves (1).

The same high-frequency proof as #136 Section 5 works with
cosh(1/64)<=1001/1000 in place of cosh(1/128):
for T0<=|t|<=pi H, |phi|<=100 exp(-|t|/8).
For T0<=|t|<=4H/3 choose a fine dyadic stride with phase
theta in [2/3,4/3]; the moment bound at r<=81/49 gives the
estimate with log |T|<=-theta^2/10. For larger t use the
unit stride and sin^2(theta/2)/cosh(a)^2>=3/8;
log |T|<=-57/256, and the same moment payment.
For the reference in its fundamental period,
|G|<=exp(-t^2/(11N)); outside T0 this is bounded by
exp(-4N/11-(|t|-T0)/3).
On nonfundamental periods t=u+2pi N j, |u|<=pi N,
the sinc factor costs <=|u/t|^6. Hence for r=0,1,2
the FULL two-sided alias integral with weight |t|^r is <=
6/(3N)^(6-r) times
[integral_0^T0 u^6 E(u) du
 + exp(-4N/11) sum_(j=0..6) choose(6,j)T0^(6-j) j! 3^(j+1)].
This uses pi>3, the two-sided inverse odd-power sum <3 and
the factor 2 for integrating both signs of u.

## 4. New linear curvature test and common multiplier

Let h_j be the actual mass-normalized tilted coefficients
of F and b=H h_k, d=H^2(h_(k+1)-h_(k-1))/2,
e=H^3(h_(k-1)-2h_k+h_(k+1)).
Let g be the continuous reference density. For a single real a
fixed throughout one knot interval and for ALL coarse cutoff
and Bernstein controls, define

L_a(b,d,e)=2a d-a^2 b-e.

If b>0 then
(d/b)^2-e/b = (d/b-a)^2 + L_a(b,d,e)/b.
The linear expression survives arbitrary positive mixtures
without any independent score range or variance penalty.

Even more importantly, compare L_a directly by Fourier
inversion instead of bounding d separately:
its lattice multiplier has real part A-a^2 and imaginary
part -2a B, A=2H^2(1-cos(t/H)), B=H sin(t/H).
As B^2<=A<=t^2,
(A-a^2)^2+4a^2 B^2 <= (A+a^2)^2 <= (t^2+a^2)^2.
The continuous multiplier has modulus t^2+a^2 exactly.
Their difference has modulus <=
t^4/(12H^2)+|a| |t|^3/(3H^2)
<= t^4/(4H^2)+a^2 t^2/(6H^2).
Thus the scalar upper bounds e0,e2 below pay simultaneously

|b-g|<=e0, |e-g''|<=e2,
|L_a(b,d,e)-L_a(g,g',g'')|<=e2+a^2 e0.

In particular there is NO 2|a| times independent first-derivative
error. The correction also covers the separate second difference.

For each 1/32 step [l,u], multiply the outward E by
u^r L(u) times 1/sum_(j=0..12)(l^2/(12N))^j/j!.
Add 2epsilon T0^(r+1)/(r+1), the high-frequency integrals above,
all aliases, and the multiplier differences from the preceding
paragraph (r=0: I_2/(6H^2), r=2: I_4/(4H^2), where
I_j upper bounds integral_0^T0 t^j E(t)dt). Divide by 3
(pi>3, overcounting the full alias integral), add 2*10^-12
for numerical control rounding. All arithmetic uses rational
upper bounds; exp(-y) is bounded above by the reciprocal of
the first 200 terms of the exponential series at y.
At H>=2^18 the computed upper bounds fit in these rational
budgets (decimals here exact):

N  R       tau<=    e0         e2
128 33/32   4       .00133     .0314
128 67/64   6       .0024      .065
256 33/32   8       .0008      .0193
256 67/64   12      .00165     .0521

## 5. Entire closed interval certificate, all carry patterns

The reference spline is the six-uniform B-spline of #134/#136.
For each M, cutoff a and knot interval [j/N,(j+1)/N],
the triple (g,g',g'') is a convex combination of six degree-five
Bernstein control triples computed from the actual tilted
(1+X)^(2M) prefixNumerator(M,a) coefficients. The same Bernstein
basis is used for all three coordinates by degree elevation.
Explicit formula:
B6(y)=sum_(v=0..6)(-1)^v choose(6,v)(y+3-v)_+^5/120.
Its derivatives and the Bernstein formula are in the reproducer.

Choose the fixed a-score (not the cutoff index) as the downward
rounded derivative/density ratio of the first control of the
full cutoff, denominator Q=10^5. For each of the 33*6 controls
use the same score. Let b_i,d_i,e_i be its rounded control
coordinates; the scale for these integer coordinates is
DEN=120*10^23. Using the above budgets the code computes

slack = 2*a*d_i-a^2*b_i-e_i-(e2+a^2*e0)

with exact integer scaling (both error terms rounded UP).
Verify b_i-e0>0, slack>=.01*(b_i+e0), and
(|e_i|+e2)/(b_i-e0)<=1000. In the successful ranges, the
actual minimum slack/(b_i+e0) is >1.32 (not merely .01),
and maximum second ratio <100. This stronger conclusion follows
from the logged outward integer minima/maxima, and is asserted
in the reproducer. For any convex combination, linearity gives
L_a(b,d,e)>=(13/10)b and |e|<=100b. In particular
H^2(1-h_(k-1)h_(k+1)/h_k^2)
 = (d/b)^2-e/b-(e/b)^2/(4H^2)
 >= 13/10-10000/(4H^2)>1.
The tilt cancels exactly in the coefficient ratio.
The center is c-q/2 and reflection gives the other side.
No signed quotient, mixed-slope condition, or lower-row shape
hypothesis is needed.

The polynomial packing uses GMP integers and a field width
large enough for the entire coefficient sum (checked for
the recurrence rows). For tilted probabilities use geometric
weights starting at WS=10^60, recurring with downward integer
rounding of multiplication by R. Their relative error is
<=1/(WS*(R-1)). Compute the normalization independently by
the homogeneous mass recurrence and round it down on the same
scale. Since every actual mass >=1, the relative error is
<=1/WS. Coarse probabilities rounded downward at 10^23
therefore differ by <=2/10^23. The integer control weights
from B6 and its first two derivatives are scaled by N^(r+1)/120;
the resulting control-coordinate errors are <10^-15 and
<2*10^-12(1+a^2) in the linear expression for |a|<=10.
These are charged in the above budgets. The C++ certificate was
rerun with -fsanitize=undefined -fno-sanitize-recover=all
and explicit probability range and count checks.

Executed closed-interval results, each row range is half-open,
each knot index interval is [begin,end), with endpoint included
in the final Bernstein interval. min is floor(Q^2*slack/(b_i+e0));
maxsecond is ceil(1000*(|e_i|+e2)/(b_i-e0)).

N R     M range  knot range    controls  min          maxsecond
256 33/32 256:272 1024:1248     709632    54885411344  67978
256 33/32 272:288 1024:1248     709632    52500915949  57923
256 33/32 288:304 1024:1248     709632    47005972654  33641
256 33/32 304:320 1024:1248     709632    46349324574  29110
128 67/64 160:192 512:624       709632    25199774053  21882
128 33/32 192:224 512:640       811008    16076346261   5821
128 33/32 224:256 512:640       811008    13585813542   1966
256 67/64 256:272 1248:1340     291456    79478326109  90744
256 67/64 272:288 1248:1358     348480    53835389380  92726
256 67/64 288:304 1248:1408     506880    13218271052  97366
256 67/64 304:320 1248:1420     544896    15845363708  90110

All expected controls passed, no uncovered interval in these
ranges; the adjacent ranges overlap exactly at their endpoint.
This is an infinite-row mathematical certificate, not a finite
scan of n, but the analytic and finite-certificate assembly
has NOT been Lean-formalized. See companion reproducer.

## 6. Remaining obligations

The literal positive-core reduction of #86 still requires a
global relative margin and finite coverage with its exact
partition-count bound. #141 extends the central bands in other
mantissas; #142/#143 improve the noncentral saddle, but their
source-level analysis is not kernel-certified either. The gap
between the resulting bands persists. In particular no terminal
theorem is available, and success of a note-only/elementary
module CI is not verification of this Fourier argument.

Local lean/lake/elan/gh and direct git DNS were unavailable.
Connector-equivalent board/branch operations were used.
The new module contains only the linear curvature and
multiplier algebra proof candidates, not the source-level
analytic proof. No protected or existing files changed.
Next: implement exact normalized jump modulus and row-specific
envelopes, strengthen the saddle-to-shoulder overlap, and
formalize the literal path identity, Fourier estimates and
certificate in Lean. Run the pinned
python3 scripts/check_research.py --base origin/main
before any merge. Keep root #1 open.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
