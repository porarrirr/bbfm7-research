# Quadratic edge payment by the actual shifted binomial second differences

Root #1; refs #35, #76, #86, #105, #137, #139, #146, #148, #149, #151.
Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Status: mathematical partial proof candidate with exact arithmetic evidence.
The full source-level theorem is NOT Lean-formalized or kernel-verified.
No claim of a terminal proof or refutation.

## 1. New all-parameter edge result

Put P_m=numB(2m), c=center(2m), and C_m=core m in the positive
identity P_m=zeroBlock(2m)+(1+X)^2 C_m of #86. The new bound is

    k>=1, m>=8(k+2)^2
    => C_m[k]>0,
       1-C_m[k-1] C_m[k+1]/C_m[k]^2 >= 1/(6(k+2)).      (Q)

This is an unconditional quadratic edge, not the cubic condition
m-1>=32(k+2)^3 of #139 or the improved cubic condition in #148.
It works for the literal positive core, without a previous-row
LC/PC hypothesis, mixed-slope test, or reverse variation bound.
The key is to pay the *signed tilted second difference* of each
higher-stride contribution, rather than to discard its middle
coefficient and pay its two neighbors separately. The resulting
adverse payment is bounded by a squared binomial score.

Combined at the mathematical level with the complementary saddle
claims in #146, #148, #149, #151, this supplies relative margin
>=1/(60m^2) in the entire lower noncentral prefix k<=c-(19/2)m
for all m>=20480, and by reflection on the upper counterpart.
This improves the large finite threshold of the outer-region
arguments. It does NOT close the central shoulder, and the central
certificates themselves have separate row thresholds.

## 2. Exact core expansion and shifted coefficient envelope

Unroll the positive recurrence of #86, using the exact jump
geometric factor and numB(j) in the smoothing term:

    C_m = sum_(j=1..m) (1+X)^(2j-2) Q_(m,j)(X^2),
    Q_(m,j)(Y)=numB(j)(Y) prod_(i=j..m-1) uniform(jumpLength(i))(Y).

In this formula each uniform has constant and degree-one coefficient
one; if a trivial uniform occurs its degree-one coefficient is zero,
which only strengthens the following bound. Set s=j-1, M=m-1,
w_s=b(s+1)>0, and d_(s,l)=[Y^l]Q_(m,s+1). Thus

    d_(s,0)=w_s,
    0<=d_(s,l)<=w_s (2m)^l,
    0<=d_(s,1)<=m w_s.                                    (1)

For the middle inequality, each literal partition summand of
numB(j) has at most sum_(r>=0) floor(j/2^r)<=2j factors,
all with coefficients zero or one. The product of m-j uniforms
adds at most m-j further such factors. The number of weak
compositions of l among at most 2m factors is at most (2m)^l
(map words of length l to their histograms). At degree one only
unit-stride factors can contribute; there are at most j of these
in numB(j), and at most m-j from the uniforms. Sum over the
b(j) genuine partition summands. This proves (1).

Write A=2M+1=2m-1 and define, with all negative indices zero,

    L_r=sum_(s=0..M) w_s choose(2s,r),
    D_r=L_r+L_(r-1)/2,
    H_(l,r)=sum_(s=0..M) d_(s,l) choose(2s,r-2l).

Then C_m[r]=L_r+sum_(l>=1) H_(l,r). Each coefficient is a
finite sum. Introduce nonnegative monotone weights on the FULL
integer interval a=0..A by W_a=w_floor(a/2). Pascal's identity
gives exactly

    2D_r=sum_(a=0..A) W_a choose(a,r).

The normalized moments

    B_r=choose(A+1,r+1), d_r=D_r/B_r

are nonnegative, nondecreasing and arithmetically concave over
0<=r<=A (for the internal triples). Indeed discrete Abel summation
and hockey-stick express d_r as half of the positive increment
mixture of 1-choose(i,r+1)/choose(A+1,r+1). Each tail ratio is
nonincreasing and convex, by its two consecutive choose ratios.
This is precisely the generic normalizedMoment_concave result
in the verified #105 binomial-moment chain (head
3c5554930c84434e416e120d9f04f24dc0f4d6c6), plus the elementary
monotonicity of the same tail ratios. Neither #105 nor #86 is
silently presumed merged into main.

## 3. Choose a tilt with a direct arithmetic curvature surplus

Fix K=k+2, assume m>=8K^2, and set

    z=(k+1)/(A+1-k),   y=2m z^2.

Then 0<z<=1/(16K), 0<y<=1/16. In fact
k/(2m)<=1/K, so (k+1)/(1-k/(2m))<=K, and use 2m>=16K^2.
For every 0<=r<=k, D_(r-1)<=z D_r (negative indices zero):
both the binomial ratio and the monotonicity of d_r give it.

For any row G let

    adverse(G)=G[k-1]/z+z G[k+1]-2 G[k].

Since z B_(k+1)/B_k <=(k+1)/(k+2) and
B_(k-1)/z=B_k, the arithmetic concavity and monotonicity of d_r
give

    adverse(D) <= -D_k/K.

We do NOT need to choose the square root of the exact D ratios.
The subtraction L=D-L_(.-1)/2 costs at most L_(k-1)<=z D_k.
This part of the error is O(k/m), not O(k^2/m).

For each l>=1 put r=2l, t=k-r, and let cap_l=m for l=1
and cap_l=(2m)^l for l>=2. Positivity, (1) and the iterated
D ratio give the crude bound

    adverse(H_l) <= 2 cap_l z^r D_k.                       (2)

For t=-1 only the forward term contributes and for t<=-2
the triple is zero. For t>=0 the bound follows by dropping
the middle and applying L_(t+-1)<=D_(t+-1). We will use (2)
only for the far shifts or where the refined bound is larger.

## 4. The essential squared adverse score

For t>=1, write a=2s, and let A0=choose(a,t-1),
B0=choose(a,t), C0=choose(a,t+1). If a>=t-1 define
X=z(a-t+1)/t. The exact adjacent binomial recurrence gives

    z B0=X A0,    z^2 C0<=X^2 A0.

This holds at a=t-1, including the zero middle and right.
For a<t-1 all three coefficients vanish. Consequently

    A0/z+z C0-2 B0 <= (A0/z)(X-1)^2.                   (3)

No sign assumption on the adverse expression is made. This
identity is the new payment: the apparent first-order perturbation
from a small higher-stride contribution is actually a squared
score (plus a favorable local curvature term discarded in (3)).

Let J=A-a>=0. Since z(A+1-k)=k+1,

    X-1 = ((r+1)+zr-zJ)/t,
    (X-1)^2 <= ((1+z)^2(r+1)^2+z^2 J^2)/t^2.           (4)

The square inequality follows by deleting the nonpositive
cross term between two nonnegative quantities.

We need the ACTUAL monotone binomial posterior lag moment,
not a maximum over the whole row. For u=t-1, the probability
on a=0..A proportional to choose(a,u) W_a stochastically
dominates the same law with W_a=1. In particular its expectation
of (A-a+1)^2 is at most the unweighted one: expanding the
covariance as a double sum proves the sign because W_a is
increasing and (A-a+1)^2 is decreasing.

For the unweighted law the exact Vandermonde sum

    sum_(a=0..A) choose(a,u) choose(A-a,h)
       = choose(A+1,u+h+1)

follows by choosing u+h+1 items and distinguishing the
(u+1)st item. It gives

    E J=(A-u)/(u+2),
    E[J(J-1)]=2(A-u)(A-u-1)/((u+2)(u+3)).

As A+1>=4(t+1), we obtain

    E[(J+1)^2]
      <= 2(A+1)^2/((t+1)(t+2))+3(A+1)/(t+1)+1
      <= 3(A+1)^2/(t+1)^2.

The sum over even a is at most the full nonnegative sum.
Using its mass 2D_(t-1), therefore,

    sum_s w_s choose(2s,t-1)(A-2s)^2
      <= 6 D_(t-1)(A+1)^2/(t+1)^2.                    (5)

Multiply (3)-(4) by the actual d_(s,l) and use (1), (5)
and L_(t-1)<=D_(t-1). Note that
z(A+1)=k+1+kz<=(17/16)(k+1), and
D_(t-1)/(z D_k)<=z^r. This yields the refined budget

    adverse(H_l)/D_k <= cap_l z^r T(k,l),               (6)
    T(k,l)=(17/16)^2 [
          (2l+1)^2/t^2 + 6(k+1)^2/(t^2(t+1)^2)].

Use min(2,T) where t>=1 and 2 otherwise, by (2).
The cap_l z^r is at most y/2 for l=1, y^l otherwise.
This is a bound on the literal core polynomial; we did not
replace its higher-stride weights by hypothetical constant
weights or require them to be monotone.

## 5. Uniform quadratic budget

For 1<=k<=25 use the exact finite scalar inequalities

    1-1/16-(k+2) sum_(l=1..floor((k+1)/2))
      (1/16)^l * min(2,T(k,l)) / (2 if l=1 else 1) >= 1/4,

where min(2,T) means 2 if t<=0.
The accompanying rational script checks all 25 inequalities;
the minimum left side is 905/2048 >1/4. This is a bounded
scalar budget over k, not a finite source-row scan.

For all k>=26, when l<=k/4 we have t>=k/2 and

    T(k,l) <= (17/16)^2 [4(2l+1)^2+96]/k^2.

At Y=1/16, summing over all l>=1, and even ignoring the
improved l=1 cap, gives <11/k^2, since

    (17/16)^2 [4Y(9-2Y+Y^2)/(1-Y)^3+96Y/(1-Y)]
       =2217497/216000 <11.

For l>k/4 the crude geometric tail is <=1/k^2. Indeed,
if n=floor(k/4)>=1, then k<=4n+3 and

    k^2*2Y^(n+1)/(1-Y)
       <=3(4n+3)^2/16^(n+1) <1.

The last expression is <1 at n=1 and decreases with n.
Thus the entire higher-stride payment is <=12/k^2,
which is <=1/(2K) for k>=26. Together with z<=1/(16K),
the direct arithmetic curvature of the actual core satisfies,
for every k>=1 under the quadratic hypothesis,

    -adverse(C_m) >= D_k/(4K).

Also by (1) and the D drop ratio,
C_m[k]<=D_k sum_(l>=0)y^l<= (16/15)D_k.
The middle is positive from the top binomial term.
Hence

    C_m[k-1]/z+z C_m[k+1] <= (2-1/(5K)) C_m[k].

The tilted neighbors are nonnegative. AM-GM gives
C_m[k-1]C_m[k+1]/C_m[k]^2 <=(1-1/(10K))^2
<=1-1/(6K). This proves (Q) at the mathematical level.

## 6. Finite bridge with the concurrently developed bulk results

The following is a composition of mathematical candidates,
not a claim to have integrated or kernel-verified those PRs.

Take m>=20480. In the full-path reference saddle law of #126,
the reference mean mu(lambda) decreases continuously from c
to zero, with derivative -V and V<=m^2. Use the interval
lambda in [1024/m, log(m/20)].

* If lambda<=1, N=m lambda>=1024; #151 gives margin 1/(10V).
* If lambda>=1 and z>=1/8, N=mz>=2560, use #151.
* If 1/128<=z<=1/8, N>=160. Use #148 for 160<=N<=512
  and #151 for N>=512.
* If 1/256<=z<=1/128, N>=80. Use #146 for N<=512
  and #151 above it. The #146 margin is >=1/(32m^2).
* If z<=1/256, N>=20. Use #151's very-small-z theorem
  for N<=512 and its ordinary large-tilt theorem above it.

At z=20/m, the reference mean <=40/(1-20/m)<41.
Thus all integer k>=41 up to mu(1024/m) are covered.
For the upper end use the shifted mean mu(lambda)-5/lambda
from #149, on lambda in [384/m,1024/m]. Its entire
parameter interval satisfies lambda<=1/8, 384<=N<=8192.
At the upper lambda endpoint the shifted mean is below
mu(1024/m), so there is overlap with the preceding region.
At the lower lambda endpoint the deficit is <(19/2)m by
the explicit #149 dyadic sum. Continuity alone is enough
for the intermediate value theorem; no monotonicity of
the shifted mean is presumed. #149 provides margin 1/(60V).

Finally k<=40 is covered by (Q), because
8*42^2=14112<=20480. k=0 is immediate by zero padding.
Hence all indices 0<=k<=c-(19/2)m of the actual positive
core have relative margin >=1/(60m^2) at the stated row
threshold, with reflection about c-1 for the right side.

The heads used are #146 (discrete posterior), #148
47184a2e3e4d857c8039ba405c19b89f5e38b8da, #149
8fb4df0639284720e446e92695bbd0cee3fc3230, and #151
d7a2b01c4afe89e0da51605c242874425572e2cb. Their source-level
analytic theorems are not Lean-certified. The older #149
paper-level combination used m>=2^19; the present improvement
is to the actual low-degree barrier by a quadratic bound
and complementary tilted intervals. No source merge is claimed.

An independent improvement to the count absorption in #86:
choose multiplicities of 2,4,8,16 independently up to
floor(m/4),floor(m/8),floor(m/16),floor(m/32), respectively,
and fill the remaining weight of 2m with ones. These are
distinct binary partitions because each of the four nonunit
multiplicities is recoverable. Their total nonunit weight is
<=2m. Therefore

    b(2m) >= prod_(r=2..5)(floor(m/2^r)+1)
           >= m^4/16384.

In particular b(2m)>=1600m^2 for m>=5120, so the actual
count-dominates-zeroBlock theorem of #86 would absorb a
GLOBAL core margin 1/(200m^2) at a much smaller explicit
threshold. This does not supply that global core margin;
the shoulder remains open.

## 7. Exact diagnostics and scope

The companion script verifies the 25 exact rational small-k
budgets and geometric constant, and independently checks 76
actual source/core integer triples in the domain m>=8(k+2)^2
at rows up to m=8192. The recurrence uses numB(j)=numB(2 floor(j/2)),
including odd j; no extra (1+X) factor is introduced.
No finite scan is used as an all-parameter proof.

The Lean module BBFM7QuadraticEdgePayment.lean contains the
literal choose adverse-square inequality, its finite weighted
sum, final scalar margin, and a separate centered-lag variance
algebra used by the accompanying saddle investigation. It is
a candidate and does not formalize the complete source proof.

Remaining frontier: for large m the mathematical central
claims #140/#141 and the present noncentral result still leave
the shoulder between max(11H/2,4m) and (19/2)m, H the dyadic
scale, with the exact centers accounted for; central claims
also have their own m thresholds. Finite rows, complete analytic
Lean formalization and independent peer review remain. No
terminal theorem, new axiom, protected or existing source
modification. Local lean/lake/elan/gh unavailable, direct
git DNS failed. GitHub connector equivalents used for board
and commits. Run the pinned python3 scripts/check_research.py
--base origin/main on the new PR head before any merge.
Keep root #1 open.

## 8. Concurrent improvements checked immediately before submission

#154 (head e9e73163404ebb52965f93132ce27af95b6a601f) gives a paper-level
actual-mean margin 1/(128V) for 272<=N=m lambda<=8192 and lambda<=1/8,
with its low endpoint reaching c-8.81m. At N=1024 its actual mean
is <= the reference mean used by #151; for m>=20480 the entire
interval 272<=N<=1024 meets lambda<=1/8. Thus using #154 instead of
#149 in Section 6 extends the combined outer prefix through c-8.81m
for m>=20480 with margin >=1/(128m^2).

#155 (head 3f6ddee52f2eee691b2545324855d2542799cf79) gives a candidate
shifted-reference margin 1/(60V) for 224<=N<=4096, lambda<=1/128,
k=mu-(7/2)/lambda. For m>=65536 we can use 224<=N<=512.
At N=512 its shifted mean is below the #149 shifted mean at N=384:
the reference-mean decrease from 384 to 512 exceeds
5m/384-(7/2)m/512, since for the dyadic stride w in
[m/1024,m/512] the reference variance contribution alone is
2 floor(m/w) w^2 v(lambda w) >= (m^2/1024)*(1/3-1/1536)
over 384<=N<=512 (here v(lambda w)>1/6). Integration over
128/m already gives a deficit increase >0.04m. At N=224
#155's endpoint reaches c-(35/4)m. Continuity supplies overlap,
so the combined outer prefix extends through c-(35/4)m for
m>=65536 with margin >=1/(60m^2), using the original #149
bridge rather than #154. The centered-lag estimate in the
separate note was independently explored, but #153/#154
now give overlapping and stronger saddle results.

All of these combined claims are conditional on the mathematical
correctness of the cited, not yet source-level Lean-formalized
analytic arguments. Neither the central shoulder nor the full
finite bridge is closed. No integration of other PR code is made.
