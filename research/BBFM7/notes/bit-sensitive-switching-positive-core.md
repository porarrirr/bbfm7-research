# Bit-sensitive switching, central transfer, and the actual positive core

Root #1; related #35, #76, #105, #126, #131, #133, #134, and the positive-core
terminal reduction in #86. Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

**Status:** partial mathematical research. The independently proved
weighted row bound, weighted switching estimate and central mass lower
bound below use the exact path identity, not any LC/PC induction hypothesis.
The noncentral core and cap results additionally use the paper-level
uniform Fourier estimates in #126 (not kernel-verified). The central
cap application uses the finite spline certificate in #134 (also not
kernel-verified). No terminal theorem is claimed. The companion Lean
module is a candidate for the exact rational finite-row estimate and
cap algebra, not a formalization of the analytic results.

## 1. Bit-sensitive positive-prefix contraction

Write P_m=numB(2m)=A_m+B_m, with A_m=jump(m-1)P_(m-1) and
B_m=(1+X)^(2m)P_floor(m/2)(X^2). Put w_i=2^i,
m_i=floor(m/w_i), d=floor(log2 m), l_i=m_i-j_i, b_i=m_i mod 2.
The verified two-level source identity of #105 iterates to the exact
sum over all paths with 0<=l_i<=m_i and l_i<=2l_(i+1)+b_i.
The individual polynomial is

    product_i (1+X^w_i)^(2m_i-2l_i) (1+X^(2w_i))^l_i.

At X=1 the path weights are proportional to product_i 2^(-l_i).
The B family has l_0=0 and the A family l_0>0.

Set rho=8/9 and the positive-state potential psi:

    psi(1)=psi(2)=1, psi(3)=2/3, psi(4)=1/2,
    psi(a)=1/3 for a>=5.

For either bit b=0,1, the following holds for EVERY positive a:

    sum_{t>=1, a<=2t+b} 2^(-t) psi(t)
         <= rho (3/2)^b psi(a).                         (1)

The infinite tail from t=1,2,3,4 equals 85/96,37/96,13/96,5/96.
For t>=5 it is 2^(1-t)/3. These values follow by geometric summation.
For b=0: a<=2 permits the first tail; a=3,4 permits at most the second;
a>=5 permits at most the third. The respective budgets are at least
8/9, 4/9, 8/27. For b=1: a<=3 has budget at least 8/9 and
a>=4 has budget at least 4/9 and permits at most the second tail.
All truncations at m_(i+1) only reduce the left side.

Let C_i(a) denote the sum of continuation weights strictly after index i
given l_i=a. It is antitone in a because all allowed next states for
a larger a are a subset. The full unnormalized partition function W
has a stronger lower bound than C_i(0): fix l_i=0 and, for every
earlier j<i with b_j=1, independently choose l_j=0 or 1; for b_j=0
choose zero. All these prefixes are allowed. Hence

    W >= C_i(0) product_{j<i} (3/2)^b_j.

Meanwhile, iterate (1) starting with sum_{a>=1} 2^-a psi(a)<=1.
Use psi>=1/3 and C_i(l_i)<=C_i(0). For the law of P,

    Pr(l_0,...,l_i>0) <= 3 rho^i.                       (2)

There is also a weighted version needed for the characteristic
function. For i>=1 replace the final row estimate by

    sum_{t>=1} t 2^-t = 2 <= 6 psi(a).

The same denominator cancels all earlier bit factors and the last
one is >=1. Thus E[l_i 1_positivePrefix]<=6 rho^(i-1)<=7 rho^i.
For i=0 the numerator is at most 2 C_0(0), so the estimate holds as
well. In particular

    E_P[l_i 1_{l_0,...,l_i>0}] <= 7 rho^i.               (3)

This is stronger than a bound on the probability of a long positive
prefix alone: it permits weighting the first differing local kernel
by the actual lag.

## 2. Switch *each* suffix telescope term, not one whole truncation

For centered scale s=(frequency)*m, set theta=s/m and

    H_i(l)=cos(w_i theta/2)^(2m_i-2l) cos(w_i theta)^l,
    R_i=H_i(0).

All factors have absolute value at most 1. The identity
cos(2x)-cos(x)^2=-sin(x)^2 gives, by telescoping the l-th powers,

    |H_i(l)-R_i| <= l sin^2(w_i theta/2).

Expand product H_i minus product R_i exactly into the sum of

    T_i=(H_i(l_i)-R_i) product_{j<i} R_j product_{j>i} H_j(l_j).

Every T_i depends on the suffix starting at i, and is weighted
by sin^2(w_i theta/2), not merely by a constant.

Use the first-swappable-boundary involution of #133: on independently
drawn paths a in A and b in B, exchange their tails at the first
boundary j>=1 where both crossed edges are valid. This preserves
weights and initial classes, and the first swappable boundary remains
the same after exchange. If j<=i, the two values of T_i swap and the
signed difference cancels. On nonswappable prefixes through i,
a_j>b_j for all j<=i: otherwise the first crossing, with
a_(j-1)>b_(j-1) and a_j<=b_j, would allow both crossed edges.
Therefore a has a positive prefix and b_i<=a_i. Multiplying the
A-vs-B expectation by Pr_P(A), (3) gives

    |E_P T_i-E_B T_i| <= 14 rho^i sin^2(w_i theta/2).    (4)

This uses weighted mixing; no division by a possibly tiny mass
of A occurs. Summing (4), with sin^2 x<=x^2, gives

    |phi_P,m(s)-phi_B,m(s)| <=
         (7/2) s^2/m^2 sum_{i=0}^d (4 rho)^i
         < 5 s^2 rho^d <= 6 s^2 m^(-1/6).

The last step uses (9/8)^6>2 and 2^d<=m<2^(d+1).

The same bound can keep a Fourier envelope without taking the
geometric mean of the whole bound and a generic tail. For
4<=|s|<=m choose the largest w_j<=m/|s|. Both w_j and 2w_j
occur in the path. Their phases alpha=w_j|theta| belong to
[1/2,1] and [1,2] respectively. At the first level
min(sin^2(alpha/2),sin^2(alpha))>=alpha^2/9, at the second
it is >=alpha^2/16. This follows from sin x>=x-x^3/6 on
[0,1], and sin x>=1/2 on [1,2]. The number of factors at
either level is 2m_j-l_j>=m_j>=m/(2w_j).
Using |cos x|<=exp(-sin^2(x)/2), their absolute values are
at most exp(-|s|/72) and exp(-|s|/64). The same is true
of R_j. At least one of these levels differs from i.
Every T_i, on either path, thus contains a deterministic
factor bounded by exp(-|s|/72). It can be included in (4).

For m<=|s|<=pi*m, the unit-bit level has |cos(theta/2)|<=
cos(1/2)<=exp(-1/32). Under P the probability of l_0>m/2
is at most 2^(-floor(m/2)-1) by shifting the tail against
the antitone completion weight. On the complement at least
m unit bits remain; B always has 2m. Consequently the
difference is <=3 exp(-m/32)<=3 exp(-|s|/128).
For |s|<4 the previous unweighted estimate suffices.
Uniformly for m>=2 and |s|<=pi*m we obtain

    |phi_P,m(s)-phi_B,m(s)| <=
        12 s^2 exp(-|s|/128) m^(-1/6).                  (5)

Extend the characteristic functions by zero outside the
lattice inversion interval. Their inverse Fourier interpolants
therefore satisfy, for any nonnegative integer r,

    ||f_P,m^(r)-f_B,m^(r)||_infty
       <= (12/pi) (r+2)! 128^(r+3) m^(-1/6).            (6)

This improves the m^(-1/64) weighted transfer rate in #133 and
retains that rate through arbitrary binary carries and through
the two scaled derivatives. The proof does not rely on smaller-row
curvature. The constants are deliberately conservative: (6)
alone does NOT prove positive central curvature.

Let h=floor(m/2). The exact recurrence gives
phi_B,m(s)=cos(s/(2m))^(2m) phi_P,h(2h*s/m).
On the shared integration interval the difference from phi_P,h(s)
is at most (s^2/4+2|s|)/m, by the variance bound E|Y|<=2 for the
centered scaled P_h law. On the remaining interval it is bounded
by the same expression plus 1/m, since |s|>=m.
Combining with the uniform exponential tails (e.g. the derivation
above for the unshifted factors, or #133) gives an O_r(m^-1/2)
bound after Fourier integration. Thus floor-transfer
||f_P,m^(r)-f_P,h^(r)||=O_r(m^-1/6). The geometric sum over
successive floors is convergent, giving a better absolute-error
central certificate. No curvature certificate based on this
bound alone has yet passed.

## 3. An explicit central mass lower bound, independent of any saddle

Fix a real D>=0 and an integer L>=2D+4. Suppose m>=2^L.
Condition on ANY path. In the top L levels choose every Bernoulli
bit. The centered contribution of those levels is
sum_{i=d-L+1}^d m_i w_i, between L*m/2 and L*m.
The number of Bernoulli bits there is <=2 sum m_i<
4(2^L-1). Hence the conditional probability of the event is at
least 2^(-4(2^L-1)). The fine levels are conditionally independent
of that event and have centered variance at most
m sum_{i<d-L+1} w_i <= 2^(1-L)m^2. Chebyshev puts their sum
in [-m,m] with probability at least 1/2.

The centered law therefore puts mass at least

    eta_L=2^(-4(2^L-1)-1)

in [(L/2-1)m,(L+1)m], strictly outside D*m.
All laws P, A, B satisfy the same bound, since it holds on
each path. For symmetric unimodal P, A, B (the verified source
and summand shape results), comparison to that entire tail yields
the explicit pointwise lower bound

    m F[k]/F(1) >= eta_L/(L+2),   |k-c_m|<=D*m.           (7)

The number of grid points of the tail is <=(L+2)m, and its
coefficients are no larger than any coefficient in the central
strip. This argument needs neither the existential tilted saddle
in #126 nor source LC/PC. It is weak numerically but removes
a logical dependency of central derivative-to-ratio transfer
on that unverified analytic result. It is not a lower bound
on curvature. Do not apply unimodality to the core without
proof; the core can instead be compared to P by removal of
two unit factors on valid paths and the exponentially small
invalid mass, with the Fourier argument of #134.

## 4. Direct application to the positive core, including fixed edges

The exact positive core in #86 is C_m=(P_m-T_(2m))/(1+X)^2,
where T is the unique path j_0=0 (the all-ones partition).
All other paths have at least two unit bits. C_m is exactly the
sum of those paths with two unit bits deleted, with positive
coefficients and center c_m-1. There is NO signed inverse
Bernoulli remainder in this representation.

In #126's paper-level noncentral Fourier proof, q=2 on the
valid paths is precisely this positive core before the harmless
signed exceptional-path/correction step. In particular the
normalized ratio estimates and Turan limit (equation (8) of
that note) hold directly for C_m. At the common reference saddle

    gamma_C=1-C_m[k-1] C_m[k+1]/C_m[k]^2
             =(1+o(1))/V,

uniformly as the effective tilted parameter tends to infinity.
For its reference full-path variance,
V=sum_i 2m_i w_i^2 p_i(1-p_i)<= (m/2) sum_i w_i <=m^2.
It follows from the paper-level estimates of #126 that there
are K,D,M such that for every m>=M and K<=k<=c_m-D*m,
gamma_C>=1/(2m^2). This is the relative margin that the
positive-core terminal reduction of #86 actually requires,
not just strict LC or an estimate for a signed corrected quotient.

There is an independent fixed-index argument eliminating the
remaining constant-width edge in this asymptotic application.
For n=2m and a uniform binary partition of n, let a_1 count
ones and a_d count parts of dyadic size d>=2. Conditional on
the other counts and on a_1+d*a_d, the allowed a_d are exactly
0,...,floor((a_1+d*a_d)/d), uniformly. Thus
E(a_1-d*a_d)<d. Sum over dyadic d=2,...,2^floor(log2 n).
Using the total partition weight n yields

    (1+floor(log2 n)) E a_1 <= n + sum_d d <= 3n.

Hence E a_1/n tends to zero. The same holds conditional on
a_1>=2 (remove two ones bijectively to partitions of n-2);
conditional on a_1=0 it is trivial; excluding the all-ones
partition likewise changes the bound by a factor tending to
one, since b(n)>=m+1. For each fixed k the degree-k term
choosing k unit bits is binom(n-a_1-q,k) for q=0 or q=2.
All other terms choose at most k-1 bits from at most 2n
available bits, and are O_k(n^(k-1)). Averaging gives

    F[k]/F[0] ~ n^k/k!,    F=P,A,B,C, k fixed.

For C, q=2 and only the valid partitions are averaged.
Consequently gamma_C -> 1/(k+1) for each fixed k>=1.
Taking the maximum threshold over the finite set k<K, and
using the exact symmetry of C around c_m-1, extends the
polynomial relative margin to the entire noncentral region
(including both support edges). The proof uses no LC premise.

The #134 central spline certificate applies to the positive
core too: its q=2 valid-path law is exactly the core, and the
invalid-path and signed central-correction terms estimated there
are simply absent. With the same normalization P_m(1)/4
and errors, the center is c_m-1 and the central margin is
>1/(200 H^2) for |k-(c_m-1)|<=3H, H=2^floor(log2 m),
m>=2^14. This use is at the mathematical certificate level
only. Together these results identify the genuine missing
positive-core region: the shoulders between 3H and D*m,
plus the unverified explicit noncentral cutoff and finite rows.
The verified arbitrary-power partition count lower bound in #86
would eventually absorb a uniform O(m^2) margin across those
shoulders if established.

## 5. The exact PC total-cap inequality of #86, unconditionally in the bulk

This is a consequence of the uniform analytic estimates of #126,
not a new assumption of PC on either recurrence summand.
Set p=4m-1, u_F=F[k-1]/F[k], v_F=F[k+1]/F[k], and
D_p(u,v)=p+1-u-(1+(p-1)u)v. Set
v_A^*=(p+1-u_A)/(1+(p-1)u_A). For
w=A[k]/(A[k]+B[k]), the exact PCTotalCap p p of
BBFM7OneSidedRatio is equivalent to nonnegative slack for
the combined ratios with v_A replaced by v_A^*. All
denominators are positive. The exact identity is

    D_p(u_T,v_T^*)=(1-w)[D_p(u_B,v_B)
                +(p-1)w(u_A-u_B)(v_A^*-v_B)].          (8)

This is the full source cap, including the actual coefficients
of B; no independent strong mixed-PC claim is used.

Use the #126 common saddle with z=exp(-lambda), reference V.
The uniform estimates are

    u_F=z(1+o(V^-1/2)), v_F=z^-1(1+o(V^-1/2)),
    gamma_F=(1+o(1))/V,
    (1-u_F)(v_F-1)=(1+o(1))(1-z)^2/z,
    V<=2m z/(1-z)^2.

Since p=4m-1, these give D_B>c p/V and |D_A|=O(p/V).
Also pz tends to infinity in both tilt regimes used in #126.
Therefore |v_A^*-v_A|=|D_A|/(1+(p-1)u_A)=O(1/(zV)).
The difference u_A-u_B is z o(V^-1/2), and the difference
v_A^*-v_B is z^-1 o(V^-1/2). Their product is o(1/V).
Equation (8) is strictly positive for all sufficiently large
effective tilted parameters. This proves the literal
PCTotalCap p p unconditionally throughout the noncentral bulk
K<=k<=c_m-D*m, m>=M of the analytic argument, with existential
absolute constants.

At each fixed k>=1, Section 4 gives u_A,u_B~k/n,
v_A,v_B~n/(k+1), where n=2m. Hence
D_B~n/(k+1)>0, u_A-u_B=o(1/n), and v_A^*=O(n).
The mixed term in (8) is o(n), so all fixed low indices
satisfy the strict cap for sufficiently large rows as well.
These are statements about the cap itself, not conditional
recurrence steps. They do not establish a single explicit
cutoff for all rows.

The same calculation also covers the #134 central spline
certificate, for a conservative m>=2^18. In its notation,
x_F=d1/b, y_F=d2/b, score span S<=8, |x_F|<=4, |y_F|<=16,

    u_F=1-x_F/H+y_F/(2H^2), v_F=1+x_F/H+y_F/(2H^2),
    H^2 gamma_F > 2S^2+1/200.

We have |u_A-u_B|<=9/H and
(u_A-u_B)(v_A-v_B)>=-S^2/H^2 exactly (the second-difference
term has nonnegative sign). Moreover gamma_A<=32/H^2,
(1-u_A)(v_A-1)>=-64/H^4, and u_A>=1/2, giving
0<D_A<=32p/H^2+64/H^4 and |v_A^*-v_A|<=65/H^2.
The bracket in (8) is bounded below by

    p/H^2 (S^2+1/200 - 16/p - 585/H)>0

for H>=2^18. Thus the same literal cap holds throughout
that explicit central band, independently of smaller-row
curvature, at the mathematical rather than Lean level.
The shoulders not reached by #126/#134 remain open.

## 6. Exact audit of the reported literal mixed-slope failure

The root comment 7282199262 and earlier #86 report give m=2458,
k=14 and a ratio about 4.3349. This value does not reproduce
for the specific literal determinant in #105. The following
calculation uses the exact protected source recurrence truncated
to degree 15 (truncation is exact since all degrees are
nonnegative). The jump has 2*lowbit(m) terms of degrees
0,2,...,2*(2*lowbit(m)-1).

For the literal A,B triples at k=14 the calculation gives:

    A = [22513811748772562561547813329505219978936422961123904,
         7552942514821750292485701164005827192012617165995934464,
         2369539492361702197239419932988071106173622466827170475552]
    B = [199614302133868086066383393138126238788905754497440,
         70072106000995977060361020777701120227472498619046208,
         22957559412573394486953560305876032296892265554847641952]

Let (a,b,c),(d,e,f) be these triples. Exact integer comparisons:

    L=2*(a*e-d*b)*(f*b-c*e)
    R=b^2*(e^2-d*f)
    0<18*L<R<19*L.

So L/R=0.05508344952559519 approximately; the literal #105
inequality HOLDS here. The PC total cap with p=4m-1 also holds.
This does not assert that any differently normalized or stronger
mixed inequality holds: the claim should be distinguished by the
precise formula. It also does not establish the universal slope
inequality or refute the original target.

## 7. Exact reproducer and remaining goal

The separate reproducer checks the rational weighted transition
tails, 270 actual prefix probability/moment bounds and 324 actual
weighted telescope terms, plus the exact source determinant and
PC cap at (2458,14). These finite checks diagnose the new
argument; they are not the proof of the asymptotic claims.

Companion Lean candidate: Swarm/Contributions/BBFM7BinaryPrefixContraction.lean
contains finite_bit_row_budget and cap_mixture_identity.
The path expectation iteration, switching, explicit tail density
argument, Fourier inversion, core and cap applications remain
unformalized in Lean. Local lean/lake/elan/gh are not installed;
git clone failed DNS. Board and branch operations used the
GitHub connector rather than scripts/board.py. The pinned kernel
build and axiom audit must be run on a working checkout:
python3 scripts/check_research.py --base origin/main.

The precise next mathematical goal is a uniform positive relative
Turan lower bound for the actual positive core on the remaining
central shoulders (or direct source LC on the same interval),
with an explicit overlap with a quantitative noncentral saddle
cutoff. The fixed-index edge, weighted central mixing and the
literal cap are not substitutes for that missing margin.
The original Lean proposition is unchanged; keep #1 open.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
