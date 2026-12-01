# Direct tilted Fourier proof of the noncentral bulk, including actual mixed slope

Root #1; #35, #76. This is an **all-parameter mathematical partial proof**, not
a Lean-certified terminal result. It supersedes this attempt's earlier plan
to work only on special binary rows. It uses the verified exact two-level
identity from #105, but **no smaller-source LC, PC, reverse variation, block
closure or conditional growth assumption**. It does not use #110/#116 as
premises. The main new result leaves only a fixed linear-width central strip
at sufficiently large row sizes, rather than the unrestricted middle.

## 1. Result

Set P_m=numB(2m), c_m=center(2m),
A_m=jump(m-1) P_(m-1), B_m=(1+X)^(2m) P_floor(m/2)(X^2).
There exist absolute constants K,D,M such that, for every m>=M and every
integer K<=k<=c_m-D*m, the following hold:

1. The literal source P_m and BOTH literal corrected Bernoulli quotients
   R_1=residual(2m), R_2=secondResidual(2m), have positive middle
   coefficients and satisfy strict Turan inequality and
   PowerConcaveAt(p) for every real p>=3m.
2. The actual recurrence summands A_m,B_m satisfy the same estimates, and
   the literal mixed-slope inequality used by #105 holds strictly:

       2(A[k-1]B[k]-B[k-1]A[k]) (B[k+1]A[k]-A[k+1]B[k])
         < A[k]^2 (B[k]^2-B[k-1]B[k+1]).

   In particular this is not merely the fixed-u kernel inequality.
   The same mixed-slope statement holds for their first two formal
   Bernoulli quotients at these indices.
3. Combining with the verified cubic edge (and its small-index boundary
   lemmas), ordinary source LC and first-residual PC(4m+2) hold from
   the left edge through c_m-D*m for all sufficiently large m.
   The existing growing-edge slope result covers the fixed remaining
   low indices under its usual smaller-source doubled-PC premise.
   No new assertion is made about second-residual PC(2m-1).

Thus, among unbounded row sizes, only a central strip of width D*m
remains for the direct source LC and the residual PC relevant to the
doubled-PC route. The already proved/candidate central bands can be
removed from that strip separately. Since c_m=m log_2 m+O(m), the
unresolved relative width tends to zero as O(1/log m).
The constants are shown to exist uniformly; this note does not compute
a numerical cutoff, certify all smaller rows, or close the central strip.

## 2. Exact all-depth path expansion

Let w_i=2^i, m_i=floor(m/w_i), d=floor(log_2 m), and m_(d+1)=0.
A path is a sequence j_0,...,j_d with 0<=j_0<=m and
0<=j_i<=floor(j_(i-1)/2) for i>=1. Define l_i=m_i-j_i and l_(-1)=0.

Repeatedly use the verified sourceBlock_twoLevel theorem from #105:

    sourceBlock(m,j)
      = (1+X)^(2j) (1+X^2)^(m-j)
          prefixNumerator(m/2,j/2)(X^2).

Using prefixNumerator_eq_blocks, iterate until the row is zero. Exactly

    P_m(X)=sum_paths F_j(X),
    F_j(X)=product_(i=0..d)
           (1+X^w_i)^(2j_i) (1+X^(2w_i))^l_i.            (1)

There are no multiplicities omitted: every nested choice of j_i occurs
once. The A_m subfamily is precisely j_0<m; B_m is precisely j_0=m.
All paths have degree 2*c_m because the degree at each level is
2*m_i*w_i, and center_double gives c_m=sum_i m_i*w_i. In particular
the normalizing denominator is positive at any positive X.

The full path T_m=product_(i=0..d)(1+X^w_i)^(2m_i) (all l_i=0) is
used only as a reference for its mean and variance, not as an
approximation to the source polynomial or as an independent source.

For q=0,1,2 and any of F=P_m,A_m,B_m, use the formal coefficients of
F(X)/(1+X)^q. For F=P_m these are the coefficients of the literal
R_q below c_m, because the protected first residual identity and
secondResidual_identity give

    (1+X)^q R_q(X)=P_m(X)-centralCorrection(X), q=1,2,

where the correction is a monomial at c_m. Hence for k+1<c_m the
entire triple agrees. No global positivity of the formal A/B
quotient is needed.

## 3. Uniform geometric tails over all binary depths

Choose z=e^(-lambda), lambda>0, and define

    p_i = z^w_i/(1+z^w_i),  r_i = (1+z^(2w_i))/(1+z^w_i)^2
         = 1-2*p_i*(1-p_i) <= exp(-p_i).

Under the tilted distribution on paths, probability is proportional
to F_j(z), or equivalently to product_i r_i^l_i. This is true within
each of the three families P_m,A_m,B_m separately.

After earlier choices, the minimal allowed l_i is
L_i=m_i-floor(j_(i-1)/2) (i>=1), so 0<=L_i<=(l_(i-1)+1)/2.
At i=0 the minimum is zero for P, one for A, and B fixes l_0=0.
The partition function C_i(l) of later choices is nonnegative
and nonincreasing in l: increasing l decreases the next cutoff and
removes paths with nonnegative weight. Thus, conditionally on the past,

    Pr(l_i>=L_i+s)
      = [sum_(l>=L_i+s) r_i^l C_i(l)]/[sum_(l>=L_i) r_i^l C_i(l)]
      <= r_i^s.                                           (2)

This follows simply by shifting the numerator by s and using
C_i(l+s)<=C_i(l). For the fixed B top choice it is trivial.
Let E_i=l_i-L_i, Y_i=p_i E_i. Then Pr(Y_i>t | past)<=e^(-t)
for real t>=0, by taking s=floor(t/p_i)+1. In particular
E[Y_i]<=1 and E[exp(Y_i/2)]<=2 (integrate the tail).

Because p_i<=p_(i-1) and p_i<=1/2, the lag recursion gives

    p_i l_i <= 1 + sum_(a=0..i) 2^(-(i-a)) Y_a.

The weights on the right sum to <2. Jensen's inequality with
weights 2^(-(i-a)-1) and the remaining weight at zero gives

    E[p_i l_i] <=3,
    E[exp(p_i l_i/4)] <= 2 exp(1/4)<3,
    Pr(p_i l_i>=t) <= 3 exp(-t/4).                         (3)

All estimates are uniform in row, parity, depth, tilt, and family.
This is the crucial source-specific estimate; a mixture of arbitrary
symmetric unimodal lower blocks need not satisfy it.

## 4. Uniform saddle scale and path perturbation

Conditional on a path, the normalized tilted coefficient array
z^k F_j[k]/F_j(z) is the distribution of a sum of independent
Bernoulli bits at strides w_i. Their success probabilities are p_i.
At level i the bit count is

    n_i=2j_i+l_(i-1) (0<=i<=d), n_(d+1)=l_d.

For all these i, n_i<=5m/w_i (for the final stride use w_(d+1)<=2m).
Let mu and V be the mean and variance of the reference T_m:

    mu=sum_(i<=d) 2m_i w_i p_i,
    V =sum_(i<=d) 2m_i w_i^2 p_i(1-p_i).

Define the effective large parameter N by

    N=m*lambda  if 0<lambda<=1,
    N=m*exp(-lambda) if lambda>=1.

Either definition at lambda=1 works. All the asymptotics below
are **uniform as N tends to infinity**: m may grow arbitrarily
fast compared with N. In particular this is stronger than taking
a fixed z or requiring N>>log(m)^c.

For lambda<=1, put w_*=largest power of two <=1/lambda.
When N>=2 it is within the source levels, w_*>=1/(2lambda),
m_*>=m/(2w_*), and p_*>=1/(1+e). This gives V>=c m/lambda.
The upper bound follows from
V<=2m sum_i w_i e^(-lambda w_i) <= C m/lambda: the sum below
w_* is geometric in w_i and the terms above it are bounded by
a convergent series of the form sum_(j>=0)2^j exp(-2^(j-1)).
For lambda>=1, the unit-bit contribution is >=c m z and
sum_i w_i z^w_i<=sum_(w>=1) w z^w=z/(1-z)^2<=C z. Thus

    V asymp m/lambda=m^2/N   (lambda<=1),
    V asymp N               (lambda>=1).                (4)

Here and below c,C denote positive absolute constants whose exact
values may change between lines. In particular V->infinity.

For any path, relative to T_m the i-th lag replaces 2*l_i bits of
stride w_i by l_i bits of stride 2w_i. Hence for its mean mu_j and
variance V_j,

    0<=mu-mu_j=sum_i 2w_i l_i(p_i-p_(i+1)),
    |V-V_j|<=6 sum_i w_i^2 l_i p_i.                       (5)

The same estimates up to additive constants apply when removing
q<=2 unit bits from a valid path.

Take W=10 log(N)/lambda for lambda<=1 and
W=1+10 log(N)/lambda for lambda>=1. We may restrict to N large.
At w_i<=W, (3) and the geometric sums of w_i and w_i^2 give
expected bounds O(W), O(W^2) for (5). At higher strides use
l_i<=m/w_i and p_i<=exp(-lambda w_i). For a dyadic stride tail,
the sums of exp(-lambda w), w*exp(-lambda w), and
w^(-1)*exp(-lambda w) over w>W are respectively bounded by
C exp(-lambda W), C W exp(-lambda W), C exp(-lambda W)/W
(the first such stride lies in (W,2W], subsequent strides double).
By (4) and the definition of W this proves, uniformly,

    E|mu_j-mu|/sqrt(V) -> 0,
    E|V_j/V-1| -> 0,
    W/sqrt(V) -> 0.                                     (6)

For example in the first regime W/sqrt(V)=O(log(N)/sqrt(N));
the high-stride mean contribution divided by sqrt(V)
is O(N^(1/2-10)), and the variance contribution divided by V
is O(log(N) N^(-10)). The second regime is analogous,
using m*exp(-lambda W)<=N*N^(-10).
Also, the probability of ANY selected bit at w>W on a conditional
path is <=sum n_i p_i <= C(m/W) exp(-lambda W) ->0,
uniformly (not just in expectation).
Omitting such bits changes the normalized means and variances by
terms tending to zero, by the same deterministic tail bounds.
The variance of any path after truncation is O(V) since n_i<=5m/w_i.

## 5. Uniform local Fourier limit, including first and second differences

This section proves the analytic step rather than assuming a local CLT.

Let k=mu be an integer; the existence of a tilt with that mean
is treated in Section 8. For q<=2, call a path valid if it contains
at least q unit bits. Remove those q bits. Let phi_j(theta) be the
characteristic function of the resulting independent weighted bits.
Use the original tilted path weights within the chosen family,
and set phi(theta)=E[1_valid phi_j(theta)].

For fixed bounded s, set theta=s/sqrt(V). The characteristic
function of a bit with success probability p<=1/2 has

    log(1-p+p exp(i t)) = i p t - p(1-p)t^2/2 + O(p |t|^3)
    for |t|<=1/4,

with an absolute constant. For example expand exp(it) to second
order with third-order remainder, then use the convergent series
log(1+u)=u-u^2/2+O(|u|^3), where |u|<=p|t|<=1/8.
After truncation at W, the total remainder is bounded by
C |theta|^3 sum n_i p_i w_i^3 <= C W V |theta|^3=o(1),
uniformly on bounded s, using (6). The truncated characteristic
functions therefore satisfy, after multiplication by exp(-ik theta),

    E[1_valid exp(-ik theta) phi_j(theta)] -> exp(-s^2/2)

uniformly on bounded s. To justify averaging: the mean phase error
has expected absolute value o(1) by (6), and the expected variance
error divided by V is o(1). For nonnegative a,b,
|exp(-a+it)-exp(-b)|<=|t|+|a-b|. Truncation changes each
characteristic function by at most twice the probability of a
nonzero omitted bit, tending to zero uniformly. The invalid
mass tends to zero by (2) (see below).

We also need bounds at ALL frequencies; convergence on compact
scaled frequencies alone would not prove a coefficient inequality.
Use the exact modulus inequality for Bernoulli bits:

    |phi_j(theta)| <= exp(-2 sum_i n'_i p_i(1-p_i)
                                  sin^2(w_i theta/2)),

where n'_i=n_i except that q unit bits are removed.
For lambda<=1 and each i<=i_*, p_i>=1/(1+e) and
m_i>=m/(2w_i). On l_i<=m_i/2 we have n'_i>=m_i/2 for N large.
By (3) the probability of the complementary event is
<=3 exp(-c m/w_i). Consequently:

* If |theta|<=1/w_*, using level i_* alone,
  |phi(theta)|<=exp(-c V theta^2)+3 exp(-c N).
* If 1/w_*<=|theta|<=1, choose the smallest dyadic w_i
  with w_i|theta|>=1 (so <=2, and i<=i_*).
  If 1<=|theta|<=pi use level zero instead.
  In both cases sin^2(w_i theta/2)>=sin^2(1/2) and
  m/w_i>=c m |theta|. Hence
  |phi(theta)|<=4 exp(-c m |theta|).

These estimates bound the expectation of the modulus and hence its
absolute value, with no assumption of independence of the path choices.
In scaled variable s, the dividing point sqrt(V)/w_* is asymptotic
to sqrt(N) and m/sqrt(V) is asymptotic to sqrt(N).
For lambda>=1, use just level zero; its good-event contribution
has at least m/2 unit bits, p_0>=z/2, and its complement has
probability <=3 exp(-c N). Since sin^2(theta/2)>=theta^2/pi^2
on [-pi,pi], the estimate is
|phi(theta)|<=exp(-c V theta^2)+3 exp(-c N) throughout.
Here the whole scaled interval has length O(sqrt(N)).

These bounds prove uniform integrability on the scaled interval
[-pi sqrt(V),pi sqrt(V)] with weights 1, |s|, s^2.
In the first small-frequency range the additive term contributes
at most O(N^((r+1)/2) exp(-cN)) for weight |s|^r, r=0,1,2.
The outer range is bounded by the integral of
4|s|^r exp(-c sqrt(N)|s|), starting at c sqrt(N).
In the second regime use the first bound on the whole interval.
Consequently one may pass to the Gaussian integral after any of
the three indicated frequency multipliers; all convergence is
uniform as N->infinity.

Invalid path contribution for q=1,2:
a path is invalid exactly when j_0=0, i.e. l_0=m. Its mass is
<=exp(-p_0(m-1)) in all families (zero in B). In the normalized
formal coefficient array

    h_q(t)= z^t [X^t](F(X)/(1+X)^q) / (F(z)/(1+z)^q),

a valid path gives exactly the above probability distribution.
For an invalid path the sum of absolute coefficients after tilting
and normalization is at most ((1+z)/(1-z))^q times its path mass.
Indeed the absolute inverse series of (1+X)^(-q) evaluates
to (1-z)^(-q). When lambda<=1 the inverse factor is O(lambda^(-q))
and p_0>=1/(1+e). Multiplying the invalid bound by V^(3/2)
still tends to zero uniformly, since lambda>=N/m,
V=O(m^2), and the exponential decay is in m>=N.
When lambda>=1 the inverse factor is bounded and the exponential
decay is in N (p_0(m-1)>=N/4 for m>=2), with V=O(N).
This also handles the smaller normalization factors sqrt(V), V.
Thus the signed exceptional paths are harmless even for q=2.

Apply ordinary lattice Fourier inversion to the valid finite
probability arrays; the invalid contribution has just been
estimated directly. Set a0=1/sqrt(2*pi). We obtain

    sqrt(V) h_q(k) -> a0,
    V (h_q(k+-1)-h_q(k)) -> 0,
    V^(3/2) (2h_q(k)-h_q(k-1)-h_q(k+1)) -> a0.           (7)

For the first use the Gaussian integral. For the second the
multiplier is sqrt(V)(exp(+-i s/sqrt(V))-1), tending to +-i s,
bounded by |s|; its Gaussian integral vanishes by oddness.
For the third the multiplier is 2V(1-cos(s/sqrt(V))), tending
to s^2 and bounded by s^2. The second Gaussian moment equals
the zeroth. These are explicit Fourier arguments and do not assume
a local limit theorem for an arbitrary mixture.

The limits hold for all three literal families, and q=0,1,2,
simultaneously and uniformly as N->infinity.

## 6. Strict PC with the doubled parameter: exact variance payment

Let a,b,c be the original coefficients of F/(1+X)^q at k-1,k,k+1.
By (7), b>0 and, writing r_-=h_q(k-1)/h_q(k), r_+=h_q(k+1)/h_q(k),

    r_+-1=o(1/sqrt(V)), r_--1=o(1/sqrt(V)),
    2-r_--r_+=(1+o(1))/V,
    1-r_-r_+=(1+o(1))/V.                                 (8)

The last line follows by expanding the product, using the first
line. In particular the actual normalized Turan margin is
(1+o(1))/V, because a/b=z*r_- and c/b=r_+/z.

There is a useful exact uniform upper bound on V, including all
binary levels. For x in (0,1),

    x/(1-x)^2 - 4*x^2/(1-x^2)^2 = x/(1+x)^2.

Apply with x=z^w_i and multiply by w_i^2. This telescopes over i,
giving sum_i w_i^2 p_i(1-p_i)<= z/(1-z)^2. Since
2m_i<=2m and all summands are nonnegative,

    V <= 2m * z/(1-z)^2.                                (9)

This is an actual variance bound, not a bound on a separate
artificial block with a different tilt.

Also, uniformly, (1-z)*sqrt(V)->infinity by (4):
for lambda<=1 it is asymptotic up to constants to sqrt(N);
for lambda>=1 use 1-z>=1-e^-1. Thus (8) gives

    (1-a/b)(c/b-1) = (1+o(1)) (1-z)^2/z.

For every p>=3m, (8) and (9) now give, for N sufficiently large,

    p(1-(a/b)(c/b)) > (1-a/b)(c/b-1).

Multiplying by b^2 proves strict PC(p) of the actual triple.
This pays the precise repository PowerConcaveAt defect, not
only LC of a rescaled triple. No previous PC is assumed.

## 7. Discharge the literal cross-slice mixed-slope condition

Take F=A_m and F=B_m separately. They have the SAME reference
mu,V (full path of the same row), by the uniform conditional lag
proof in Section 3. For q=0,1,2 write
u_F=F_q[k-1]/F_q[k], v_F=F_q[k+1]/F_q[k], where F_q=F/(1+X)^q.
By (8),

    u_A-u_B=z*o(1/sqrt(V)),
    v_B-v_A=z^(-1)*o(1/sqrt(V)),
    1-u_B*v_B=(1+o(1))/V.

Therefore

    2(u_A-u_B)(v_B-v_A)=o(1/V)<1-u_B*v_B

for N sufficiently large. This pays the exact mixed-slope
determinant after multiplying by the positive A_q[k]^2 B_q[k]^2.
All actual lower-prefix changes and all outer masks are included
in the two conditional path distributions; there is no uncancelled
shifted-slice term. This proof is independent of the hypothetical
mixed inequalities and of the false generic ordered-block closure.
It treats all binary rows, including large carry jumps, not just
odd rows or rows avoiding consecutive zero bits.

## 8. From tilts to all indices except a linear central strip

The continuous function mu(lambda) decreases strictly from c_m
at lambda=0 to 0 as lambda->infinity: its derivative is -V<0.
The uniform proofs above provide a SINGLE constant C>=2 (choose
large enough for strict PC and slope for all three families and
both quotients) such that the conclusions hold whenever N>=C
and k=mu(lambda) is integral, with k+1<c_m for the corrected
quotients. No numerical value of C is asserted.

For m>=e*C restrict lambda to [C/m, log(m/C)].
The effective parameter is >=C at all such tilts.
At the upper tilt z=C/m<=1/2 (take m>=2C),

    mu(log(m/C))<=2m sum_i z^w_i
                 <=2m z/(1-z)<=4C.

For lambda=C/m at the other end, use
1-2p_i=tanh(lambda*w_i/2)<=min(1,lambda*w_i/2).
The strides <=1/lambda have sum <=2/lambda; each higher
level contributes at most m to the deficit. The number of
higher levels is <=1+log_2 C. Consequently

    c_m-mu(C/m)<=m(2+log_2 C).

Choose integer K>=4C and D>2+log_2 C, with D>=1.
Every integer K<=k<=c_m-D*m is therefore a reference mean
of an admissible tilt. The claimed triples in that range are
all covered, including k+1<c_m.

The interval at low k<K is finite in the *coefficient index*,
not in the row. For sufficiently large m the verified cubic
edge (#104/#105), including the protected low boundary lemmas,
covers its source LC and first-residual PC(4m+2).
The verified growing-edge slope theorem of #105 covers each
fixed low k under the smaller doubled-PC premise used in that
induction. Thus this new asymptotic middle argument eliminates
the unbounded middle for all sufficiently large rows outside
a fixed multiple of m from the center. It is a mathematical
proof of that reduction in the size of the actual unresolved
region, not a claim that all rows or all indices are solved.

## 9. Independent executed exact diagnostics

The following test uses rational tilts; no approximate floating
point comparisons enter its assertions. It verifies the all-depth
path identity for small rows, the geometric conditional tails
for every allowed cutoff on sampled rows, E[p_i l_i]<=3, exact
evaluation of the source by the path partition function, the
reference variance inequality, and direct PC of the literal
source and both corrected quotients at every index in a sample
tilt interval. This finite evidence checks implementation of
the identities and their intended applicability; it is not the
proof of the analytic limit or an estimate of the universal C.

Executed output:
    [1014, 450, 428769, 135252, 44, 260, 857538, 428769] [0, 0] [None, None]

The eight counts respectively are expanded paths, variance bounds,
strict-PC triples at p=3m for P/R1/R2, conditional geometric tail
comparisons, exact path/source tilted mass equalities, expected-lag
bounds, actual A/B and their quotient PC comparisons, and their
mixed-slope comparisons. Neither of the final two checks failed.
The tilt interval used in the PC diagnostics has rational endpoints
z=8/m and z=1-8/m for every row 32<=m<=256.
The reproducer follows in the appendix.

## 10. Verification and remaining frontier

New Lean candidate BBFM7DyadicPathTilt.lean:
pathPoly_eq_prefix, pathPoly_eq_source, shifted_geometric_tail,
variance_kernel, dyadic_variance_sum, pc_of_tilted_ratios.
It imports only the existing verified two-level identity from
#105 for the source-specific step. The multilevel finite
probability assembly and the analytic estimates/Fourier
uniform limit in Sections 3--8 are mathematical arguments,
**not** Lean certificates. Do not infer kernel verification
of the analytic theorem from CI on the elementary module.

Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27; stack on
verified #105 3c5554930c84434e416e120d9f04f24dc0f4d6c6 to
reuse its exact sourceBlock_twoLevel. No protected sources changed.
Local lean/lake/elan/gh absent; git direct transport fails DNS.
GitHub connector equivalents were used for board, branch and commits.
Run python3 scripts/check_research.py --base origin/main on a
pinned-toolchain checkout, repair candidate elaboration if necessary,
and formalize the uniform estimates/inversion in Mathlib.

The principal new mathematical frontier is the central-scale
regime m*lambda bounded, i.e. k within a fixed multiple of m of
the center, outside the previously proved central band.
At that scale the largest dyadic strides have a bounded number
of bits and the reference Gaussian limit is not justified.
One must analyze the actual central-scale limit (which depends
on dyadic carry data), strengthen the central chord method, or
find a different exact argument. Finite rows below the unknown
asymptotic threshold also remain to be certified. Keep #1 open.

## Appendix: exact integer and rational reproducer

```python
from fractions import Fraction as F
from math import comb
P=[[1]]
checks=[0]*8
fail=[0]*2; first=[None]*2

def prod(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  if x:
   for j,y in enumerate(b):
    if y:c[i+j]+=x*y
 return c

def paths(m):
 rows=[m>>i for i in range(m.bit_length())]
 def step(i,cap,a):
  if i==len(rows):yield a;return
  for j in range(cap+1):yield from step(i+1,j//2,a+[j])
 yield from step(0,m,[])

def mean(m,z):
 t=z;s=F(0);v=F(0)
 for i in range(m.bit_length()):
  w=1<<i;h=m>>i;p=t/(1+t)
  s+=2*h*w*p;v+=2*h*w*w*p*(1-p);t*=t
 assert v*(1-z)**2<=2*m*z
 return s

def ev(p,a,b):
 r=0;pa=1
 for x in reversed(p):
  r=r*a+x*pa;pa*=b
 return r

for m in range(1,257):
 n=2*m;h=m//2;L=2*(m&-m);prev,half=P[-1],P[h];d=n+2*(len(half)-1)+1
 width=((L*sum(prev)+(1<<n)*sum(half)).bit_length()+7)//8;bits=8*width
 def pack(a,s=1):return int.from_bytes(b''.join(x.to_bytes(width,'little')+b'\0'*(s-1)*width for x in a),'little')
 a=pack(prev)
 for j in range(L.bit_length()-1):a+=a<<(2*bits*(1<<j))
 b=pow(1+(1<<bits),n)*pack(half,2)
 data=(a+b).to_bytes(d*width,'little');p=[int.from_bytes(data[i:i+width],'little') for i in range(0,len(data),width)];P.append(p)
 if m<=16:
  s=[0]*d
  for js in paths(m):
   f=[1]
   for i,j in enumerate(js):
    w=1<<i;mi=m>>i
    a=[0]*(2*j*w+1);a[::w]=[comb(2*j,t) for t in range(2*j+1)]
    b=[0]*(2*(mi-j)*w+1);b[::2*w]=[comb(mi-j,t) for t in range(mi-j+1)]
    f=prod(prod(f,a),b)
   assert len(f)==d
   s=[x+y for x,y in zip(s,f)];checks[0]+=1
  assert s==p
 if m>=32:
  def unpack(v):
   data=v.to_bytes(d*width,'little')
   return [int.from_bytes(data[i:i+width],'little') for i in range(0,len(data),width)]
  def quot(a):
   q1=[];q2=[];x=y=0
   for t in a[:d//2]:x=t-x;y=x-y;q1.append(x);q2.append(y)
   return [a,q1,q2]
  famA=quot(unpack(a));famB=quot(unpack(b))
  lo=mean(m,F(8,m));hi=mean(m,F(m-8,m));checks[1]+=2
  q1=[];q2=[];x=y=0
  for t in p[:d//2]:x=t-x;y=x-y;q1.append(x);q2.append(y)
  for k in range(max(1,-(-lo.numerator//lo.denominator)),min(d//2-2,hi.numerator//hi.denominator)+1):
   for q in (p,q1,q2):
    a,b,c=q[k-1:k+2]
    assert b*b>a*c and 3*m*(b*b-a*c)>=(b-a)*(c-b),(m,k)
    checks[2]+=1
   for A,B in zip(famA,famB):
    a,b,c=A[k-1:k+2]; e,f,g=B[k-1:k+2]
    for u,v,w in ((a,b,c),(e,f,g)):
     if not (v>0 and v*v>u*w and 3*m*(v*v-u*w)>=(v-u)*(w-v)):
      fail[0]+=1
      if first[0] is None:first[0]=(m,k, (u,v,w)==(a,b,c))
     checks[6]+=1
    if not (b>0 and f>0 and 2*(a*f-e*b)*(g*b-c*f)<b*b*(f*f-e*g)):
     fail[1]+=1
     if first[1] is None:first[1]=(m,k)
    checks[7]+=1
 if m not in (8,12,16,31,32,33,63,64,65,127,128):continue
 for z in (F(1,5),F(1,2),F(3,4),F(9,10)):
  mi=[m>>i for i in range(m.bit_length())];I=len(mi)
  W=[];rat=[]
  for i,t in enumerate(mi):
   A=z.numerator**(1<<i);B=z.denominator**(1<<i);u=(A+B)**2;v=A*A+B*B
   W.append([u**(t-l)*v**l for l in range(t+1)])
   rat.append((v,u,A,B))
  C=[None]*I;D=[None]*I
  for i in reversed(range(I)):
   C[i]=[1 if i+1==I else D[i+1][mi[i+1]-(mi[i]-l)//2] for l in range(mi[i]+1)]
   assert all(a>=b for a,b in zip(C[i],C[i][1:]))
   row=[w*c for w,c in zip(W[i],C[i])];suffix=[0]*(len(row)+1)
   for l in reversed(range(len(row))):suffix[l]=suffix[l+1]+row[l]
   D[i]=suffix
   v,u,A,B=rat[i]
   for l in range(mi[i]+1):
    vp=up=1
    for s in range(mi[i]-l+1):
     assert D[i][l+s]*up<=D[i][l]*vp
     checks[3]+=1;vp*=v;up*=u
  assert D[0][0]==ev(p,z.numerator,z.denominator)
  checks[4]+=1
  f=[1]*(mi[0]+1)
  for i in range(I):
   mass=[a*b*c for a,b,c in zip(f,W[i],C[i])]
   assert sum(mass)==D[0][0]
   v,u,A,B=rat[i]
   assert A*sum(l*x for l,x in enumerate(mass))<=3*(A+B)*sum(mass)
   checks[5]+=1
   if i+1<I:
    nxt=[0]*(mi[i+1]+1)
    for l,x in enumerate(f):
     lmin=mi[i+1]-(mi[i]-l)//2
     nxt[lmin]+=x*W[i][l]
    for l in range(1,len(nxt)):nxt[l]+=nxt[l-1]
    f=nxt
print(checks,fail,first)
```

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3277 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
