# Short-mask parity suppression in the full-mask interior

Root #1. Related #99 (quadratic-mask equality profile), #105 (mixed
slope), #107 (failure of arbitrary mixed LC), #110 (upper-block
concentration), #113 (conditional outer-kernel slices).
Base 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
This is an analytic all-parameter result and a partial Lean
formalization, NOT a terminal proof or refutation of BBFM7.

## 1. Short-mask theorem (mathematical proof below)

Let p,r,N be positive integers, r>=3. Let f be positive on [0,N],
zero outside, and satisfy the zero-extended local inequalities

    PC_p(a,b,c) := (p+1)b^2-b(a+c)-(p-1)ac >= 0.

Define G_k=sum_i choose(r,k-2i) f_i. At an output index in the
full-mask interior

    r+1 <= k <= 2N-1,

put x0=min(k-r+1,2N-k+1), so x0>=2.
For r<=p+1 the following is a sufficient condition for

    G_k^2 >= G_(k-1) G_(k+1):                            (LC)

    4(r+1)^2(p+2)^2 (p/(2*x0+p))^(r-2) <= 1.            (LOCAL)

There is also a uniform condition independent of the interior index.
For integers s,b>=1 with s^2>=2p+1 and 2^b>=p+2, it suffices that

    r <= p+1,   r >= 2+s*(2+4*b).                      (SHORT)

In particular a mask of order sqrt(p)*log(p) suffices throughout the
full-mask interior, as opposed to the known linear minimal PC
refinement length p+1. In the deeper interior x0>=p, even
r>=4+4*b (and r<=p+1) suffices by (LOCAL), i.e. logarithmic length.
The conclusion is ordinary LC, not the original PC(p).
This is neither a sharp threshold theorem nor a boundary theorem.

## 2. Parity decomposition of every increasing equality profile

Write f_i=prod_(j=1..p)(h+i+j), h>=0, and put

    P(z)=prod_(j=0..p-1)(z+2j),
    S F(z)=F(z+1)+F(z),  D F(z)=F(z+1)-F(z).

At an interior index k set y=2h+k-r+2>=3. For all three indices
k-1,k,k+1 the entire parity-restricted mask fits into [0,N].
Substitute j=r-t for a mask index t=k-2i; then i=(k-r+j)/2.
Selecting j of parity k-r and scaling out 2^-p yields exactly

    2^(p+1) G_k = C(y)+(-1)^k E(y),
    C(y)=S^r P(y),  E(y)=D^r P(y).

In particular the alternating sign reverses on both neighbors.
There are no discarded terms or asymptotic substitutions.

## 3. All-order oscillation bound by a subproduct cone

For a list of nonnegative real numbers a_j, consider the cone of
all nonnegative linear combinations of the subproducts of
prod_j(z+a_j). It is closed under S and D: expand each
prod_(j in I)(z+a_j+1) by distributing the +1. Removing the
unshifted full product leaves only nonnegative subproducts.
In particular D^t P and S^t P are in the cone for all t.

For z>0, every subproduct, hence every member F of the cone, has

    F(z+1) <= R(z) F(z),
    R(z)=P(z+1)/P(z).

Indeed each factor ratio is >=1, so dropping factors cannot
increase the product ratio. Each factor ratio decreases in z.
Fix x>0, theta=(R(x)-1)/(R(x)+1). For all z>=x and all cone
members, F is nonnegative and

    D F(z) <= theta S F(z).

The last inequality is just (1-theta)F(z+1)<=(1+theta)F(z).
Since S preserves pointwise inequalities on [x,infty), induction
on r proves, simultaneously on that half-line,

    0 <= D^r P(z) <= theta^r S^r P(z).                (PAR)

This uses the ratio bound at every intermediate difference;
a bound on the original polynomial alone would not justify
iteration without the cone closure.

For x>=2, two elementary telescoping bounds give

    R(x)^2 <= prod_j (x+2j+1)/(x+2j-1)
            = (x+2p-1)/(x-1) <= 2p+1,
    R(x) <= prod_j (x+j+1)/(x+j)=(x+p)/x.

The first follows from (z+1)^2/z^2 <= (z+1)/(z-1) for z>1.
The second uses x+2j>=x+j. Therefore for s^2>=2p+1,

    theta <= 1-1/s,     theta <= p/(2*x+p).           (THETA)

For the three neighbors use x=y-1. All parity errors are at most
epsilon=theta^r times the corresponding ordinary sums.

The new Lean file BBFM7ParityShortMask.lean implements the
subproduct cone recursively, proves shift/difference closure,
nonnegativity and the full-product cross-multiplied ratio bound,
and formalizes the all-order suppression (PAR) in the generic
form where the uniform ratio bound is supplied. It also formalizes
the relative-error compensation of Section 5. The companion candidate BBFM7ParityProfileBounds.lean proves the two
explicit telescoping ratio bounds in cross-multiplied form and instantiates
(PAR) as explicit_local_suppression and explicit_sqrt_suppression.
The comparison assembly and curvature budget remain mathematical,
not claimed as already formalized in Lean.

## 4. Curvature pays the parity perturbation

For every real z>=1, the product curvature obeys

    P(z)^2-P(z-1)P(z+1) >= P(z)^2/z^2.

Indeed the ratio P(z-1)P(z+1)/P(z)^2 is a product of
1-1/(z+2j)^2, all in [0,1]; keep only the first factor.

Let w_i=choose(r,i), zero extended, and consider
C(y)=sum_(i=0)^r w_i P(y+i). By the two-by-two determinant
expansion over 0<=i<j<=r+1,

    C(y)^2-C(y-1)C(y+1)
      = sum_(i<j) (w_i*w_(j-1)-w_j*w_(i-1))
                   *(P(y+i)*P(y+j-1)-P(y+j)*P(y+i-1)).

This is ordinary Cauchy-Binet: the rows are
P(y+i),P(y+i-1), and the columns w_i,w_(i-1).
Both factors of every term are nonnegative by descending
ratios of binomial coefficients and of P.
For adjacent pairs j=i+1 the binomial factor is at least
w_i^2/(r+1): the exact relative margin is
(r+1)/((i+1)*(r-i+1)).
The polynomial factor is at least P(y+i)^2/(y+r)^2.
Keeping just these adjacent pairs and applying
sum v_i^2 >= (sum v_i)^2/(r+1) gives the uniform margin

    C(y-1)C(y+1) <= (1-delta) C(y)^2,
    delta=1/((r+1)^2*(y+r)^2).                        (CURV)

No individual shifted product is required to synchronize with
all the others; the binomial determinant supplies the sign.

## 5. Explicit error budget

If 4*epsilon<=delta then

    (1+epsilon)^2*(1-delta) <= (1-epsilon)^2,

since the difference of right and left is
delta*(1+epsilon)^2-4*epsilon. Together with (PAR) and (CURV)
this proves LC of the parity-selected output triple.

Write x=y-1. If r<=p+1, (THETA) gives

    theta*(y+r) <= p*(x+r+1)/(2*x+p) <= p+2.

Consequently

    4*epsilon/delta
      <= 4*(r+1)^2*(p+2)^2*theta^(r-2).               (BUDGET)

For the increasing comparison profile x>=k-r+1>=x0,
so (LOCAL) pays (BUDGET). For the decreasing comparison profile
reflect the input on [0,N]; the output index is 2N+r-k,
so its x>=2N-k+1>=x0 as well.

For the uniform bound use (1-1/s)^s<=1/2 for s>=2.
This follows from Bernoulli's inequality applied to
(1+1/(s-1))^s>=1+s/(s-1)>=2.
If (SHORT) holds then theta^(r-2)<=2^(-2-4b). Since
4(r+1)^2(p+2)^2<=4(p+2)^4<=2^(2+4b), the budget is paid.
If x0>=p then theta<=1/3<=1/2, and the same argument
uses just r>=4+4b.

## 6. Transfer from equality profiles to arbitrary PC input

This step is essential: proving LC for a single unshifted
negative-binomial reference does not prove closure on the
actual input. It uses the PC comparison/variation-diminishing
mechanisms already present in BBFM/Binary/RealPowerComparison,
RefinementComparison and RefinementMLRBridge, but with a
different mask length and local reference curvature.

For a positive PC input on [0,N], its adjacent ratios t_i
satisfy t_(i+1)<=T(t_i), where
T(t)=((p+1)t-1)/(t+p-1) is strictly increasing for t>0.
The positive increasing comparison family

    U_s(i)=prod_(j=1..p)(1+s*(i+j-1)),  0<=s<=1,

and its reflected family V_s(i)=U_s(N-i) have equality in
the PC recurrence at all internal triples. For s>0,
U_s(i) is a positive multiple of f_i of Section 2 with
h=1/s-1; at s=0 both families are the constant sequence.
Extend all these sequences by zero outside [0,N].

Once a ratio t_i is <= the corresponding reference ratio,
the next one is too. Thus f/profile is unimodal. For every
alpha>=0, the strict positive set of f-alpha*profile is an
interval (and the assertion is automatic for alpha<0).
The endpoint PC conditions give t_0<=p+1 and its reversed
counterpart. Propagating yields the global adjacent ratio
bounds V_1 <=_MLR f <=_MLR U_1.

The linear dyadic transform G=(1+X)^r f(X^2) is duplication
followed by r-1 ordinary Bernoulli steps. Each step preserves
the positive-interval property; for a Bernoulli step, a hole
between two positive outputs would require a hole between
positive inputs (at positive output endpoints i<l, choose positive inputs in
{i-1,i} and {l-1,l}; for every i<j<l both j-1 and j lie between
those chosen indices and are positive).
This closure is already verified in the repository's
SignInterval/real analogue. The transform also preserves
MLR order: the kernel choose(r,k-2i) has nonnegative ordered
2x2 minors by the binomial ratio inequality, and summing
against ordered input minors proves output MLR (including
zero boundaries). Thus the current output ratio rho=G_k/G_(k-1)
is bounded by the ratios of transformed V_1,U_1.

The transformed ratios of the concatenated profile families
are continuous in s in [-1,1], since the triple coefficients
are positive. The local LC theorem for these references is
Sections 2-5; at s=0, all three full-mask coefficients are
2^(r-1) and LC holds with equality. If rho is smaller than
the upper endpoint, choose transformed profiles H whose ratio
H_k/H_(k-1)>rho tends to rho, by the intermediate value
theorem. A strict drop in G/H at k cannot reverse at k+1:
otherwise threshold alpha=G_k/H_k would give a positive set
with a hole after the transform. Therefore

    G_(k+1)/G_k <= H_(k+1)/H_k <= H_k/H_(k-1).

Passing to the limit gives the desired inequality. At the
upper endpoint use MLR relative to transformed U_1 directly.
This completes the mathematical proof for arbitrary positive
PC input; there is no reference monotonicity assumption
on f itself.

## 7. Actual BBFM source consequence: mixed budget of a neighboring pair

This is a source-specific use, not a sum of independent
slice inequalities. Write F_j=sourceBlock(m,j), with 0<=j<m,
and take even j>=6. Since jump(j)=1+X^2 and numB(j+1)=numB(j),

    F_j=(1+X^2) H, F_(j+1)=(1+X)^2 H,
    H=tailFactor(m,j+1)*(1+X)^(2j)*numB(j)(X^2).

Set q=m-j-1, r=2j-q=3j-m+1, p=2j-1, N=2center(j).
For r>=3, every remaining jump can be filled with one
Bernoulli factor, (1+X)jump(i)=uniform(2jumpLength(i)).
Hence H=U G where

    U=prod_(i=j+1..m-1) uniform(2jumpLength(i)),
    G=(1+X)^r numB(j)(X^2).

Let T be the degree of U, sum_(i=j+1..m-1)(2jumpLength(i)-1).
The ordinary uniform product is LC/TP2 and positive on its
support. The smaller-source induction hypothesis in #105
supplies PC(p) of numB(j), and its shape is unconditional.

If (SHORT) holds, G is LC at every index in [r+1,2N-1].
For all k with

    T+r+3 <= k <= 2N-1,                              (PAIR)

H is LC at k-2,k-1,k. Indeed each convolution determinant
has a Cauchy-Binet expansion into nonnegative ordered
kernel minors and ordered G minors in the interval
[k-3-T,k+1]. All relevant local centers lie in [r+1,2N-1];
the positive ratios there are descending. This local
convolution argument only needs PC at smaller sources,
not LC of the whole block or residual.

The five consecutive values a,x,b,y,e=H[k-3..k+1]
therefore have all six nonnegative minors
L=x^2-ab, M=b^2-xy, R=y^2-be, N'=xb-ay, O=by-xe, P'=b^2-ae.
The pair-replacement result of #99 (its proof is elementary,
see that note) applies at k to the LITERAL blocks F_j,F_(j+1).
In particular, writing A=F_j, B=F_(j+1), it gives

    2*(A[k-1]B[k]-B[k-1]A[k])*
      (B[k+1]A[k]-A[k+1]B[k])
      <= A[k]^2*(B[k]^2-B[k-1]B[k+1]).

One can alternatively use (LOCAL) uniformly at all the
necessary G centers in the convolution window. This discharges
the ordered-minor hypothesis of the pair theorem on explicit
growing interior regions, under the actual smaller-source PC
induction, where the usual mask bound r>=p+1 is unavailable
if q>0. For example j=2^a, m=j+3, q=2, r=2j-2, T=10;
(SHORT) holds for all sufficiently large a, and (PAIR) gives
a nonempty, linearly widening portion of the lower half.
This is a genuine all-parameter source-pair estimate, not a
test at a fixed finite index.

**Limitation:** #105 compares the full geometric sum
A_m=sum_(j<m) F_j against F_m, not an adjacent pair. The
new theorem does not establish the cross terms of that sum,
nor reverse residual negative variation. Neither may be
deduced by summing the displayed pair inequalities.
Also the unfilled boundary positions k<=r or k>=2N have
not been handled by the short-mask argument. These gaps
are explicit, and root #1 remains open.

## 8. Exact computational checks (independent of the proof)

The following executed script verifies both telescoping ratio
bounds, the all-order parity estimates at three neighbors,
the ordinary curvature margin, and both parity signs whenever
the exact error budget is sufficient. It also tests generic
PC inputs at the conjecturally sharper quadratic threshold
p=r(r+1)/2-1 (diagnostic only, not the asserted theorem).
All comparisons use exact integers or rational numbers.

```python
from math import comb, prod
from fractions import Fraction as Q
from random import Random

def pol(p,x): return prod(x+2*j for j in range(p))
def vals(p,r,y):
    w=[comb(r,j) for j in range(r+1)]
    a=[pol(p,y+j) for j in range(r+1)]
    return sum(x*z for x,z in zip(a,w)),sum((-1)**(r-j)*x*z for j,(x,z) in enumerate(zip(a,w)))
checks=paid=0
for p in (1,2,3,5,8,12,20,32,48,64,96,128,192,256):
    for r in sorted({2,3,4,6,8,12,16,24,32,min(p+1,64)}):
        if r>p+1: continue
        for y in (3,4,5,8,17,32,65,128,257,1024):
            x=y-1
            a,b=pol(p,x),pol(p,x+1)
            theta=Q(b-a,b+a)
            assert b*b*(x-1)<=a*a*(x+2*p-1)
            assert b*x<=a*(x+p)
            C,D=zip(*(vals(p,r,t) for t in (y-1,y,y+1)))
            assert all(0<=d*theta.denominator**r<=c*theta.numerator**r for c,d in zip(C,D))
            den=(r+1)**2*(y+r)**2
            assert den*(C[1]**2-C[0]*C[2])>=C[1]**2
            if 4*den*theta**r<=1:
                for sig in (-1,1):
                    assert (C[1]+sig*D[1])**2>=(C[0]-sig*D[0])*(C[2]-sig*D[2])
                paid+=1
            checks+=1
assert (checks,paid)==(1010,279)

rng=Random(115);cnt=0
for r in range(2,12):
    p=r*(r+1)//2-1
    for z in range(100):
        N=rng.randint(r+1,24)
        f=[Q(1)];rr=Q(0)
        for i in range(N):
            top=Q(p+1) if i==0 else ((p+1)*rr-1)/(rr+p-1)
            bot=Q(N-i,p+N-i)
            lo=-(-bot.numerator*10000//bot.denominator)
            hi=top.numerator*10000//top.denominator
            rr=Q(rng.randint(lo,hi),10000) if lo<=hi else bot
            f.append(f[-1]*rr)
        a=[Q(0)]+f+[Q(0)]
        assert all((p+1)*b*b>=b*(x+c)+(p-1)*x*c for x,b,c in zip(a,a[1:],a[2:]))
        g=[sum(comb(r,k-2*i)*f[i] for i in range(N+1) if 0<=k-2*i<=r) for k in range(2*N+r+1)]
        for k in range(r+1,2*N):
            assert g[k]**2>=g[k-1]*g[k+1]
            cnt+=1
assert cnt==24122
print(checks,paid,cnt)
```

Observed: 1,010 profile triples; 279 sufficiently paid
parity-error cases (both signs checked); 24,122 additional
PC-input diagnostic triples.

## 9. Verification and handoff

No local Lean/lake/elan/gh and direct GitHub DNS unavailable.
Board and branch operations used the GitHub connector in place
of the prescribed CLI. The generic cone and compensation Lean
lemmas are candidates, not locally kernel-checked.
Run `python3 scripts/check_research.py --base origin/main`
on the pinned toolchain. Formalize the binomial determinant margin and variable-mask comparison
transfer, then the actual neighboring block application; check both new
Lean modules with the pinned compiler.
The important mathematical next step is the full-source
cross-pair budget with actual upper-block concentration weights
(#110), or an alternative direct source mixture theorem, and the
separate reverse variation obstacle. No protected files changed.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3244 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
