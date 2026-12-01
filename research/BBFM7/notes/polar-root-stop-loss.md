# Finite stop-loss root transport for the exact polar large-tilt proof

Root #1; task #228; refs #410, #450, #453, #462, #467.
Claim 7307595579. Independent branch on exact Research-successful #410
head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6 (46587606637 and
46608039804). No import of failed or unverified #450/#462/#467 modules.
The #467 two-moment bounds are used in the external scalar diagnostic,
not assumed in the new Lean source theorem.

## 1. Actual finite centered and stop-loss estimates

For any finite nonnegative weight sequence w with w(i+1)<=R*w(i),
0<=R<1, write S=sum w, g1=R/(1-R), g2=R(1+R)/(1-R)^2.
The affine finite test i(i-1) gives the relative moment inequality

    (1-R) sum w(i) i^2 <= (1+R) sum w(i) i.

It is crucial not to bound the negative linear term in (a*i-1)^2
separately. Expanding and using this inequality followed by the
first-moment bound gives

    sum w(i) (a*i-1)^2 <= C*S,
    C=1+max(0,a*(1+R)/(1-R)-2)*a*g1.

Here the main new mechanism is an exact finite shifted test for the
adverse hinge H(i)=max(0,a*i-1). If h is any natural integer with
a*h<=1, then H(i)<=a*(i-h)_+. By zero padding, shifting the finite
sum is EXACT; using w(i+h)<=R^h*w(i),

    sum w(i) H(i)   <= R^h*a*g1*S,
    sum w(i) H(i)^2 <= R^h*a^2*g2*S.

This is different from applying Cauchy--Schwarz to the whole signed
centered error. It exploits the vanished positive part on the entire
initial interval. Set h=floor(1/a) for 0<a<=1; since
R<=exp(R-1), h>=(1-a)/a, obtain continuous caps

    F=exp(-(1-a)/(a/(1-R)))*a*g1,
    G=exp(-(1-a)/(a/(1-R)))*a^2*g2.

There is no external infinite geometric law and no root tail cutoff
left in either scalar cap. The actual root sequence is precisely

    w(i)=excessWeight(m,m,0,z,i)*q^i,
    q=(1-p(1-p)/16)^(-1), R=rho(z)*q,
    a=2*(p(z)-p(z^2)), p(z)=z/(1+z).

Its ratio, zero padding, and exact jointExpect marginal are derived
from the verified #410 source. For 0<z<=1/3, a>0, a<=1,
q>=0, R<1. The actual unnormalized root weight mass is M=E[q^L0].
The candidate actual_polar_root_caps derives all three bounds
directly, without a supplied stochastic premise.

## 2. Signed root/tail transport for the full literal mean loss

Write X=a L0-1, Y=sum_{i>=1} 2*2^i*(p_i-p_(i+1))*L_i>=0.
The actual protected meanLoss-1 is exactly X+Y. For W=q^L0,
use (X+Y)^2 <= X^2+2 max(0,X)Y+Y^2 and
max(0,X+Y)<=max(0,X)+Y. Weighted Cauchy--Schwarz on the actual
jointExpect (applied to sqrt(W) max(0,X) and sqrt(W) Y) gives

    E[W*(meanLoss-1)^2]
       <= C*M + 2*sqrt(min(C,G)*M)*sqrt(E[W*Y^2]) + E[W*Y^2],
    E[W*max(0,meanLoss-1)] <= F*M + E[W*Y].

The min uses the pointwise inequality max(0,X)^2<=X^2.
The Lean declaration actual_signed_loss expresses this exact
actual-law inequality with only the positive large-tilt domain
conditions. Its tailFirst and tailSecond are the exact finite
source expectations, not free scalar parameters or moment hypotheses.
The separate #467 recursion supplies candidate deterministic caps
on those tail moments. Connecting and checking those caps, continuous
cell transport, integration, and final LC remain further work.

This method pays the polar mixed cubic term with the *first*
adverse moment, not the square root of the entire centered second
moment. It also removes the unfavorable negative-root contribution
from the root/tail quadratic cross term.

## 3. Continuous scalar budget: independently executed exact diagnostic

Keep #462's original 32 uniform closed z cells, all reference
variance, angular reserve, quartic, high-arc and outward rounding
terms unchanged. On [l,Z] put pL=p(l), pU=p(Z), r(x)=rho(x).
For a=2(p(z)-p(z^2)), direct algebra gives

    a*r(z)/(1-r(z))=1-2*p(z),
    a/(1-R)=(32/31)*(1-p(z)*(1-p(z))/16)*(1-2*p(z))/r(z).

Since r(z)>=1-2*p(z), r is decreasing on [0,1], and p is
increasing, use

    cmax=up((32/31)*min(1,(1-2*pL)/r(Z))),
    Rmax=min(1,up(r(l)/(1-pU*(1-pU)/16))),
    aU=2*(pU-p(l^2)),
    E=expUpper((1-aU)/cmax).

These enclose a/(1-R), R, a and the exponential hinge factor.
For each cell the scalar upper bounds are

    H1=up(cmax*Rmax*E),
    H2=up(cmax^2*Rmax*(1+Rmax)*E).

Use the unchanged #462 centered root Croot, and
Hnorm=min(Croot,su(H2)). Use the #467 first/second finite
recursion, scaled by p_i, for the nonroot moments, and the same
literal cap min(w*C_i,N*Z^(w-1)); for the first-moment sum use
A_i instead of C_i=sqrt(B_i). The two tail sums T2 and T1 are
nonnegative piecewise affine in N, with positive coefficients and
the original finite breakpoints. Then maximize

    (Croot^2+2*Hnorm*T2(N)+T2(N)^2)/N,
    (H1+T1(N))^2/N

at N0=max(49,2048*l) and the respective eligible breakpoints.
Indeed on every segment the first expression is A/N+B+C*N
with A>=0, so it is convex, as is the second. After the final
breakpoint they are decreasing. Thus the proof-level maximum is
over the ENTIRE unbounded half-line, not sample rows.
Add the unchanged dyadic tail pad to the square-root bounds.
Use the two resulting normalized square/first payments separately
in c2 and c4. All other terms remain literally #462.

Actual local Python 3 execution (Fraction/integer throughout,
floating point only printed for readability):

    mode cells min exact fraction                            decimal             worst  accepted
    0    32    12598204239977/625000000000000                0.0201571267839632  31     32
    1    32    381078843641977/10000000000000000              0.0381078843641977  2     32
    2    32    1281744118684187/10000000000000000             0.1281744118684187  2     32

Mode 0 independently reproduces #462. Mode 1 independently
reproduces #467. Mode 2 is the new signed stop-loss estimate.
The minimum is > 1/8. This is over the same paper-level domain
m>=2048, 0<z<=1/3, mz>=49, k=refMean-1. No additional coverage
is asserted. External computation does not certify the real-to-
rational transport or the Lean terminal theorem.

### Reproduce mode 2

Start with the exact script in #462 pinned head
e373e942a71bffeca8f4473d61c535be0d1d96e4, note
research/BBFM7/notes/exact-polar-large-tilt.md section 5.
Apply #467's documented replacement of the nonroot recurrence
(426aeecad5a9f73e62a47fbde782f9d9157572f3, note
polar-root-weighted-quadratic-recursion.md).
Add firstterms=[] beside terms=[]; after terms.append in the loop,
add firstterms.append((2*(1-rat),w*A,Z**(w-1))).
Replace the computation of D with:

```python
 def tail(t,ts):return sum(A*min(b,t*c) for A,b,c in ts)
 def points(ts):return [n]+[b/c for A,b,c in ts if b/c>=n]
 cmax=hi(F(32,31)*min(1,(1-2*pL)/rho(Z)))
 Rmax=min(F(1),hi(rho(l)/(1-pU*(1-pU)/16)))
 aU=2*(pU-l*l/(1+l*l))
 E=ex((1-aU)/cmax)
 H1=hi(cmax*Rmax*E)
 H2=hi(cmax*cmax*Rmax*(1+Rmax)*E)
 Hnorm=min(Croot,su(H2))
 def f(t):
  T=tail(t,terms)
  return (Croot*Croot+2*Hnorm*T+T*T)/t
 D2=hi((su(max(map(f,points(terms))))+pad)**2)
 def hf(t):return (H1+tail(t,firstterms))**2/t
 H=hi(su(max(map(hf,points(firstterms))))+pad)
```

Then use c2=hi(S*D2/(2*vl)), c4=hi(S*H*J3/(6*sl(n)*vl**2))
and leave c6, err, tail, ref, and remaining cell code unchanged.
Assert min(vals)>F(1,8).

### Additional exact finite-law diagnostic (executed)

```python
from fractions import Fraction as F
from random import Random
rng=Random(462467)
n=0
for j in range(1,21):
 r=F(j,21)
 for k in range(1,17):
  a=F(k,17)
  for cutoff in (0,1,3,7,19):
   w=[F(1)]
   for _ in range(cutoff):
    w.append(w[-1]*r*F(rng.randrange(1,11),10))
   S=sum(w);h=int(1/a)
   g1=r/(1-r);g2=r*(1+r)/(1-r)**2
   root=sum(v*(a*i-1)**2 for i,v in enumerate(w))
   H1=sum(v*max(0,a*i-1) for i,v in enumerate(w))
   H2=sum(v*max(0,a*i-1)**2 for i,v in enumerate(w))
   C=1+max(0,a*(1+r)/(1-r)-2)*a*g1
   assert root<=C*S
   assert H1<=r**h*a*g1*S
   assert H2<=r**h*a*a*g2*S
   n+=1
print(n,'exact finite weighted-law checks, all passed')
```

Output: 1600 exact finite weighted-law checks, all passed.

## 4. Verification boundary

Two new Lean modules and this note, additions only relative to #410.
New candidates centered_square, hinge_shift, hinge_caps,
actual_polar_root_caps, actual_signed_loss. Local container actually
checked: lean/lake/gh not installed, GitHub direct DNS resolution
failed (git ls-remote exit 128). Mandatory local
python3 scripts/check_research.py --base origin/main cannot run.
Board CLI substituted with connector-equivalent protocol.
No Lean kernel verification or axiom audit claimed for this branch.
The stronger scalar values are evidence, not kernel acceptance.
Need exact-head Research CI and review; then #467 tail bounds,
directed cell soundness, and actual Fourier integration/LC.
Keep #228/#1 open; no terminal theorem or merge.
