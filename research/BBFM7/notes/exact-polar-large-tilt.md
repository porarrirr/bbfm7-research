# Exact polar large-tilt curvature: actual-law comparison and 32-cell replay

Root #1; task #228; claim 7306617175. Independent branch stacked on the
exact Research-successful #410 head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6
(run 46587606637 and 46608039804). Related #443, #450, #453, #445.
No preexisting or protected file changed. The previous exploratory
64-cell calculation used a sharper log remainder; this submission uses
a simpler global logarithmic inequality, a 32-square directed
exponential evaluator and 32 uniform cells. The new Lean scripts are
**proof candidates, not yet kernel-verified**.

## 1. Exact binary-merge modulus order

For a Bernoulli factor with p=z/(1+z), let
c=cos(t), v=z/(1+z)^2, v'=z^2/(1+z^2)^2, and let A be the
modulus of (1-p)+p exp(it). Then A^2=1-2v(1-c).
At the merged tilt z^2 and angle 2t let its modulus be B.
For every 0<=z<=1/3 and EVERY real t,

    B^2-(A^2)^2
      = (4v-8v')(1-c)+4(v'-v^2)(1-c)^2 >= 0.

Here 2v'<=v follows from
(1+z^2)^2-2z(1+z)^2 = 1-2z-2z^2-2z^3+z^4>=1/27.
Also v'>=v^2 follows from 1+z^2<=(1+z)^2.
Consequently each actual binary merge increases the modulus, even
when a coarse angle aliases. This is stronger than the variance
sign used by #445/#453. It permits comparison to the exact unmerged
reference amplitude, rather than the path-specific Gaussian.

## 2. Exact centered polar angle and signed mixed payment

For 0<=p<=1/4, the real part r=1-p+p cos(t) is strictly positive;
write i=p sin(t), alpha=atan(i/r), amplitude=sqrt(r^2+i^2).
The raw characteristic factor is exactly amplitude*exp(i alpha).
The centered angle e(t)=alpha-p*t has derivative

    e'(t) = -v(1-2p)(1-cos(t))/(1-2v(1-cos(t))).

For 0<=s<=t the denominator is at least
D(p,t)=1-v min(4,t^2)>0, using v<=3/16. Therefore e(0)=0 and

    -v(1-2p)t^3/(6 D(p,t)) <= e(t) <= 0.

There is no branch-cut problem, no division by a complex
characteristic function, and no assumption on coarse frequencies.
For the actual list of bits, let T be the sum of these nonnegative
cubic bounds, and E the exact sum of centered polar angles.
Thus -T<=E<=0. For delta=(refMean-meanLoss-k)*theta,

    cos(delta+E) >= 1-delta^2/2-max(0,-delta)*T-T^2/2.

Only the adverse signed first moment is needed for the mixed term.
The submitted scalar evaluator conservatively uses the absolute
L2 bound from #453 instead; this signed saving is not credited
in the numerical result.

## 3. Literal path lower bound and full recovered damping

For a supported lag path l, the existing actualBits list contains
2(M_i-l_i) original Bernoulli factors and l_i merged ones per
level. The new rawProd_polar_list identity identifies the exact
product, and reference_le_path uses Section 1 at every level.
Let A_l be its actual amplitude and A_ref the zero-lag amplitude.
Then A_l>=A_ref. Define

    c(p,t) = v(p)(1-cos(t))
    R(theta) = 2m c(p_0,theta)
       + sum_{i>=1} M_i min(2 c(p_i,w_i theta),
                            c(p_(i+1),2w_i theta)).

The elementary inequality sqrt(1-x)<=exp(-x/2) gives

    A_l <= exp(-R(theta)+2 c(p_0,theta) l_0).

There is no loss of two factors and no conditional variance reserve.

For the reference modulus only, use the simple exact inequality
log(1-x)>=-x/(1-x) for x<1, obtained by applying
log(y)<=y-1 to y=1/(1-x).
With x=2v(1-cos(t))<=v t^2 and x<=v min(4,t^2), this gives

    amplitude(p,t)>=exp(-v t^2/2 - v^2 t^4/(2 D(p,t))).

Let C(theta) sum the latter quartic costs over the actual zero-lag
reference bits. The new candidate theorem actual_source_polar_lower
states the literal pointwise inequality

    phase(numB(2*m),z,k,theta)
    >= exp(-V theta^2/2-C(theta))
       - E_l[exp(-R(theta)+2 c(p_0,theta) l_0)
           * (delta^2/2+max(0,-delta)*T+T^2/2)].

The expectation is exactly jointExpect from the verified #410 source,
not a new independent model. All probabilities, costs, capacity
constraints, centered mean and reference variance are defined from
the actual source. The theorem has no supplied angular, moment,
Gaussian approximation or reserve premise. Its depth hypothesis
m<2^(d+1) simply identifies the literal source polynomial.

## 4. Full-domain mathematical scalar budget

Use the same root reweighting as #453: a=1/4,
q=(1-v_0 a^2)^(-1), S=E[q^l_0]<=32/31. For theta<=a,
exp(2c(p_0,theta)l_0)<=q^l_0. Under the exact reweighted law,
the root and deeper conditional moment arguments of #453 bound
E_q[(meanLoss-1)^2]<=D^2 N, N=mz. This is a paper-level
dependency; the new Lean modules do not assume the #453 scalar
certificate or import its unverified theorem.

For each cell [l,Z], take N0=max(49,2048l).
For w=1,2,4,8,16,32 the directed variance ratios are

    vlo=down(l^(w-1)/(1+Z^w)^2)
    vhi=up(Z^(w-1)/(1+l^w)^2)
    ulo=down(l^(2w-1)/(1+Z^(2w))^2)
    uhi=up(Z^(2w-1)/(1+l^(2w))^2).

These bound the original/merged v divided by z. The actual
unmerged V is between vl*N and vu*N, using M_i>=m/w-1
for the lower bound and the dyadic tail pad for the upper.
The cubic T<=J3*N*theta^3/6 is obtained by maximizing
the two group costs (2 original or 1 merged) at each level.
The denominator lower bound at the original group is
1-Z*vhi*min(4,(w*a)^2), and similarly for the merged group.
Reference C(theta)<=2*C4*N*theta^4, where C4 uses
w^3*2*vhi*Z*vhi/(4*denominator). The factor 2 pays the
simpler log inequality in Section 3, rather than claiming the
sharper Taylor remainder.

The root moment and actual child recursion are those of #453.
For w=2,4,8,16,32, the normalized loss bound has the form

    (Croot+sum A_j min(b_j,N*c_j))^2/N.

Between consecutive breakpoints b_j/c_j this is
(A+B*N)^2/N. The exact chord identity is

    [(U-N)/(U-L)] f(L)+[(N-L)/(U-L)] f(U)-f(N)
      = A^2*(N-L)*(U-N)/(L*U*N)>=0.

The candidate square_segment formalizes this identity. After the
last breakpoint f(N)=A^2/N decreases. Thus the finite maximum
at N0 and breakpoints >=N0 bounds every N>=N0, not a sampled
finite row range. The tail w>=64 is absorbed by 10^-12 using
the dyadic geometric ratio and interpolation as in #453.

Using the root and strides 2,4 in R, the cosine fourth bound
gives R>=N*G*theta^2/2. Unlike #453 no omitted-factor
subtraction is needed; use d=down(G/(2*vu)).
After s=sqrt(V)*theta and 2(1-cos theta)<=theta^2 the
low-arc normalized error is bounded by

    c2 I(d,4)+c4 I(d,6)+c6 I(d,8)
    c2=S D^2/(2 vl)
    c4=S D J3/(6 sqrt(N0) vl^2)
    c6=S J3^2/(72 N0 vl^3).

Here I(d,r)=integral_0^infinity s^r exp(-d*s^2) ds.
There is no separate fourth-Taylor error. The reference main
integral sqrt(pi/2)>5/4 loses at most

    TG(1/2,a sqrt(vl*N0),2)+I(1/2,4)/(12 vl N0)
      +2 C4 I(1/2,6)/(vl^2 N0),

using exp(-C)>=1-C and the lattice cosine bound.
The high arc is paid with the #308/#443 prefix modulus method,
also used in #453: TG(dh,a sqrt(vl*N0),2)+1/1000, where
dh=down((9/10)*(vlo_root-2/N0)/vu).
All bounds remain on the unbounded count half-line.

The exact rational diagnostic executed on this session, using
32 equal z cells [j/96,(j+1)/96], and directed
expUpper(x)=(up(1/(1+x/2^32)))^(2^32) with an up-rounding
after every square, returned

    32 12598204239977/625000000000000 0.0201571267839632 31 32

All 32 cells accepted and the minimum exceeds 1/100.
The previous 64-cell sharper-log diagnostic was rerun and gave
606213498657709/5000000000000000 (about 0.12124);
the current simpler-log 32-cell route is deliberately chosen
for easier formalization, not a claim of a larger lower bound.
A proposed simpler sum-of-individual-breakpoint maxima failed
9/32 cells (minimum -0.3464), so it is not used.

## 5. Reproducible exact external diagnostic

The following standalone Python 3 calculation is the actual
directed evaluator translated into ExactPolarReplay. All arithmetic
except the printed decimal uses Fraction or integers.

```python
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
Q=10**16; pad=F(1,10**12); M=2048; a=F(1,4)
def lo(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def hi(x):return -lo(-x)
def sl(x):
 x=F(x);assert x>=0;return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def su(x):return sl(x)+F(1,Q)
@lru_cache(None)
def ex(x):
 x=F(x);assert x>=0
 s=hi(1/(1+x/2**32))
 for _ in range(32):s=hi(s*s)
 return s
@lru_cache(None)
def I(d,r):
 assert d>0 and r%2==0
 s=su(F(22,7)/(4*d))
 for j in range(2,r+1,2):s=hi(s*(j-1)/(2*d))
 return s
@lru_cache(None)
def TG(d,b,r):
 assert d>0 and b>0 and r==2
 c=2*d*b
 return hi(ex(d*b*b)*(b*b/c+2*b/c**2+2/c**3))
def cell(l,Z):
 n=max(F(49),M*l)
 rs=[]
 for w in [1,2,4,8,16,32]:
  x,y=l**w,Z**w
  rs.append(dict(w=w,Vlo=lo(l**(w-1)/(1+y)**2),Vhi=hi(Z**(w-1)/(1+x)**2),Wlo=lo(l**(2*w-1)/(1+y*y)**2),Whi=hi(Z**(2*w-1)/(1+x*x)**2)))
 vl=lo(sum(2*r['w']*r['Vlo']*(1-F(r['w'],M)) for r in rs))
 vu=hi(sum(2*r['w']*r['Vhi'] for r in rs)+pad)
 J3=C4=pad
 for r in rs:
  w=r['w'];vu1=Z*r['Vhi'];vu2=Z*r['Whi']
  den1=1-vu1*min(4,(w*a)**2);den2=1-vu2*min(4,(2*w*a)**2)
  assert den1>0 and den2>0
  J3+=hi(w*w*max(2*r['Vhi']*(1-l**w)/(1+l**w)/den1,8*r['Whi']*(1-l**(2*w))/(1+l**(2*w))/den2))
  C4+=hi(w**3*2*r['Vhi']*vu1/(4*den1))
 pL=l/(1+l);pU=Z/(1+Z)
 S=hi(2/(2-a*a))
 Croot=su(1+max(0,4/(2-a*a)-2)*(1-2*pL)*S)
 Cprev=su(F(2))/((1-pU)*(2-a*a));assert Cprev<=2
 terms=[]
 for r in rs[1:]:
  w=r['w'];y=Z**w;x=Z**(w//2)
  C=hi((1+y)*F(71,100)+y/(2*(1+y))+x*(1+x)/(2*(1+x*x))*Cprev)
  assert C<=2;Cprev=C
  rat=l**w*(1+l**w)/(1+l**(2*w))
  terms.append((2*(1-rat),w*C,Z**(w-1)))
 def Dsq(t):return (Croot+sum(A*min(b,t*c) for A,b,c in terms))**2/t
 D=hi(su(max(map(Dsq,[n]+[b/c for A,b,c in terms if b/c>=n])))+pad)
 G=2*rs[0]['Vlo']*(1-a*a/12)
 for r in rs[1:3]:
  w=r['w'];G+=w*(1-F(w,M))*min(2*r['Vlo']*(1-(w*a)**2/12),4*r['Wlo']*(1-(2*w*a)**2/12))
 d=lo(G/(2*vu));dh=lo(F(9,10)*(rs[0]['Vlo']-2/n)/vu)
 assert 0<vl<=vu<=5 and d>0 and dh>0
 c2=hi(S*D*D/(2*vl));c4=hi(S*D*J3/(6*sl(n)*vl**2));c6=hi(S*J3*J3/(72*n*vl**3))
 err=hi(c2*I(d,4)+c4*I(d,6)+c6*I(d,8))
 s0=a*sl(vl*n)
 tail=TG(dh,s0,2)+F(1,1000)
 ref=TG(F(1,2),s0,2)+I(F(1,2),4)/(12*vl*n)+2*C4*I(F(1,2),6)/(vl*vl*n)
 return lo(F(5,4)-err-tail-ref)
assert 32*64*F(1,3)**63<pad**2
assert 128*64**3*F(1,3)**63<pad
assert 4*64*F(1,3)**63<pad
assert 1200*49**2*F(3,8)**24<F(1,1000)
vals=[cell(F(j,96),F(j+1,96)) for j in range(32)]
print(len(vals),min(vals),float(min(vals)),vals.index(min(vals)),sum(x>0 for x in vals))
assert min(vals)>F(1,100)
```

## 6. Formalization boundary and next action

- ExactPolarFactors: exact global merge modulus order, centered
  arctangent derivative and bounds, exact polar decomposition,
  elementary logarithmic lower amplitude.
- ExactPolarSource: actual dependent path identity, all-depth
  reference modulus order and recovered angular reserve, signed
  cosine payment, actual_source_polar_lower.
- ExactPolarReplay: directed exp primitive, concrete 32-cell
  rational evaluator and 32 closed ordinary-kernel acceptance
  attempts, continuous cell cover, square_segment.

The new code has not been compiled here: Lean/Lake/elan/gh missing
and git ls-remote fails GitHub DNS. The mandatory local
python3 scripts/check_research.py --base origin/main cannot be
executed. Require exact-head Research CI and review; no claim of
verified new Lean theorem or terminal result. Remaining formal work:
all-depth normalized weighted-root lag recursion (reuse #450/#453
after their verification), interval transport of J3/C4/G and
breakpoint-list maximum, square-root enclosure, Gaussian integration
and high-arc transport, then actual source LC at shift one.
Keep #228 and #1 open.

## 7. Follow-up: actual finite cost and root normalizer transport

The same branch adds BBFM7ExactPolarBudget.lean. It derives the literal
per-group maximum cubic coefficient and the zero-lag quartic coefficient,
then reduces the pointwise lower bound to three exact moments under the
root weight W=q^l0, q=(1-v0/16)^(-1):

    A=E[W (refMean-meanLoss-k)^2],
    B=E[W max(0,k+meanLoss-refMean)], S=E[W].

For 0<=theta<=1/4, with T=J theta^3/6 and Q the exact finite
quartic coefficient sum, the candidate literal_weighted_polar_lower is

    phase >= exp(-V theta^2/2-Q theta^4)
       - exp(-R) (theta^2 A/2+theta T B+T^2 S/2).

The deterministic coefficients come from actual_bitSum, including
all floor capacities and the two choices at each layer; no supplied
cubic, quartic, or angular bound is needed. The signed adverse moment
is kept rather than charging the entire absolute mean error.
The bound actual_root_mass_le derives S<=32/31 directly from the
verified actual_excess_mgf, not by importing the failed #453 module:
(1-rq)S<=1-r, r=1-2v0, so S<=(32/31)(1-v0/16)<=32/31.
The latest exact-head #450 and #453 CI runs failed (46608792488 and
46609147221); they are not claimed as verified dependencies. The
weighted centered second moment and all-depth recurrence are still
needed, as are rational interval soundness and full integration.
The new follow-up is also uncompiled locally and must pass Research
before claiming any kernel result.
