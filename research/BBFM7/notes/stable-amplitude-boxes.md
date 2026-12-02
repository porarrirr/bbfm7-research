# Stable rational log amplitude and modulus reweighting

Root #1; refs #160, #219, #223, #231, #277, #279. Parent: #219 head 25e2f606fc4d23655790c3b5fde0f978134a4387, Research run 46552214004 success. This is an independent addition to the analytic certificate, not a terminal theorem or a full-cell replay. The branch avoids copying pending generic interval modules.

## Mathematical bounds

For z in [l,u] subset [0,1], the actual Bernoulli variance is v(z)=z/(1+z)^2. It is increasing there: cross multiplication gives (b-a)(1-ab)>=0 for 0<=a<=b<=1. Thus evaluate v at the rational endpoints, not the correlated product p(1-p) with two independent interval occurrences.

For x in [a,b] subset [0,1/2], sin is increasing, and
    sL(a)=a-a^3/6 <= sin x <= b-b^3/6+b^5/120=sU(b).
Both lower and actual sin are nonnegative. The fifth-degree upper bound follows by two elementary derivative integrations using sin x>=x-x^3/6. Hence the loss Y(z,x)=4 v(z) sin^2 x has rational enclosure
    yL=4 v(l)*sL(a)^2, yU=4 v(u)*sU(b)^2.
Use x/2 for the first group and z^2,x for the second. Call the resulting boxes A,B. Check 0<=A.lo,B.lo and A.hi,B.hi<=1/2 by exact rational comparison; real containment ensures the actual losses lie in [0,1/2].

Put P(y)=y+y^2/2+y^3/3+y^4/4. For 0<=y<1,
    -P(y)-y^5/(5*(1-y)) <= log(1-y) <= -P(y)-y^5/5.
The lower comparison follows by differentiating log(1-u)+P(u)+u^5/(5*(1-y)) on 0<=u<=y; its derivative is u^4*(1/(1-y)-1/(1-u))>=0. The upper comparison follows from derivative u^5/(1-u)>=0 of -P(u)-u^5/5-log(1-u). Evaluate lower at yU and upper at yL by monotonicity of log(1-y). L1 is this log box for A; L2 is half the log box for B. The pointwise remainder width is y^6/(5*(1-y)), rather than a subtraction of near-equal complex magnitudes.

For 0<=y<=1/2, use
    s(y)=1-y/2-y^2/8-y^3/4,
    t(y)=1-y/2-y^2/8.
Then s(y)>=0 and s(y)<=sqrt(1-y)<=t(y). Indeed s(y)^2-(1-y)=y^3*(4y^3+4y^2+17y-24)/64<=0 and t(y)^2-(1-y)=y^3/8+y^4/64>=0. Evaluate the lower at B.hi and upper at B.lo. The actual reweighted ratio R=(1-2v(z))*sqrt(1-Y2)/(1-Y1) is therefore enclosed by
    (1-2v(u))*s(B.hi)/(1-A.lo)
    (1-2v(l))*t(B.lo)/(1-A.hi).
All numerator factors are nonnegative and denominator guards strictly positive.

There is also an unconditional global alias floor, for any real X and 0<=z<=u<1:
    0 < ((1-u)/(1+u))^2 <= modulusSq(z,X) <= 1.
This follows from v monotonicity and sin^2<=1, independently of the width or location of the frequency box. In particular a general interval evaluator can enforce a strictly positive denominator even when the cosine enclosure reaches -1.

## Relation to the necessary #277 mesh

The #277 proposed N=128..512 route uses 64 u cells and 320 beta cells with 19 levels j=-12..6: 389120 distinct level/frequency boxes before sharing across the 24 N intervals. Exact rational domain enumeration finds 236773 boxes (60.85%) with x.hi<=1/2, and 216044 boxes (55.52%) also with t.hi<=1/4. The latter can use the quadratic/cubic exponential bounds of #279 as well. These are domain counts, NOT completed curvature cells, CI-verified enclosures or measured runtime savings.

## Diagnostics, reproducible independently of Lean

Python Fraction exact rational arithmetic and mpmath (70 decimal digits): 1338 actual small-angle boxes, 12042 endpoint/midpoint Cartesian point triples, 36126 field comparisons PASS. Exact rational loss-grid polynomial signs: 1001 cases PASS. Exact alias floor identity and positivity: 7 cases PASS. These point tests are diagnostics only, not proof of continuous containment.

Use the formulas above and the following loop:

```python
from fractions import Fraction as F
from itertools import product
import mpmath as mp
mp.mp.dps=70
def v(z): return z/(1+z)**2
def sl(x): return x-x**3/6
def su(x): return sl(x)+x**5/120
def ybox(l,u,a,b): return 4*v(l)*sl(a)**2,4*v(u)*su(b)**2
def P(y): return y+y**2/2+y**3/3+y**4/4
def loglo(y): return -P(y)-y**5/(5*(1-y))
def loghi(y): return -P(y)-y**5/5
def sqrtlo(y): return 1-y/2-y**2/8-y**3/4
def sqrthi(y): return 1-y/2-y**2/8
def box(l,u,a,b):
    al,ah=ybox(l,u,a/2,b/2); bl,bh=ybox(l*l,u*u,a,b)
    assert 0<=al<=ah<=F(1,2) and 0<=bl<=bh<=F(1,2)
    return [(loglo(ah),loghi(al)),(loglo(bh)/2,loghi(bl)/2),
            ((1-2*v(u))*sqrtlo(bh)/(1-al),(1-2*v(l))*sqrthi(bl)/(1-ah))]
def expbox(tl,th):
    return max(F(0),1-th+th**2/2-th**3/6),min(F(1),1-tl+tl**2/2)
def m(q): return mp.mpf(q.numerator)/q.denominator
mesh=[]; i=0
while i<1024:
    step=1 if i<128 else 2 if i<256 else 4 if i<512 else 8
    mesh.append((F(i,128),F(min(1024,i+step),128)));i+=step
domain=small=0
for ui,j,(bl,bh) in product(range(64),range(-12,7),mesh):
    th=F(65+ui,128)*F(2)**j
    if th*bh<=F(1,2):
        domain+=1
        if th<=F(1,4): small+=1
assert (domain,small)==(236773,216044)
cnt=pts=0
for ui,j,k in product([0,7,15,23,31,39,47,55,63],range(-12,7),
                      [0,1,7,15,31,63,95,127,159,191,223,255,287,319]):
    bl,bh=mesh[k]
    tl=F(64+ui,128)*F(2)**j;th=F(65+ui,128)*F(2)**j
    a,b=tl*bl,th*bh
    if b>F(1,2) or th>F(1,4): continue
    bb=box(*expbox(tl,th),a,b);cnt+=1
    for t,x in product([tl,(tl+th)/2,th],[a,(a+b)/2,b]):
        z=mp.exp(-m(t));xx=m(x)
        y1=4*v(z)*mp.sin(xx/2)**2;y2=4*v(z*z)*mp.sin(xx)**2
        vals=[mp.log1p(-y1),mp.log1p(-y2)/2,(1-2*v(z))*mp.sqrt(1-y2)/(1-y1)]
        for val,(lo,hi) in zip(vals,bb):
            assert m(lo)-mp.mpf('1e-65')<=val<=m(hi)+mp.mpf('1e-65')
        pts+=1
assert (cnt,pts)==(1338,12042)
for i in range(1001):
    y=F(i,2000)
    assert 0<=sqrtlo(y)<=sqrthi(y) and sqrtlo(y)**2<=1-y<=sqrthi(y)**2
    assert loglo(y)<=loghi(y)
for n in [2,8,64,1024,8192,2**32,2**64]:
    u=1-F(1,n);a=(1-u)**2/(1+u)**2
    assert a>0 and 1-4*v(u)==a
```

## Lean status and next action

New module BBFM7StableAmplitudeBoxes.lean: `variance_mono`, `alias_floor`, `sin_fifth`, `loss_bounds`, `log_loss_bounds`, `sqrt_loss_bounds`, `amplitudeBoxes_sound` and three closed ordinary-decide examples. Only the parent #219 is known CI-verified. New proofs require pinned Research CI and review. Local Lean/Lake/gh missing and git ls-remote failed DNS, so mandatory local check could not run; connector-equivalent claim and branch used. No protected/existing module changed relative to the parent. No proof placeholders, additional axioms or native proof shortcuts. Next: combine these fields with #279 (tight phase/exp) and #231 (general branch), then replace the pointwise stage of #277 with a checked fixed-point evaluator and certify actual cell moments/integrals. No claim of completed shoulder or root proof.
