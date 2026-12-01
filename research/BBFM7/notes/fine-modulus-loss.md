# Fine modulus-transition and amplitude-loss enclosure

Refs #1, #223, #160, #231, #277, #279. Claim 7297694961.

## Mathematical result

Use the actual fields of #160: z=exp(-t), v=z/(1+z)^2,
w=z^2/(1+z^2)^2, h=sin(x/2)^2. Put
A=1-4vh and B=1-16wh(1-h)=1-4w sin(x)^2.
The real transition ratio is r=1-2v and the modulus-reweighted ratio
is R=r sqrt(B)/A. The log-amplitude difference is L2-L1=log(B)/2-log(A).

On 1/2<=l<=z<=1 and 0<=x<=b<=1/2,
v is increasing in z, v>=2/9, v<=1/4, and r^2 w=v^2.
Indeed (v(z)-v(l)) has numerator (z-l)(1-lz).
Also 0<=h<=H=b^2/4<=1/16. Thus
r^2<=25/81<5/12<=2v(1-h), implying v<=2w(1-h).
As w>=v^2, the exact gap satisfies

    A^2-B = (16w-8v)h + 16(v^2-w)h^2
    0 <= A^2-B <= (4-8v)h <= C=(4-8v(l))H.

Moreover B>=1-4h>=D=1-4H>0 and A>0.
Consequently sqrt(B)<=A, so R<=r<=1-2v(l).
The elementary logarithm bound log(y)>=1-1/y at y=B/A^2 yields

    -C/(2D) <= L2-L1 <= 0.

These two directional estimates replace the generic sqrt quotient
and subtraction of two interval logarithms in the fine-level
transition and Jensen-loss budgets. They are analytic enclosures
over the full input rectangle, not sample-only estimates. They do
not replace the individual logOne/logTwo fields or the full
signed-moment/quadrature proof. The bounds are valid independently
of the actual finite path count, so they can be reused wherever
the literal #160 fields have the required input domain.

Lean candidate:
`Swarm.BBFM7.FineModulusLoss.scalar_estimates`,
`literal_bounds`, `rational_bounds`, and three closed exact rational
examples. The rational guard checks l>=1/2 and b<=1/2. The endpoint
l may come from any sound exp(-t) enclosure, for example #279.
This module is independent of pending #231/#279.

## Independent exact arithmetic diagnostic

The following Python uses only Fraction arithmetic and checks the
algebraic core for 33,280 rational cases. The second loop counts
the original fine-level input rectangles eligible for this branch
using the cubic Taylor lower bound exp(-t)>=1-t+t^2/2-t^3/6.
It does not establish full curvature-cell acceptance.

```python
from fractions import Fraction as F
from itertools import product
n=0
for i,j,k in product(range(1,65),range(1,9),range(0,65)):
    l=F(1,2)+F(i-1,128); z=l+(1-l)*F(j,8)
    b=F(k,128); H=b*b/4; h=H*F(j,8)
    v=z/(1+z)**2; w=z*z/(1+z*z)**2
    vl=l/(1+l)**2; r=1-2*v
    A=1-4*v*h; B=1-16*w*h*(1-h)
    C=(4-8*vl)*H; D=1-4*H
    assert A>0 and B>=D>0 and 0<=A*A-B<=C
    assert r*r*B <= (1-2*vl)**2*A*A
    assert (A*A-B)/B <= C/D
    n+=1
print(n)
mesh=[]; k=0
while k<1024:
    step=1 if k<128 else 2 if k<256 else 4 if k<512 else 8
    m=min(k+step,1024)
    mesh.append((F(k,128),F(m,128))); k=m
count=0
for i,j,(_,bh) in product(range(64),range(-12,0),mesh):
    thi=F(65+i,128)*F(2)**j
    l=max(F(0),1-thi+thi**2/2-thi**3/6)
    b=thi*bh
    if l<F(1,2) or b>F(1,2): continue
    v=l/(1+l)**2; H=b*b/4
    loss=(4-8*v)*H/(2*(1-4*H)); ru=1-2*v
    assert 0<=loss and F(1,2)<=ru<=F(5,9)
    count+=1
print(count,64*12*len(mesh))
```

Output: 33280, and 225762 of 245760 fine-level rectangles.
These rectangles are elementary input evaluations, not the 1536
parameter boxes or complete curvature integrals. No acceptance
of those integrals is claimed here.

## Verification and handoff

Local pinned Lean/Lake/gh unavailable and git DNS failed, so
`python3 scripts/check_research.py --base origin/main` could not
run. The Lean source is an unverified candidate pending pinned
Research CI and independent review. Keep #223 and #1 open.
Next: replace the fine-level ratioUpper/lossLower fields in the
actual rational phase replay, retain the individual log boxes,
then prove the accumulated moments and integral acceptance.
No protected changes, no native proof shortcuts.
