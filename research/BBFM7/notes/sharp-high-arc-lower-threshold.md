# Sharper literal high arc at one quarter of the current row threshold

Refs #1, #200, #206, #216, #160, #162, #273/#277.
Status: elementary mathematical proof and new Lean proof candidate; not yet
kernel verified. Parent #206 head 8d33e3c350a3e6061b3ef2741125235354a78f71
passed Research run 46546323992.

## Result

For m>=2048, 0<=lambda<=1/4 and 1/4<=theta<=pi, put
z=exp(-lambda), t=z exp(i theta). For the literal source F=P_m=numB(2m)
and the two actual root-deleted polynomial families, the following
bound holds:

    |F(t)| <= 2 exp(-m/30) F(z).

In the middle arc [1/4,1/2] the prefactor 2 can be omitted.
This extends #206's m>=8192 and lambda<=1/16 high arc to a fourfold
larger lambda domain and fourfold smaller row threshold, while
strengthening the exponent from -m/150 to -m/30. Only the high arc is
being improved, not the complete analytic row threshold.

## Middle arc: retain two literal nonroot levels

For any y in [0,1], v(y)=y/(1+y)^2 is nondecreasing. In fact
y-a(1+y)^2 - (l-a(1+l)^2)=(y-l)(1-a(2+y+l))>=0 for
l<=y<=1 and 0<=a<=1/4. Since z>=3/4, it follows by rational
endpoint comparisons that v(z^2),v(z^4)>=9/50 and v(z^8)>=2/25
(use z^4>=81/256 and z^8>=1/10).

Write f_w=(1+t^w)/(1+z^w). Exactly
|f_w|^2=1-4 v(z^w) sin^2(w theta/2).
For theta in [1/4,1/2], elementary Taylor lower bounds give
sin(theta)>=23/96, sin(2 theta)>=5/12, sin(4 theta)>=2/3.
For the last inequality use x=4 theta in [1,2] and
6(x-x^3/6-2/3)=(2-x)(x^2+2x-2)>=0.
There is no assumption about monotonicity of sin past pi/2.

Therefore both alternatives for each group at stride 2 are bounded
by exp(-1/25), and those at stride 4 by exp(-7/100):
|f_2|^2,|f_4| <= exp(-1/25);
|f_4|^2,|f_8| <= exp(-7/100).
The exact literal recurrence always contains floor(m/2) groups at
stride 2 and floor(m/4) at stride 4, regardless of the chosen path
cutoffs. The root deletion costs nothing at these nonroot levels.
Apply #206 two_layer_envelope to each actual root term, bounding the
remaining factors by 1, then sum with the triangle inequality.
The product bound is at most

    exp(-floor(m/2)/25 - 7 floor(m/4)/100)
      <= exp(-3m/80 + 29/400)
      <= exp(-m/30),

for m>=2048. This does not assume independence of path choices.

## Upper arc: quarter-lag split

For theta in [1/2,pi], 1-cos(theta)>=1/9 by the same Taylor
bound at theta/2=1/4 and cosine monotonicity. v(z)>=6/25
by the rational endpoint at 3/4. Thus |f_1|<=exp(-2/75).
The literal root geometric-tail ratio r=1-2v(z)<=5/8.
Split the actual normalized mass at l>=floor(m/4) using
#206 root_bad_le. Its total contribution is <=
(5/8)^floor(m/4) <= exp(-3 floor(m/4)/8) <= exp(-m/30).
Otherwise 2j-q>=3m/2-2 retained unit bits remain, including the
q=0,1,2 deletions. Their total bound is
exp(-(2/75)(3m/2-2))<=exp(-m/30).
All other normalized factors have modulus <=1.
Add the two contributions. This uses the verified actual root
mass, not a surrogate probability or independence hypothesis.

## Uniform tail payment and implications

If N=m lambda>=4, the beta interval has upper endpoint pi*m/N.
The lattice curvature multiplier is <=beta^2. Bounding the high
arc by the volume of this entire interval, its scaled curvature
contribution is <=(2/3) pi^3 m^3 N^(-3/2) exp(-m/30)
<=(16/3)m^3 exp(-m/30). The scaled density contribution is smaller
(for m>=2048 and N>=4, bound it by 4m exp(-m/30)).
For m>=2048, m/2048<=exp((m-2048)/90); cubing gives a monotone
bound by the value at 2048. Taylor through degree three gives
exp(7/10)>2. As 2048/30>96*(7/10), the exact rational upper
bound for the scaled curvature cost is

    (16/3)*2048^3/2^96 < 10^-18.

The Lean module supplies the source and root-deleted high-arc
theorem candidates plus the scalar budget. The Fourier integration
and actual low-frequency certificates remain separate.

The target m>=2048 would admit N<=512 with lambda<=1/4, so the
high arc no longer prevents attempting the entire necessary #277
shoulder certificate at this threshold. The pointwise low-frequency
phase enclosures, deletion/fine cutoff estimates, multiplier
intervals, and actual middle/outer overlap must be recomputed or
proved there. The #158 high and moderate tilt bounds and small-edge
connection still need an independent lower-threshold proof. Moreover
the core-only route has a separate count-absorption threshold; the
direct P_m estimates in #158/#160/#162 could bypass it if every
remaining edge and connection is proved for P_m itself. No new
global row threshold is asserted. If all those other obligations
were eventually discharged at m>=2048, the finite bridge would
shrink from 402657275 to 20972539 half-row local checks, computed
by the exact degree recurrence c_m=c_(m-1)+2 lowbit(m)-1.
This is a conditional planning comparison, not new finite coverage.

## Exact scalar diagnostics

```python
from fractions import Fraction as Q
from math import factorial
assert Q(6,25)*(1+Q(3,4))**2 <= Q(3,4)
assert Q(9,50)*(1+Q(81,256))**2 <= Q(81,256)
assert Q(3,4)**8 >= Q(1,10)
assert Q(2,25)*(1+Q(1,10))**2 <= Q(1,10)
assert 4*Q(9,50)*Q(23,96)**2 >= Q(1,25)
assert 4*Q(9,50)*Q(5,12)**2 >= 2*Q(1,25)
assert 4*Q(9,50)*Q(5,12)**2 >= Q(7,100)
assert 4*Q(2,25)*Q(2,3)**2 >= 2*Q(7,100)
assert 2*Q(23,96)**2>=Q(1,9)
assert Q(6,25)*Q(1,9)==Q(2,75)
assert 1-2*Q(6,25)<=Q(5,8)
assert (Q(3,80)-Q(1,30))*2048 >= Q(1,50)+Q(21,400)
assert (Q(1,25)-Q(1,30))*2048>=Q(4,75)
assert (Q(3,32)-Q(1,30))*2048>=Q(9,32)
assert sum(Q(7,10)**i/factorial(i) for i in range(4))>2
assert Q(2048,30)>96*Q(7,10)
assert Q(16,3)*2048**3/2**96<Q(1,10**18)
print('PASS all 17 rational scalar comparisons')
for maxm in [2047,8191]:
    c=tests=0
    for m in range(1,maxm+1):
        c+=2*(m&-m)-1
        if m>=3: tests+=c
    print(maxm,c,tests)
```

Executed: PASS all 17; rows 2047 and 8191 have centers 20481 and
98305 and check counts 20972539 and 402657275 respectively.
The check is exact Python rational arithmetic, not kernel verification.

## Environment and verification

Local Lean/Lake/gh absent and direct git DNS failed. Mandatory
local scripts/check_research.py cannot run; connector equivalents
used for claim, branch and commits. Draft pending pinned CI and
independent review. No protected or pre-existing file edits.
No new axioms or proof shortcuts. Keep #200 and #1 open.
