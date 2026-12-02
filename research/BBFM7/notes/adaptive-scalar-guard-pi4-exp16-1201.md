# Same-cell scalar guard with a cheap directed exponential bound

Refs #1, #228, #442, #507, #508, #512, #519, #521, #524, #525.
Independent branch from #508 exact Research-successful a980447b592bcb231278303d9065d8d6a5008c25
(run 46638398501); the previous requested branch name was already in use,
so this branch is `agent/bbfm7-scalar-guard-pi4-exp16-1201`.

## Mathematical delta

The original ten physical intervals and D witnesses of #507 are unchanged.
For the actual reserve of #508 use
`G/2=(191/96*root.vl+(22/3)*(1-2/2048)*child.ul)/2`.
Use the exact closedTail and closedEven formulas of #479, not an additional
integral assumption. For x>=0, exp(x/16)>=1+x/16 implies
exp(-x)<=(1+x/16)^(-16). Using pi<4, the initial half-Gaussian moment
sqrt(pi/d)/2 is bounded above by any A>=0 with 1<=d*A^2.
Each following moment is bounded using its rational recurrence.
No high-precision exp, sqrt, rational gcd replay, or native proof shortcut
is required. Each guard uses small directed rational constants and each
of the ten cells is a separate Lean module.

`all_accepted` proves all closed guard fields; `scalar_guard` gives the
exact #479 scalar sufficient inequality with an extra margin 1/20
for every real V>=vl*n. These are Lean candidates until CI passes.
The formula definitions are identical to #479's closed scalar expressions.
The separate transport module proves the normalized quartic, square, adverse,
cubic, damping, high-arc and cutoff inequalities from the actual same-cell
source bounds, and `pointwise_transport` yields the #479 lowComparison
inequality from the normalized #512 payment. `physical_count_lower`
proves the physical lower count from m>=2048 and N>=49.
No new partition, source law, or moment hypothesis is introduced.

## Independently executed exact Python Fraction replay

The previous #507 formula with the #508 two-layer reserve was independently
reproduced with minimum 100327/500000; the old three-layer variant also
has that minimum. For this simpler certificate, independently computed
exact margins:
0.440147924082, 0.182156385109, 0.140743758563, 0.074896506390,
0.073323368925, 0.085728323976, 0.075868021950, 0.069208600982,
0.073698045649, 0.089488771710.
All ten exceed 1/20; minimum 34604300491/500000000000.
Each tail upper bound was obtained by rounding exp upper and then the
closed tail product upward on the existing 10^6 grid. The Gaussian initial
bound uses upward sqrt of 1/d (integer square root of the scaled rational,
plus one grid unit); successive moments are rounded upward after each
recurrence. The quartic Q is twice #507 C4 including the doubled pad.
The table is recorded literally in BBFM7AdaptiveScalarData, and the
closed guards check the necessary inequalities, independent of its producer.

## Boundary

This is not source-level LC and does not certify the actual variance,
cubic or quartic comparison: those are the separate #524/#525 source
transports. The actual reserve is from verified #508, with cell comparison
in #521/#516. The normalized pointwise phase is #512/#521. The adapter
from these scalar definitions to #479's repaired integral theorem #519
and the exact numB endpoint remains. No additional assumptions may be
left at the terminal theorem. Local Lean/Lake/gh absent, direct Git DNS
failed; mandatory local verifier and kernel audit were not run. Do not
merge or close tasks before exact-head Research and review.

## Reproducer for the scalar arithmetic

Using Python Fraction, the following computes the table values; exact
integer square root is used, never a binary floating point comparison.

```python
from fractions import Fraction as F
from math import isqrt
B=[0,4,9,19,41,56,66,75,83,90,96]
D=[284,393,396,344,408,406,381,367,360,358]
g=10**6; pad=F(1,10**12)
def down(x): return F(x*g//1,g)
def up(x): return -down(-x)
def sl(x): return F(isqrt((x*g*g)//1),g)
def even(d):
    u=[sl(1/d)+F(1,g)]
    for i in range(4): u.append(up(u[-1]*(2*i+1)/(2*d)))
    return u
def tail(d,s):
    e=up(1/(1+d*s*s/16)**16)
    return up(e*(s/(2*d)+1/(4*d*d*s)))
for j in range(10):
    l,z=F(B[j],288),F(B[j+1],288)
    n=max(F(49),2048*l); ds=F(D[j],1000)
    rows=[]
    for w in [1,2,4,8,16,32]:
        a=down(l**(w-1)/(1+z**w)**2)
        b=up(z**(w-1)/(1+l**w)**2)
        c=down(l**(2*w-1)/(1+z**(2*w))**2)
        e=up(z**(2*w-1)/(1+l**(2*w))**2)
        dn=1-z*b*min(F(4),F(w,4)**2)
        dm=1-z*e*min(F(4),F(w,2)**2)
        assert dn>0 and dm>0
        J=up(w*w*max(2*b*(1-l**w)/(1+l**w)/dn,
                     8*e*(1-l**(2*w))/(1+l**(2*w))/dm))
        Q=up(w**3*b*z*b/(2*dn))
        rows.append((w,a,b,c,J,Q))
    vl=down(sum(2*w*a*(1-F(w,2048)) for w,a,b,c,J,Q in rows))
    vu=up(sum(2*w*b for w,a,b,c,J,Q in rows)+pad)
    J=up(sum(row[4] for row in rows)+pad)
    Q=up(2*(sum(row[5] for row in rows)+pad))
    root=rows[0][1]; child=rows[1][3]
    R=(F(191,96)*root+F(22,3)*(1-F(2,2048))*child)/2
    d=down(R/vu); dh=down(F(9,10)*(root-2/n)/vu)
    q=up(Q/(vl*vl*n)); S=F(32,31)
    c2=up(S*ds**2/(2*vl)); c4=up(S*ds*J/(6*sl(n)*vl**2))
    c6=up(S*J**2/(72*n*vl**3)); s0=down(sl(vl*n)/4)
    ep=up(1/(12*vl*n)); u=even(d); v=even(F(1,2))
    margin=F(5,4)-tail(dh,s0)-F(1,50000)-tail(F(1,2),s0)\
        -ep*v[2]-q*v[3]-c2*u[2]-c4*u[3]-c6*u[4]
    assert margin>F(1,20)
    print(j,margin)
```
