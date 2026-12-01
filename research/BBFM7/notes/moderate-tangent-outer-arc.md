# Moderate exterior-arc payment by an elementary tangent (BBFM7 #446)

## Scope and evidence

Goal: on the entire moderate domain `m >= 2048`, `1/3 <= z <= 8/9`, for every coefficient index k, use one of the original 55 cutoffs from the moderate certificate to prove
```
V sqrt(V) * integral_[a,pi] 2(1-cos theta) |phase(numB (2*m),z,k,theta)| <= 1/250
```
Here V is the literal finite dyadic reference variance at depth log2(m)+1. This pays the exterior arc without using any moment premise, signed low-arc margin, independence premise, or finite bound on m. It is not a proof of positivity of the remaining low arc or of BBFM.RevisedConjecture7.

Dependencies: #410 exact head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6 (successful Research verification); #308 exact head e0c0408a41f17df96bd1f883d49ccec53a914ff9 (run 46570322607 success), copied byte-identical BBFM7UncutRootDamping because that module is not in the #410 base. The high-phase normalization follows #443, with its reported source_mass_eq namespace error addressed; the exterior-arc strategy and explicit first-slab bound below are new. The original 55 cutoff triples are from #463/#466. No new dependence on the unverified moderate residue or moment proofs.

## Mathematical argument

Write M=2048, w_i=2^i, v(t)=t/(1+t)^2. For a cell [l,u] in z, the variance satisfies
```
V <= m U, U >= sum_{i=0..8} 2*w_i*v(u^w_i) + 10^-12.
```
Indeed the true capacity is floor(m/w_i) <= m/w_i; v is increasing on [0,1]. For i>=9, the summand per row is at most 2*w_i*(8/9)^w_i. Consecutive majorants have ratio 2*(8/9)^w_i <= 1/2, so the finite tail is <= 4*512*(8/9)^512 < 10^-12. No infinite interchange or asymptotic assertion is required.

Define the following explicit lower reserve at the upper endpoint b of a frequency slab:
```
R(l,b) = sum_{i=0..8, w_i*b<=2} (w_i/2)*(1-w_i/M)
   * min(2*v(l^w_i)*(1-(b*w_i/2)^2/6)^2,
         4*v(l^(2*w_i))*(1-(b*w_i)^2/6)^2).
```
For every 0<=theta<=b, sin x >= x-x^3/6 and 1-cos(2x)=2 sin^2(x) give the two half-angle lower bounds (the lower approximations to the sine are nonnegative since x<=2). Each supported path has exactly the dyadic group structure from #410: either two original Bernoulli bits or one merged bit, with capacity floor(m/w_i). The cost is at least the smaller of these two angular payments. Also floor(m/w_i)*w_i >= m-w_i >= m*(1-w_i/M). Omitting the other nonnegative payments yields
```
|phase| <= exp(-m R(l,b) theta^2).
```
This is a bound on the actual normalized polynomial: retained-zero damping on each supported path, followed by the existing jointPhase equality and monotonicity of the actual expectation. No conditioning on good paths.

First slab [a,2a]. Choose positive rational D <= R(l,2a), such that M*D*a^2 >= 8. For theta>=a,
```
theta/a <= exp((theta-a)/a)
theta^2 >= a^2+2*a*(theta-a)
2/a <= m*D*a/4
theta^2 exp(-m*D*theta^2)
 <= a^2 exp(-m*D*a^2) exp(-(7/4)*m*D*a*(theta-a)).
```
Since 2(1-cos theta)<=theta^2, elementary integration gives an unnormalized payment at most (4/7)*a/(m*D)*exp(-m*D*a^2).

By AM-GM, U sqrt(U) <= U(U+1)/2. Also sqrt(m) <= 46*(m/M) and (m/M) <= exp((m-M)/M); hence sqrt(m)*exp(-m D a^2) <= 46*exp(-M D a^2). Thus the normalized first payment is at most
```
C = U(U+1)/2 * 46*(4/7)*a/D
       / sum_{j=0..20} (M*D*a^2)^j/j!
```
by the positive Taylor terms for exp. This is an exact rational expression, not numerical quadrature.

For the subsequent slabs use t=2^j*a, j=1,2,3,4, when t<=1, with upper endpoint min(2t,1). The four inequalities M*R(l,min(2t,1))*t^2 >= 27 cover [2a,1] (32a>=1). Consequently |phase|<=exp(-27m/M) over that whole interval. Since U<=12 and 2(1-cos theta)<=1, its normalized cost is bounded by
```
L = 78*M*46*(3/8)^27.
```
In detail m sqrt(m) <= M*46*(m/M)^2, and (m/M)^2 <= exp(2(m-M)/M). The exponential decay overwhelms that factor for every m>=M. The verified inequality exp(-1)<=3/8 bounds the remaining constant.

On [1,pi], the audited uncut-root family bound (#308) gives |phase|<=3 exp(-m/6) because v(z)>=3/16, cos(theta)<=11/20, and 9/10*(3/16)>1/6. The curvature weight is <=4 and the interval length <=4. The same volume argument yields
```
H = 48*78*M*46*(3/8)^64.
```
All 55 cells have C<1/300 and U<=12. Hence C+L+H <1/250, uniformly in every row and every k.

## Executed rational check

Python 3 standard library fractions.Fraction and math.factorial only; no floats are used in assertions. The 55 triples are the first three fields of the literal list in BBFM7ModerateArcCertificate.lean (l,u,a are integer grid indices, cutoff a/256).
```python
from fractions import Fraction as F
from math import factorial
M,Q=2048,10000
def down(x):
    return F(x.numerator*Q//x.denominator,Q)
def up(x):
    return -down(-x)
def v(x): return x/(1+x)**2
def point(i): return F(1,3)+F(5*i,9*256)
def reserve(l,b):
    return sum((F(w,2)*(1-F(w,M))*
        min(2*v(l**w)*(1-(b*w/2)**2/6)**2,
            4*v(l**(2*w))*(1-(b*w)**2/6)**2)
        for w in (2**i for i in range(9)) if b*w<=2), F(0))
def check(l,u,a,U_int,D_int):
    l,u,a=point(l),point(u),F(a,256)
    U,D=F(U_int,Q),F(D_int,Q)
    assert 0<=l<=u<=F(8,9) and F(1,32)<=a<=F(1,2)
    assert U==up(sum(2*w*v(u**w) for w in (2**i for i in range(9)))+F(1,10**12))
    assert D==down(reserve(l,2*a)) and D>0 and U<=12
    x=M*D*a*a
    assert x>=8
    C=U*(U+1)/2*46*F(4,7)*a/D/sum(x**j/F(factorial(j)) for j in range(21))
    assert C<F(1,300)
    for j in range(1,5):
        t=2**j*a
        if t<=1:
            assert M*reserve(l,min(2*t,F(1)))*t*t>=27
    return C
# Reproduce with the five-column list in the Lean module:
import re
from pathlib import Path
s=Path("Swarm/Contributions/BBFM7ModerateArcCertificate.lean").read_text()
table=s.split("def cells : List Cell := [",1)[1].split("]",1)[0]
rows=[tuple(map(int,row.split(","))) for row in re.findall(r"⟨([0-9,]+)⟩",table)]
assert len(rows)==55 and rows[0][0]==0 and rows[-1][1]==256
assert all(a[1]==b[0] for a,b in zip(rows,rows[1:]))
costs=[check(*r) for r in rows]
assert 4*512*F(8,9)**512<F(1,10**12)
assert 2*F(8,9)**512<=F(1,2)
L=F(78*M*46)*F(3,8)**27
H=F(48*78*M*46)*F(3,8)**64
assert F(1,300)+L+H<F(1,250)
print(len(rows), float(max(costs)), float(L), float(H), float(F(1,300)+L+H))
```

Executed the equivalent checker before submission: 55/55 cells; maximum C = approximately 0.003104367469899212 (first cell), minimum later exponent approximately 27.935319992015344, L approximately 0.000023175366736473266, H approximately 1.9294110374113278e-19, certified arithmetic sum approximately 0.0033565087000698066. Decimal displays only; inequalities asserted using exact rationals.

## Lean modules and remaining obligations

- BBFM7ModerateSlabDamping: continuous slab damping on the literal numerator using the dyadic-group reserve.
- BBFM7TangentArcIntegral: weighted tangent, elementary integral, normalization and row-uniform volume payment.
- BBFM7ModerateArcSource: literal high phase and finite all-depth reference variance bound.
- BBFM7ModerateArcCertificate: closed per-cell witnesses, contiguous cover, late slab partition and end-to-end target `moderate_upper_arc_cell` / `moderate_upper_arc`.

**Status: mathematical argument + executed external rational arithmetic; Lean proof candidates not yet compiled or kernel-audited.** This environment has no Lean/Lake/Elan/gh and direct git DNS is unavailable, so the mandated local check cannot be run. Submit as draft; fix actual CI diagnostics, then run `python3 scripts/check_research.py --base origin/main` and confirm exact-head Research verification. Only after verification can this exterior payment be considered formally closed. The signed low arc (actual source moment bounds, Gaussian term and approximation errors) still must be proved and assembled, and the other BBFM7 domains and final gluing remain open. The original #463/#466 arithmetic margins alone are not evidence of the required real low-arc inequality.
