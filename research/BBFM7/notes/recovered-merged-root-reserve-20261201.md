# Recovered merged-root reserve (2026-12-01)

Refs #1, #228, #410, #462, #467, #469, #474, #476.
Independent of the ongoing signed integral and root-conditioned Bellman claims.
Base: exact #410 head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6
(Research successes 46587606637 and 46608039804); no existing Lean files changed.

## Mathematical delta

Let v(z)=z/(1+z)^2 and A(z,t)=v(z)(1-cos t). At every angle,
2 v(z^2) <= v(z) for 0 <= z <= 1/3, since
(1+z^2)^2-2z(1+z)^2 = 1-2z-2z^2-2z^3+z^4 >= 1/27.
The identity 1-cos(2t)=2(1-cos t)(1+cos t) then gives
A(z^2,2t)<=2 A(z,t). The squared norm of the actual Bernoulli factor
is exactly 1-2 A(z,t), so its norm is <= exp(-A(z,t)).
For a layer of capacity M and lag L, the angular exponent is
2(M-L) A(z,t)+L A(z^2,2t). Thus the exact minimum of this
linear expression over 0<=L<=M is M A(z^2,2t).
This removes the min branch in the recovered reserve at *every* depth,
including arbitrarily high strides whose angles may alias.

Write R=2m A(z,theta)+sum_{i>=1} floor(m/2^i)
A(z^(2^(i+1)),2^(i+1)theta), truncated at the actual retained depth.
The literal path norm is at most
exp(-R+L_0 [2 A(z,theta)-A(z^2,2theta)]).
The previous polar route discards the second term in brackets.
Using the verified global fourth-order cosine upper bound and
0<=theta<=1/4, it is instead <= K(z) theta^2 where
K(z)=v(z)-(47/24)v(z^2). K>=0 by merge dominance and K<=v.
Consequently q=1/(1-K/16) is an admissible root weight and is
strictly smaller than q_old=1/(1-v/16) when z>0. All nonnegative
root-weighted payoffs on the literal joint law decrease, so every
existing certified old-q payoff upper bound remains valid.
The actual root MGF is bounded by
(1-rho)/(1-rho*q)=2v(1-K/16)/(2v-K/16), rho=1-2v.
At z=1/3 the loss coefficient is exactly 3/50 of its old value
and the geometric MGF upper bound falls from about 1.02016129 to
1.00117408. This is not a claim that the exact actual root MGF attains either cap.

For l<=z<=Z and r_w=l^(w-1)/(1+Z^w)^2, the actual unrounded
continuous scalar lower bound is R >= m*z*g*theta^2, with
g = (191/192)r_1 + 4(1-2/2048)(11/12)r_4
  + 8(1-4/2048)(2/3)r_8.
It is valid at every m>=2048 and depth>=3, since the discarded
tail costs are nonnegative and floor(m/w)*w>=m*(1-w/2048).
The earlier G/2 is no larger: its minimum can only be smaller than
its merged branch and all its r_w are rounded down. This replaces
the missing real-source G transport in #476, with no interpolation
in m or theta and no supplied reserve hypothesis.
Combining with the literal joint law gives the new weighted payment
endpoint for any nonnegative payoff, directly applicable to the
polar centered square and the adverse positive-part cost.

## Diagnostics (executed locally, exact Fraction arithmetic)

```python
from fractions import Fraction as F
G=10**16
def down(x): return F((x*G).__floor__(),G)
def v(z): return z/(1+z)**2
def rlo(l,Z,w): return l**(w-1)/(1+Z**w)**2
for n in range(1,1001):
    z=F(n,3000); v0=v(z); v1=v(z*z)
    k=v0-F(47,24)*v1
    assert 0<=k<v0
    q=1/(1-k/16); q0=1/(1-v0/16); r=1-2*v0
    assert 1<=q<q0 and r*q<1
    for c in [F(-1),F(-2,3),F(0),F(1,3),F(1)]:
        a=v0*(1-c); b=v1*(1-(2*c*c-1))
        assert 0<=b<=2*a
        assert (1-2*a)**2<=1-2*b
for j in range(32):
    l,Z=F(j,96),F(j+1,96)
    orig=down(rlo(l,Z,1))*F(191,192)
    for w in (2,4):
        orig+=F(w,2)*(1-F(w,2048))*min(
            2*down(rlo(l,Z,w))*(1-F(w*w,192)),
            4*down(rlo(l,Z,2*w))*(1-F(w*w,48)))
    new=rlo(l,Z,1)*F(191,192)+4*(1-F(2,2048))*rlo(l,Z,4)*F(11,12)+8*(1-F(4,2048))*rlo(l,Z,8)*F(2,3)
    assert orig<=new
    kap=1/(1+l)**2-F(47,24)*rlo(l,Z,2)
    assert kap>=0
    for i in range(11):
        z=l+(Z-l)*F(i,10)
        if z==0: continue
        assert 0<=v(z)-F(47,24)*v(z*z)<=z*kap
        for m in [2048,2049,2051,9999]:
            actual=m*v(z)*F(191,192)+(m//2)*8*v(z**4)*F(11,12)+(m//4)*32*v(z**8)*F(2,3)
            assert m*z*new<=actual
```

1000 rational tilts, 5000 rational cosine samples, 32 G comparisons,
351 nonzero cell/sample pairs and 1404 floor-capacity comparisons passed.
These checks are independent diagnostics, not Lean verification or a
complete curvature replay.

## Status and next integration

New candidate theorems: literal_root_reserve, literal_improved_q_envelope,
continuous_recovered_reserve, literal_cell_envelope, actual_root_mass,
actual_weighted_cell_payment, actual_weighted_payment_le_old.
All are written against the actual #410 path/conditional definitions.
No numerical acceptance premise, supplied reserve, or new axioms.
Local Lean/Lake/elan/gh are absent and git ls-remote failed with
"Could not resolve host: github.com". Therefore the mandatory local
python3 scripts/check_research.py --base origin/main and axiom audit
were NOT executed; these are uncompiled Lean proof candidates.
Require exact-head Research CI and repair. The bound on G and the
new root weight do not by themselves establish all 32 margins in
Lean; link to #476's rounded rows, #467/#474's weighted moments,
the signed polar factor theorem, and the actual integral. #462's
Research 46618385666 failed on polar factors and memory in replay.
Do not close #228 or #1, do not merge before exact-head verification.
