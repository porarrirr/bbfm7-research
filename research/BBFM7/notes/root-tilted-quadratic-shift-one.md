# Root-tilted quadratic shift-one payment

Task: #228; root problem: #1. Claim: 7305207833.
Base: PR #444, exact head 412a3c89342e72256ed50a099a1b107ae6e97dbf.
The variance-sign module is copied byte-for-byte from #445 at
777ce0defc05498a3a7d2ac9775f2f45abf9a3e8. These are dependencies, not
new results credited to this branch. Both were pending CI when inspected.

## Mathematical change

The root angular damping recovery in #444 pays a linear term
E[W |f|] by Cauchy-Schwarz, with W=exp(2 c L_0). That does NOT by itself
pay E[W f^2] using the already available unweighted second moments.
A Cauchy-Schwarz application there would demand a fourth moment.
Instead change only the root distribution.

Write p_i=z^(2^i)/(1+z^(2^i)), r=rho(z)=1-2p_0(1-p_0), q=exp(2c),
where c=p_0(1-p_0)(1-cos(theta)). Let w_i be the actual finite
root excess weights (not independent geometric weights). Since
w_(j+1)<=r w_j, multiplying them by q^j yields ratio r'=rq.
All child conditional distributions are unchanged.

For the normalized new root law:

- (1-r') E_q L_0 <= r'
- (1-r')^2 E_q L_0^2 <= r'(1+r')
- (1-r') E_q L_0^2 <= (1+r') E_q L_0

Consequently the actual shifted square obeys
E_q[(a L_0-1)^2] <= 1+max(0,a^2(1+r')/(1-r')-2a) r'/(1-r').
The signed first moment is retained rather than discarded.

On 0<=theta<=1/2, 2c<=v/4, v=p_0(1-p_0).
The elementary exponential inequality (1-x)e^x<=1 gives
rq<=1-7v/4<1. The finite geometric MGF bound gives
M=E[q^L_0] <= Mbar=(1-r)/(1-rq) <= 8/7.

Let A_i=p_(i+1)/(2p_i), B_i=p_(i+1)/2.
The unchanged conditional transition gives the propagated caps

F_0=p_0 r'/(1-r'), G_0=p_0^2 r'(1+r')/(1-r')^2,
F_(i+1)=A_i F_i+B_i+1/2,
G_(i+1)=A_i^2 G_i+(2A_i B_i+A_i)F_i+B_i^2+B_i+3/4.

These are actual root-tilted marginal first and second moment bounds
for every depth, not presumed moments of independent variables.

Put a_i=2*2^i*(p_i-p_(i+1)), and Dloss=sum_i a_i L_i.
For i>0 cap the i-th squared contribution by
C_i=min((a_i/p_i)^2 G_i, a_i^2 floor(m/2^i)^2).
At i=0 use the signed centered cap above. Weighted Minkowski gives
H=sum_i sqrt(Mbar C_i) and

sqrt(E[W (Dloss-1)^2]) <= H.

With U and T the existing literal fourth and cubic budgets, weighted
Cauchy-Schwarz then yields

E[W (U+(theta |Dloss-1|+T)^2/2)]
 <= Mbar U + (theta H+sqrt(Mbar)T)^2/2.

This closes the previously missing quadratic moment input, without
a fourth-moment hypothesis, a bad-path event, or a changed deeper
law. The deterministic recovered reserve R from #444 is used unchanged.
For z<=1/3 the variance sign from #445 implies V_actual<=V_ref pathwise.
At the exact shift-one saddle k=refMean-1, the new reference comparison is

phase(numB(2*m),z,k,theta)
 >= exp(-V_ref theta^2/2)
    - exp(-R+2B) [ Mbar U+(theta H+sqrt(Mbar)T)^2/2 ].

Here B>=rootCost is the deterministic angular cutoff and m<2^(d+1)
ensures the literal polynomial identification. No unknown moment or
variance-sign premise remains in this pointwise statement. Its
numerical sufficiency after signed curvature integration is NOT yet
established.

## New Lean candidates (not yet kernel verified)

- BBFM7RootTiltedQuadratic.lean (861d32c4f4fc829e591bec5961cc22e1a4956f3f):
  tilted_root_moments, tilted_center_square, actual_weighted_marginal,
  tilted_all_depth_moments, angular_ratio.
- BBFM7RootTiltedLoss.lean (3b66a31f042edc7f50c47399816dcf54875743fa):
  rootMass_le, actual_weighted_shift_one, actual_angular_shift_one.
- BBFM7RootTiltedReference.lean (ffa660a9525a0944a488f1356b7ba41c6ead4e81):
  actual_quadratic_payment, actual_source_reference_lower.

## Independent exact diagnostic

Python Fraction enumeration of the same binary prefix conditional
probabilities, m=1..16, z in {1/32,1/8,1/6,1/3,1/2,8/9,1},
q in {1,1+(1-r)/8,1+(1-r)/4}. Test normalization, tilted MGF cap,
relative second moment, recursive moment caps, signed root cap,
capacity cap and final weighted centered-square bound. The only
square root is an upward rational bound obtained by integer isqrt.

Actual output:
```
PASS: 336 root-tilt cases, 1134 marginal levels, 7098 enumerated original paths; all checks exact rational (upward rational square roots).
```

Reproduction (Python 3; no external libraries):

```python
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
def p(z): return z/(1+z)
def rho(z): return (1+z*z)/(1+z)**2
@lru_cache(None)
def mass(m,a,z):
    if not m: return F(1)
    return sum(rho(z)**(m-j)*mass(m//2,j//2,z*z) for j in range(a+1))
def paths(m,a,z,n):
    if n==0:
        yield (),F(1)
        return
    for j in range(a+1):
        w=rho(z)**(m-j)*mass(m//2,j//2,z*z)/mass(m,a,z)
        for tail,v in paths(m//2,j//2,z*z,n-1):
            yield (m-j,)+tail,w*v
def sqrt_up(x):
    assert x>=0
    S=10**12
    u=isqrt(x.numerator*S*S//x.denominator)
    return F(u+(u*u*x.denominator<x.numerator*S*S),S)
cases=levels=path_count=0
for m in range(1,17):
    n=m.bit_length()
    for z in map(F,['1/32','1/8','1/6','1/3','1/2','8/9','1']):
        ps=list(paths(m,m,z,n)); path_count+=len(ps)
        assert sum(w for _,w in ps)==1
        for q in [F(1),1+(1-rho(z))/8,1+(1-rho(z))/4]:
            cases+=1
            r=rho(z)*q
            assert r<1
            W=sum(w*q**ls[0] for ls,w in ps)
            M=(1-rho(z))/(1-r)
            assert W<=M
            def E(f): return sum(w*q**ls[0]*f(ls) for ls,w in ps)/W
            E1,E2=E(lambda ls:ls[0]),E(lambda ls:ls[0]**2)
            assert (1-r)*E1<=r and (1-r)**2*E2<=r*(1+r) and (1-r)*E2<=(1+r)*E1
            zz=z; B1=p(z)*r/(1-r); B2=p(z)**2*r*(1+r)/(1-r)**2
            coeff=[]; caps=[]
            for i in range(n):
                levels+=1
                pi,pp=p(zz),p(zz*zz)
                a=2*2**i*(pi-pp); coeff.append(a)
                assert E(lambda ls:pi*ls[i])<=B1 and E(lambda ls:(pi*ls[i])**2)<=B2
                if i==0:
                    cap=1+max(0,a*a*(1+r)/(1-r)-2*a)*r/(1-r)
                    assert E(lambda ls:(a*ls[i]-1)**2)<=cap
                else:
                    cap=min((a/pi)**2*B2,a*a*(m//2**i)**2)
                    assert E(lambda ls:(a*ls[i])**2)<=cap
                caps.append(cap)
                A,B=pp/(2*pi),pp/2
                B1,B2=A*B1+B+F(1,2),A*A*B2+(2*A*B+A)*B1+B*B+B+F(3,4)
                zz*=zz
            H=sum(sqrt_up(M*c) for c in caps)
            assert W*E(lambda ls:(sum(a*l for a,l in zip(coeff,ls))-1)**2)<=H**2
print(f'PASS: {cases} root-tilt cases, {levels} marginal levels, {path_count} enumerated original paths; all checks exact rational (upward rational square roots).')
```

## Verification boundary and next action

The execution environment has no Lean, Lake, or gh and direct git clone
failed DNS. The mandated local
`python3 scripts/check_research.py --base origin/main`
could not be executed. Connector commits and draft PR are used instead;
no protected source, toolchain, audit, or existing module is modified.
The code is an uncompiled proof candidate and the above finite diagnostic
is not Lean evidence. Do not merge without successful Research verification
and dependency review.

Next: verify the exact head with Research CI, repair any elaboration
failures, then integrate the explicit signed lower bound against the
actual curvature kernel and the independent high-arc bound of #443.
Prove positive total curvature uniformly on the required large-tilt
domain (or locate a quantitative deficiency in this estimate). This
branch does not settle that integral, #228, or the registered conjecture.
