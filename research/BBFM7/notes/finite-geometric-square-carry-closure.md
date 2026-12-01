# Finite geometric resolvents for the constrained carry comparison

Root #1, task #446, claim 7306597551. Related #458, #459, #461,
#463. Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

## Result and evidence boundary

This work attacks the finite-to-full comparison moment obligation in #458.
It is not a new parameter mesh. The mathematical argument replaces the
infinite generating-function differentiation by an exact finite polynomial
resolvent, a uniform directed remainder, and a finite common-box sandwich.
It retains every carry inequality, both parities and the mixed moment.
It then eliminates the artificial finite cutoff by an elementary power
inequality. The final Lean candidate `exact_forward_comparison` is
the finite-comparator-facing endpoint, with no assumed infinite moments,
cutoff acceptance, convergence premise, or derivative interchange.

The source-to-finite-comparator inequality is still an input. Concurrent
#461 offers the appropriate actual-source candidate; #463 is an
alternative positive-residue route. This branch has no dependency on
their unverified code. Neither the literal Fourier integral nor the
terminal LC theorem is claimed here.

## 1. Finite scalar identity

For q(x)=a+b*x+c*x^2 and 0<=r<1 put

    T_r q(x) = a/(1-r) + b*r/(1-r)^2 + c*r*(1+r)/(1-r)^3
             + (b/(1-r)+2*c*r/(1-r)^2)*x + c*x^2/(1-r).

Expansion verifies T_r q(x)=q(x)+r*T_r q(x+1).
Finite telescoping therefore gives, for any natural n,

    sum_{j<n} r^j q(x+j) = T_r q(x)-r^n T_r q(x+n).

For a shifted square q(x)=(A+B*x)^2, the resolvent is

    (A+B*x+B*r/(1-r))^2/(1-r)+B^2*r/(1-r)^3,

nonnegative without a sign restriction on A or B. Thus the omitted
finite remainder is nonnegative for squares. For a signed polynomial,
replace its three coefficients by their absolute values, denoted |q|_c.
For x>=0, |T_r q(x)|<=T_r |q|_c(x), because each monomial resolvent is
nonnegative. The quantity E_q(n)=r^n*T_r |q|_c(n) is nonnegative and
nonincreasing by the same telescoping identity. Hence a signed sum of
finitely many polynomial-exponential terms has a uniform error bound
sum E_q(K) for *every* cap n>=K.

## 2. Exact constrained moment recurrence

The free comparison law on h=d+1 coordinates l_0,...,l_d has weight
product r_i^l_i and exact constraints l_i<=2*l_(i+1)+eps_i,
eps_i in {0,1}. Its score is X=sum B_i*l_i.

Fix last lag l. Let Z,U,V be the unnormalized mass, score and score
square, respectively. Initially (Z,U,V)=r_0^l*(1,B_0*l,(B_0*l)^2).
For one new level, sum each old quantity over j<=2*l+eps, writing the
three sums as A,C,D; the new triple is exactly

    r^l*(A, C+B*l*A, D+2*B*l*C+(B*l)^2*A).

In particular the mixed term is retained, not approximated as independent.
For each old scalar term s^j q(j), its contribution after the carry is

    r^l*T_s q(0)
      - s^(eps+1)*(r*s^2)^l*T_s q(2*l+eps+1).

Both new bases remain in [0,1). The mass polynomials stay constant,
the first moment polynomials linear, and the second moment polynomials
quadratic. Thus the recurrence yields exact finite rational expressions
for all raw moments at every depth without automatic differentiation.
For the signed square use V-2*S*U+S^2*Z, and apply the termwise
directed remainder before normalizing.

## 3. Uniform common box

Let a common box contain all l_i<K. If the final lag l satisfies
2^d*(l+1)<=K, then every predecessor lies in this box: j<=2*l+eps
implies j+1<=2*(l+1). Induction gives the entire predecessor cone.
Thus for any nonnegative payoff F,

    sum_{l<n} freePay(l) <= sum_{l<K} boxPay(l)
                         <= sum_{l<K} freePay(l)
       whenever 2^d*n<=K.

The lower bound applies to mass, the upper bound to the shifted-square
payoff. The ratio therefore has a single upper bound

    (Q + E_Q(n))/(Z - E_Z(n))

for all such K, provided the denominator is positive and the numerator
upper bound nonnegative. Here Q,Z are the exact closed expressions
from Section 2.

To eliminate the artificial n, finite induction gives
r^k*(1+k*(1-r))<=1 for 0<=r<1. For any eta>0 choose k>1 with
k>9*C/(eta*(1-r)^3), where C is the sum of the nonnegative coefficients
of T_r |q|_c. Then, using n=3*k,

    E_q(3*k) <= (1/(k*(1-r)))^3 * C*(3*k)^2
             = 9*C/(k*(1-r)^3) < eta.

A finite list of terms has a simultaneous arbitrarily small error by
taking the maximum of the individual cutoffs. No infinite sums are
introduced. The all-zero path shows Z>=1, and the finite squares show
Q>=0, by contradiction using arbitrarily small finite errors.
If a fixed A satisfies the finite-box comparison A<=boxSquare(K)/
boxMass(K) for every K>=m, choose eta small enough to contradict
A*Z>Q, and take K=max(m,2^d*n). This proves A<=Q/Z exactly.

The forward conditional enumeration is the same finite sum as the
backwards recurrence: split off l_0, apply finite Fubini, and use
(j+1-eps)/2<=l iff j<=2*l+eps. The new module
CarryBoxOrder formalizes this seam for arbitrary payoffs. The inclusive
cap k in #461 corresponds to the exclusive cap K=k+1 here.

## 4. Connection to the actual moderate saddle

The literal law comparison in #461 (or #458's MLR candidate) has the
needed form for every sufficiently large finite common box. For h>=1
set d=h-1, eps_i=(m/2^i)%2, and R_i the comparison geometric ratios.
For the adverse-square payoff H_S(x)=max(0,x*(x-2*S)) on x>=0,
H_S is increasing and H_S(x)<=(x-c)^2 whenever 0<=c<=S.
Thus combining that source comparison with exact_forward_comparison
mathematically gives E_actual H_S(D_low)<=Q(c)/Z without a supplied
moment or unbounded-law premise. Likewise
4*t*(x-S)_+ <= (x-S+t)^2, t>0, yields the required adverse first
moment using Q(S-t)/(4*t*Z). The actual mean loss bound and the
analytic signed arc still need to be integrated on an audited source
branch. #461's source comparison is not asserted to be verified.

## 5. Independent exact diagnostics

Python 3 fractions.Fraction, deterministic seed 729, no floating
point. The executed diagnostic checks gave:

    exact resolvent/tail pairs: 1000
    exact carry moment density checks: 648
    uniform remainder checks: 2592
    exact common-box normalized directed bounds: 80

The diagnostics cover signed coefficients, both parities, depths
1..6, exact raw moments including mixed terms, and common box caps
2^(h-1)*16 and one larger for depths 1..4. This is finite diagnostic
evidence, not full-domain acceptance and not Lean kernel evidence.

The following equivalent core of the exact reproducer makes the
recurrence and finite remainder independently testable:

```python
from fractions import Fraction as F
from random import Random
from functools import lru_cache
rng = Random(729)
def val(q,x):
    a,b,c=q
    return a+b*x+c*x*x
def res(r,q):
    a,b,c=q; d=1-r
    return (a/d+b*r/d**2+c*r*(1+r)/d**3,
            b/d+2*c*r/d**2,c/d)
def aff(q,a,b):
    x,y,z=q
    return val(q,a),b*(y+2*z*a),z*b*b
def scale(q,k):
    return tuple(k*x for x in q)
def score(t,B):
    r,z,u0,u1,v0,v1,v2=t
    return r,z,u0,u1+B*z,v0,v1+2*B*u0,v2+2*B*u1+B*B*z
def ext(t,r,B,e):
    s,z,u0,u1,v0,v1,v2=t
    a,b,c=(res(s,q) for q in [(z,0,0),(u0,u1,0),(v0,v1,v2)])
    p=(r,a[0],b[0],0,c[0],0,0)
    k=-s**(e+1)
    a,b,c=(scale(aff(q,e+1,2),k) for q in (a,b,c))
    n=(r*s*s,a[0],b[0],b[1],*c)
    return [score(p,B),score(n,B)]
def moments(ts,j):
    out=[F(0)]*3
    for r,z,u0,u1,v0,v1,v2 in ts:
        for i,v in enumerate((z,u0+u1*j,v0+v1*j+v2*j*j)):
            out[i]+=r**j*v
    return tuple(out)
for _ in range(1000):
    r=F(rng.randint(0,12),13)
    q=tuple(F(rng.randint(-10,10),rng.randint(1,9)) for _ in range(3))
    k=rng.randrange(0,14); n=rng.randrange(k,k+20)
    assert sum(r**j*val(q,j) for j in range(n))+r**n*val(res(r,q),n)==val(res(r,q),0)
    assert abs(r**n*val(res(r,q),n))<=r**k*val(res(r,tuple(map(abs,q))),k)
for h in range(1,7):
    for case in range(12):
        rs=[F(rng.randint(1,12),13) for _ in range(h)]
        bs=[F(rng.randint(0,8),rng.randint(1,5)) for _ in range(h)]
        eps=[rng.randrange(2) for _ in range(h-1)]
        ts=[(rs[0],F(1),F(0),bs[0],F(0),F(0),bs[0]**2)]
        @lru_cache(None)
        def dp(i,j):
            if i==0:
                return rs[0]**j,rs[0]**j*bs[0]*j,rs[0]**j*(bs[0]*j)**2
            a,b,c=(sum(x) for x in zip(*(dp(i-1,k) for k in range(2*j+eps[i-1]+1))))
            x=bs[i]*j;w=rs[i]**j
            return w*a,w*(b+x*a),w*(c+2*x*b+x*x*a)
        for i in range(1,h):
            ts=[u for t in ts for u in ext(t,rs[i],bs[i],eps[i-1])]
        for j in range(9):
            assert moments(ts,j)==dp(h-1,j)
        for K in (0,1,5,9):
            for k in range(3):
                qs=[(t[1],0,0) if k==0 else (t[2],t[3],0) if k==1 else t[4:7] for t in ts]
                total=sum(val(res(t[0],q),0) for t,q in zip(ts,qs))
                err=sum(t[0]**K*val(res(t[0],tuple(map(abs,q))),K) for t,q in zip(ts,qs))
                for N in (K,K+1,K+4):
                    assert abs(sum(dp(h-1,j)[k] for j in range(N))-total)<=err
print("exact scalar/density/remainder checks passed")
```

## 6. Lean evidence and next action

New modules (main-only, no protected modifications):
- BBFM7FiniteGeometricSquare: finite exact telescoping, signed square,
  uniform term error, exact carry extension.
- BBFM7CarryTopCapMoments: all-depth raw moment recurrence, all-cap
  directed error, normalized signed square.
- BBFM7CarryBoxTransport: predecessor cone, finite common-box sandwich.
- BBFM7CarryBoxClosure: elementary arbitrarily small finite remainder,
  mass positivity, square nonnegativity, exact box comparison.
- BBFM7CarryBoxOrder: finite Fubini and exact forward comparison.

Lean/Lake/Elan/gh are not installed and direct GitHub DNS resolution
failed, so the mandatory local verifier and kernel/axiom audit could not
be executed. The Lean declarations are uncompiled proof candidates.
The next concrete command is
`lake build Swarm.Contributions.BBFM7CarryBoxOrder`, then
`python3 scripts/check_research.py --base origin/main`.
Repair the exact-head CI failures, audit, and combine with #461's
literal source comparison before claiming removal of the actual
mean-loss moment obligation. The directed full moderate scalar replay
and literal Fourier integration are still outstanding. Keep #446/#1 open.
