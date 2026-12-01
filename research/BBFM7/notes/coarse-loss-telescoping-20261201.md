# BBFM7: coarse loss via a capacity-telescoping square

## Scope

Issue #446, root #1. Independent of the still-unverified fine-prefix
transport in #484. Base is the audited #410 head
ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6. No change to existing modules or
the registered proposition. This closes a mathematical coarse-tail transport
step, not the full moderate Fourier margin or the conjecture.

## Derivation

Write p_i = z^(2^i)/(1+z^(2^i)), w_i = 2^i, Y_i = w_i L_i.
Every supported path has 0 <= Y_i <= m by the literal CapOK predicate.
The actual meanLoss contribution at layer i is 2(p_i-p_(i+1))Y_i.

Let T_h = sum_{i=h}^{d-1} 2(p_i-p_(i+1))Y_i. Monotonicity of p gives
0 <= T_h <= 2m p_h. Crucially, the stronger quadratic ledger is

    T_h^2 <= 4m sum_{i=h}^{d-1} (p_i^2-p_(i+1)^2)Y_i.

Proof by backward induction: put a=p_h-p_(h+1), b=Y_h,
T=T_(h+1). The head square is at most 4ma^2 b, the cross term
4abT is at most 8mab p_(h+1), and T^2 is paid by the remaining
ledger. The first two charges combine to 4mb(p_h^2-p_(h+1)^2).
No marginal product, independence, or coarse covariance estimate is used.

The existing actual_scaled_lag_moments theorem and joint_marginal identify
E[p_i L_i] <= 3/2 on precisely the full jointExpect law. Consequently,

    E[T_h^2] <= 6m sum_{i=h}^{d-1} w_i p_i = m B.

For X = meanLoss h and any real shift S, we have the pathwise bound

    (X+T_h-S)^2 <= (X-S)^2 + 4m p_h (X-S)_+ + T_h^2.

This gives the literal full centered-square bound

    E[(meanLoss d - S)^2]
      <= E[(meanLoss h - S)^2] + 4m p_h E[(meanLoss h - S)_+] + m B.

In particular the *same two* fine quantities that #484 pays suffice.
This preserves the sign of the fine shift, instead of bounding the
coarse/fine cross by the product of two L2 norms. The first positive
part similarly satisfies E[(meanLoss d-S)_+] <=
E[(meanLoss h-S)_+] + sqrt(m B).

Both inequalities hold for all depths and all 0<z<=1. They are statements
about actual meanLoss and actual jointExpect, not free comparison laws.

For a uniform truncation, if r_h = levelTilt h z <= R and 2R<1,
w_(i+1) r_(i+1) = 2r_i w_i r_i <= 2R w_i r_i for all i>=h.
The finite telescoping potential gives B <= 6 w_h R/(1-2R).
At h=9 and z<=8/9 the right side is less than 2e-23, in particular
less than 10^-18. This validates the 10^-9 normalized L2 padding for
all omitted strides at least 512, uniformly in m and depth.

The new signed cross bound and B are alternatives to the original
Minkowski coarse charges, not a claim that the existing 55-cell
acceptance table remains valid after substituting them. For example,
at coarse cutoff h=3 near z=8/9 the deterministic capacity payment
may be worse; take a minimum with the original valid charge when
assembling a future real-to-rational ledger. No new scalar margin is
asserted here.

## Executed exact diagnostic

Python 3, fractions.Fraction throughout. For m=1..16, z in
{1/3,1/2,2/3,8/9,1}, depth=m.bit_length()+1, enumerate actual
retained-j paths by the two local factors in sourceBlock. For every
prefix cutoff test the pathwise capacity/square/signed cross and
the two joint expectation inequalities using normalized weights.

Results: 430 cases, 30,950 path/cut checks, 860 joint expectation
checks, all pass. The following reproduces the arithmetic check
(the final decimal is presentation only).

```python
from fractions import Fraction as F
from functools import lru_cache
@lru_cache(None)
def paths(m,a,z,d):
    if d==0: return [((), F(1))]
    ans=[]
    for j in range(a+1):
        w=(1+z)**(2*j)*(1+z*z)**(m-j)
        ans.extend(((m-j,)+l,w*q) for l,q in
                   paths(m//2,j//2,z*z,d-1))
    return ans
checks=expectation_checks=cases=0
for m in range(1,17):
    for z in [F(1,3), F(1,2), F(2,3), F(8,9), F(1)]:
        d=m.bit_length()+1
        ps=[z**(2**i)/(1+z**(2**i)) for i in range(d+1)]
        ls=paths(m,m,z,d); W=sum(w for l,w in ls)
        for h in range(d+1):
            B=6*sum(2**i*ps[i] for i in range(h,d))
            et2=epos=ef2=eall2=F(0)
            for l,w in ls:
                ys=[2**i*l[i] for i in range(d)]
                assert all(0<=y<=m for y in ys)
                a=[2*(ps[i]-ps[i+1])*ys[i] for i in range(d)]
                T=sum(a[h:]); X=sum(a[:h]); S=F(4)
                ledger=sum((ps[i]**2-ps[i+1]**2)*ys[i]
                           for i in range(h,d))
                assert 0<=T<=2*m*ps[h] and T*T<=4*m*ledger
                assert (X+T-S)**2 <= (X-S)**2+4*m*ps[h]*max(0,X-S)+T*T
                et2+=w*T*T; epos+=w*max(0,X-S)
                ef2+=w*(X-S)**2; eall2+=w*(X+T-S)**2
                checks+=1
            assert et2<=W*m*B
            assert eall2<=ef2+4*m*ps[h]*epos+W*m*B
            expectation_checks+=2; cases+=1
r=F(8,9)**512
b=6*512*r/(1-2*r)
assert b<F(1,10**18)
print(checks, expectation_checks, cases, float(b))
```

Output: 30950 860 430 1.9830319811392206e-23.

## Verification and remaining obligations

New Lean candidate: Swarm/Contributions/BBFM7CoarseLossTelescoping.lean.
No local Lean/Lake/Elan/gh is available and direct Git DNS is unavailable,
so the mandatory local check_research.py and the kernel/axiom audit of the
new module could not be run. This is a draft for exact-head Research CI.
The diagnostic is not kernel verification. The parent #410 was audited;
that audit does not extend to this child.

Remaining: compile and audit the new module; connect the fine-prefix
real/rational certificates (#484 or repaired equivalent); choose a
quantitatively accepted full ledger; signed Taylor, exterior arcs,
final curvature and detilting. Keep #446 and #1 open.