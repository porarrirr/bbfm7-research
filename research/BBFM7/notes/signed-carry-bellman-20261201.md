# Signed conditional carry Bellman payment

Task: #228, root #1. Dependency: #410 pinned head
`ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6` (Research successful).
Independent new module `Swarm/Contributions/BBFM7SignedCarryBellman.lean`.
The module is a proof candidate pending Research CI, not an audited result.

## Mathematical mechanism

Write p(z)=z/(1+z), z_i=z^(2^i), and
A_d(z)=2(p(z)-p(z_d)). For current row m, cap a and chosen
j=m-l, put e=a-j and δ=j mod 2. The exact child row/cap is
(floor(m/2),floor(j/2)). In particular
2(floor(m/2)-floor(j/2))+m mod 2 = l+j mod 2.

Let D_d be the actual `meanLoss` from #410. Define C_0=0 and
C_(d+1)(m,z)=2 C_d(floor(m/2),z²)+A_d(z²)(m mod 2).
With X_d=D_d+C_d-A_d(z)(m-a), the pathwise identity is

    X_(d+1) = F + 2 X_d(child),
    F = A_(d+1)(z)e + A_d(z²)δ.

Thus all increments are nonnegative for 0<z≤1, including the carry
parity. This identity uses the actual prefix source weights, not
independent geometric replacements. At the root a=m, X=D+C.

For a nonnegative finite weight sequence w with w(i+1)≤r w(i),
testing i(i-1) in the already verified affine-test inequality gives

    (1-r) sum w i² ≤ (1+r) sum w i.

This relative moment bound is distinct from substituting a separate
bound on the second moment. For root-only reweighting w'=q^i w,
the new ratio is r=q rho(z); all descendants retain their own
original conditional weights. With e≤m, define

    U = A min(m,r/(1-r))+B,
    V = A min(m,(1+r)/(1-r))+2B,

where A=A_(d+1)(z), B=A_d(z²). For arbitrary dependent δ∈[0,1],
E F≤U and E F²≤V E F. These follow by expanding the square,
using δ²≤δ and eδ≤e, and applying the relative factorial-moment
bound. Consequently for any signed c,

    E(F²+cF) ≤ U max(0,V+c).

No lower bound on E F or independence assumption is inserted.

Define M_0=H_0=0 and, with primes denoting the child:

    M_(d+1)(m,z) = U(q=1)+2 M_d'
    H_(d+1)(m,z,q,S) =
        U(q) max(0,V(q)+4 M_d'-2 S)
        +4 H_d'(q=1,S/2).

The one-sided inequality H_d(1,S-h)≤H_d(1,S)+2h M_d (h≥0)
follows immediately by induction using max(0,x+2h)≤max(0,x)+2h.
The inductive quadratic payment is then

    E[(X_(d+1)-S)² | F]
      ≤ (F-S)²+4 H_d'(1,(S-F)/2)
      ≤ (F-S)²+4 H_d'(1,S/2)+4 F M_d'.

Apply the signed innovation bound with c=4M_d'-2S. The result
under the actual conditional law is E[(X-S)²]≤S²+H.
For the root-only reweighted original meanLoss,

    E[q^l0 (D-S)²] ≤ R[(S+C)²+H(d,m,z,q,S+C)]

where R is the exact root normalizing ratio, with
R≤(1-rho)/(1-q rho) when q≥1 by the existing finite root MGF.

New source-level theorem candidates:
- relative_second
- signed_innovation
- shiftedLoss_cons
- extra_shift
- actual_shifted_square
- actual_root_weighted_square
- rootMass_le

This directly pays the actual signed weighted square used by #462
and can be used for other saddle shifts. It is not yet known whether
this particular cap suffices for all of the outer curvature intervals;
it has not been substituted into the complete scalar replay, and
does not discharge the adverse first moment or Fourier integration.
It does not establish the final log-concavity inequality by itself.

## Reproducible exact arithmetic diagnostic

Run the following standalone Python (no floating-point comparisons).
The mass recursion is the evaluation of source_block_two_level in
#410, and the two independent moment recursions use original lag
increments and corrected carry innovations respectively.

```python
from fractions import Fraction as Q
from functools import lru_cache
def p(z): return z/(1+z)
def rho(z): return (1+z*z)/(1+z)**2
@lru_cache(None)
def mass(m,a,z):
    if m==0: return Q(1)
    return sum(block(m,j,z) for j in range(a+1))
@lru_cache(None)
def block(m,j,z):
    return (1+z)**(2*j)*(1+z*z)**(m-j)*mass(m//2,j//2,z*z)
@lru_cache(None)
def coeff(d,z): return 2*(p(z)-p(z**(2**d)))
@lru_cache(None)
def corr(d,m,z):
    if d==0: return Q(0)
    return 2*corr(d-1,m//2,z*z)+coeff(d-1,z*z)*(m%2)
def uv(d,m,z,q):
    r=rho(z)*q
    assert 0<=r<1
    A=coeff(d,z); B=coeff(d-1,z*z)
    return A*min(m,r/(1-r))+B, A*min(m,(1+r)/(1-r))+2*B
@lru_cache(None)
def mc(d,m,z):
    if d==0: return Q(0)
    u,v=uv(d,m,z,Q(1))
    return u+2*mc(d-1,m//2,z*z)
@lru_cache(None)
def ex(d,m,z,q,S):
    if d==0: return Q(0)
    u,v=uv(d,m,z,q); t=mc(d-1,m//2,z*z)
    return u*max(0,v+4*t-2*S)+4*ex(d-1,m//2,z*z,Q(1),S/2)
@lru_cache(None)
def moments(d,m,a,z,q,raw=False):
    if d==0: return Q(1),Q(0),Q(0)
    w0=mass(m,a,z); w1=w2=W=Q(0)
    for j in range(a+1):
        l=m-j; e=a-j
        w=block(m,j,z)/w0*q**e
        t=2*(p(z)-p(z*z))*l if raw else coeff(d,z)*e+coeff(d-1,z*z)*(j%2)
        _,mu,nu=moments(d-1,m//2,j//2,z*z,Q(1),raw)
        W+=w; w1+=w*(t+2*mu); w2+=w*(t*t+4*t*mu+4*nu)
    return W,w1,w2
checks=0; improved=0
for m in list(range(0,21))+[31,32,63,64]:
    for a in sorted({0,m//2,m}):
        for z in map(Q,['1/100','1/16','1/3','2/3','8/9','1']):
            d=m.bit_length()+1
            for q in [Q(1),1/(1-p(z)*(1-p(z))/16)]:
                W,M,N=moments(d,m,a,z,q)
                W0,M0,N0=moments(d,m,a,z,q,True)
                c=corr(d,m,z)-coeff(d,z)*(m-a)
                assert W==W0 and M==M0+c*W and N==N0+2*c*M0+c*c*W
                for S in [Q(-1),Q(0),Q(1),Q(4),Q(4)/(1-z) if z!=1 else Q(10)]:
                    lhs=N-2*S*M+S*S*W
                    rhs=W*(S*S+ex(d,m,z,q,S))
                    assert lhs<=rhs
                    checks+=1
                    if S>=0 and rhs<W*(S*S+ex(d,m,z,q,Q(0))):
                        improved+=1
print(checks,improved)
```

Observed output: 4320 exact comparisons, 2130 strict savings relative
to the same payment with its negative shift contribution dropped.
This is not a comparison with every existing outer method, nor a
proof over the full m range.

## Verification and handoff

The workspace lacks Lean, Lake and gh. Direct GitHub git access fails
DNS. Consequently the required local
`python3 scripts/check_research.py --base origin/main` could not run.
Research CI must validate this exact head, and any elaboration errors
must be repaired before merge. No protected sources are changed and
no terminal theorem is asserted. The issue remains open.
