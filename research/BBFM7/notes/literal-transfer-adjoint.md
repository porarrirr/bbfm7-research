# Literal reverse transfer for the actual source law

Refs #1, #446, #410, #461, #463, #464, #466. Pinned base:
ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6 (exact-head Research successful).
Claim 7307399735.

## Mathematical result

This addresses the explicitly outstanding **literal jointExpect reindex**
in #463 and #466, independently of their failed/unverified modules. It is
an equality, not an assumed source-to-free comparison. It applies to
every finite retained prefix and arbitrary signed additive payoff, so
there is no monotonicity assumption on the payoff and no independence
assumption on the lag coordinates.

Write M_i=floor(m/2^i), t_i=z^(2^i), eps_i=M_i mod 2, and
r_i=(1+t_i^2)/(1+t_i)^2. Let P(M,a,t) be the evaluation at t of the
protected prefixNumerator M a. The existing verified source-block
identity gives, for 0<=j<=M,

    weight(M,j,t) = (1+t)^(2(M-j)) (1+t^2)^j
                    P(floor(M/2), floor((M-j)/2), t^2).

Here j is the lag (not the retained block index). At a state (M,a,t)
the allowed lag range is M-a <= j <= M. The exact conditional
normalizer is P(M,a,t), by excess_total_source. For a fixed finite
prefix length h+1, multiplying the actual conditional probabilities
cancels all intermediate P factors. The raw path mass is therefore

    C * product_{i=0}^h r_i^j_i * G(j_h),
    C = product_{i=0}^h (1+t_i)^(2 M_i),
    G(j) = P(M_{h+1}, floor((M_h-j)/2), t_{h+1}).

The current and next lags satisfy the exact carry equivalence

    floor(M_i/2)-floor((M_i-j_i)/2) <= j_{i+1}
        iff j_i <= 2*j_{i+1}+eps_i.

In reverse order, if j_h<=M_h, induction downwards makes **every**
previous capacity redundant: j_i<=2*j_{i+1}+eps_i<=M_i.
Consequently the original path sum can be evaluated by the exact
predecessor-cone recursion (the same recursion as #463 revPay):

    R_0(j,x)=F(x)
    R_{d+1}(j,x)=sum_{i=0}^{2*j+eps_d} r_d^i R_d(i,x+B_d*i).

The resulting raw numerator is

    A_F = sum_{j=0}^{M_h} G(j) r_h^j R_h(j,x+B_h*j).

For the verified actual jointExpect,

    P(m,m,z) * jointExpect(F(x+sum_i B_i*j_i)) = C*A_F
    jointExpect(F(x+sum_i B_i*j_i)) = A_F/A_1.

The denominator is nonzero since P(m,m,z)>0 and C>0. The result
does not require the retained prefix to exhaust the source row: G
is the actual protected remaining prefix evaluation. It is nonnegative
and antitone, extended by zero past M_h, by protected prefix
monotonicity. It can therefore be used directly in the abstract
terminal-weight-removal inequality of #463, instead of assuming a
source representation. Using the verified LiteralDyadicPaths
factorization, G differs from the corresponding normalized literal
suffix mass only by a positive row-dependent common factor when
the suffix depth exhausts the remaining row.

## Lean contributions and verification boundary

- BBFM7FiniteTransferAdjoint.forward_reverse: general finite sum
  interchange for arbitrary real transition weights and payoff.
- BBFM7LiteralTransferAdjoint.conditional_raw and walk_source:
  exact local normalizer cancellation, with zero extension.
- reverse_cone: the intermediate row caps disappear by exact carry.
- actual_reverse_identity / actual_reverse_expectation: literal
  source endpoint, arbitrary prefix length and signed payoff.
- terminalWeight_antitone: actual continuation weight order.

All are new modules. No protected file or previous contribution is
modified. **Uncompiled Lean proof candidates**: local Lean/Lake/Elan/gh
are absent and direct GitHub git DNS failed. The mandatory local
check_research.py and kernel/axiom audit could not be executed.
Do not claim these declarations proved by Lean until exact-head
Research verification succeeds. The full moderate signed Fourier
curvature and registered endpoint are not proved here. Formal
real-to-rational directed moment/cell soundness and signed integral
assembly still remain.

## Executed independent exact-rational diagnostic

The two routines below use different orientations: the first evaluates
the actual nested normalized block law; the second evaluates the
reverse cone with the literal suffix. All comparisons use Fraction.
Executed Python 3 in the local container: 1044 exact payoff equalities,
1044 exact positive normalizer identities, 12992 carry gate equivalences,
956 suffix antitonicity comparisons; zero failures. These are finite
diagnostics, not kernel acceptance.

```python
from fractions import Fraction as Q
from functools import lru_cache

@lru_cache(None)
def prefix(m,a,z):
    if m==0: return Q(1)
    return sum((1+z)**(2*j)*(1+z*z)**(m-j)*prefix(m//2,j//2,z*z)
               for j in range(a+1))

def conditional_direct(m,a,z,n,B,x,F):
    if n==0: return F(x)
    weights=[(1+z)**(2*j)*(1+z*z)**(m-j)*prefix(m//2,j//2,z*z)
             for j in range(a+1)]
    return sum(w*conditional_direct(m//2,j//2,z*z,n-1,B[1:],
                                    x+B[0]*(m-j),F)
               for j,w in enumerate(weights))/sum(weights)

def reverse(m,z,n,B,x,F):
    rows=[m//2**i for i in range(n+1)]
    tilts=[z**(2**i) for i in range(n+1)]
    r=[(1+t*t)/(1+t)**2 for t in tilts[:-1]]
    @lru_cache(None)
    def back(d,j,y):
        if d==0: return F(y)
        i=d-1
        return sum(r[i]**k*back(i,k,y+B[i]*k)
                   for k in range(2*j+rows[i]%2+1))
    h=n-1
    def raw(j):
        return prefix(rows[h+1],(rows[h]-j)//2,tilts[h+1])*r[h]**j
    num=sum(raw(j)*back(h,j,x+B[h]*j) for j in range(rows[h]+1))
    @lru_cache(None)
    def bm(d,j):
        if d==0:return Q(1)
        i=d-1
        return sum(r[i]**k*bm(i,k) for k in range(2*j+rows[i]%2+1))
    den=sum(raw(j)*bm(h,j) for j in range(rows[h]+1))
    C=Q(1)
    for i in range(n): C*=(1+tilts[i])**(2*rows[i])
    assert C*den==prefix(m,m,z)
    assert den>0
    return num/den

counts={'identities':0,'carry_gates':0,'terminal_monotonicities':0,
        'normalizers':0}
for m in range(41):
    for j in range(m+1):
        for k in range(m//2+2):
            assert (m//2-(m-j)//2<=k)==(j<=2*k+m%2)
            if k<=m//2: assert 2*k+m%2<=m
            counts['carry_gates']+=1
for m in range(17):
    for z in map(Q,['1/3','1/2','2/3','8/9']):
        for n in range(1,min(6,m.bit_length()+2)+1):
            B=tuple(Q((-1)**i*(i+2),i+1) for i in range(n))
            for F in [lambda x:x**3-3*x+Q(5,7),
                      lambda x:max(Q(0),x*(x-3)),lambda x:Q(1)]:
                x=Q(-2,5)
                assert conditional_direct(m,m,z,n,B,x,F)==reverse(m,z,n,B,x,F)
                counts['identities']+=1
                counts['normalizers']+=1
            r=m//2**(n-1); zz=z**2**n
            g=[prefix(r//2,(r-j)//2,zz) for j in range(r+1)]
            for a,b in zip(g,g[1:]):
                assert a>=b
                counts['terminal_monotonicities']+=1
print(counts)
```

Next: build the two new modules on the pinned #410 dependency,
repair any exact-head diagnostics, audit axioms, and connect the
already explicit reverse recurrence to #463/#466's sound moment
evaluation and the actual moderate Fourier integral. Keep #446/#1
open.
