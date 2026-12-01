# Literal carry comparison by finite source partition induction

Root #1, task #446, claim 7306595526; scope refinement comment 7306713687.
Base: exact Research-successful #410 head
ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6. Independent of the
failed #458 Lean modules. This contribution addresses the explicitly missing
literal jointExpect coordinate/weight transport, not another moderate
scalar mesh. Other agents are working on the infinite moment evaluator.

## Mathematical result

Let P_m be the literal numerator numB(2m), and let P_{m,a} denote the
protected prefixNumerator m a. For a lag lower cutoff b, define

    U_m(b,z) = P_{m,m-b}(z) if b<=m, and 0 otherwise.
    u_m(l,z) = sourceBlock(m,m-l)(z) if l<=m, and 0 otherwise.

Let c_m(l)=floor((l+1-(m mod 2))/2). This equals
floor(m/2)-floor((m-l)/2) for every l<=m. The exact block factorization
in the verified source kernel gives

    u_m(l,z) = (1+z)^(2m) rho(z)^l U_floor(m/2)(c_m(l),z^2),
    rho(z)=(1+z^2)/(1+z)^2.

The finite conditional expectation already in #410 is precisely

    E_src[f | b] = sum_(l=b)^K u_m(l,z) f(l) / U_m(b,z)

for any K>=m and b<=m. This is exact reindexing of its excessWeight
sum, with zero extension, not a stochastic approximation. In particular
the source mass equals the finite sum of these weights. This also
explains why no assumption about all-depth completion is needed.

Choose positive comparison ratios R_i >= rho(z^(2^i)), nonnegative
score coefficients B_i, and an arbitrary finite K>=m. Define the free
carry partition recursively:

    V_0(b)=1,
    V_h(b)=sum_(l=b)^K R_0^l V_(h-1)(c_m(l))

where the child uses row floor(m/2) and shifted R. Its effective unary
weights are v_h(l)=R_0^l V_(h-1)(c_m(l)). The free law retains the
literal carry parity at every level and is strictly positive for b<=K.

**New induction:** for every h and 0<=b<=b'<=K,

    U_m(b',z) V_h(b) <= U_m(b,z) V_h(b').

At h=0 this is precisely the already verified monotonicity of the
actual source prefix, including its zero extension. For the step,
the child inequality at c_m(i)<=c_m(j) and the ratio power inequality
rho^j R^i <= rho^i R^j imply

    u_m(j) v_h(i) <= u_m(i) v_h(j)  (i<=j<=K).

If j>m the left side is zero. No suffix completion is assumed to have
been represented in a surrogate law: it remains the literal polynomial
evaluation throughout the induction. For nonnegative weights, summing
the above LR inequality against the increasing indicator of l>=b'
proves the next cutoff cross-product. All divisions can be deferred
until positive masses have been established.

For any increasing real function F, the signed weighted expectation
comparison follows by expanding the double sum

    sum_(i,j) (u(i)v(j)-u(j)v(i))(F(j)-F(i)) >= 0.

The same proof, applied recursively to the free law alone at two
cutoffs and accumulated scores, shows its normalized increasing
payoff is monotone jointly in cutoff and accumulated score.
Conditional on the current lag, the actual child payoff is bounded
by the free child payoff by induction. The latter is increasing in
the current lag because the carry cutoff and the score increment
are increasing. Apply the effective-weight LR comparison. Thus for
every h,t>=0, every m<=K, every b<=m, and x in R,

    jointExpect (h+t) m (m-b) 0 z
        (fun l => F(x+sum_(i<h) B_i*l_i))
      <= E_free[F(x+sum_(i<h) B_i*l_i)].

The case h=0 holds even when t>0 since a constant payoff has exactly
that expectation under the actual conditional law. No independence,
moment bound, infinite-series limit, or externally supplied
actual-to-comparator identity is used.

For the actual Fourier variable in #410,

    B_i = 2*2^i*(p_i-p_(i+1)), p_i=z^(2^i)/(1+z^(2^i)),
    D_h = meanLoss h z l = sum_(i<h) B_i*l_i.

The verified probability monotonicity yields B_i>=0 for 0<z<=1.
Take F(x)=max(0,max(0,x)*(max(0,x)-2S)). For nonnegative D_h this
equals max(0,D_h*(D_h-2S)), the actual adverse centered-square term.
The theorem actual_meanLoss_adverse connects the literal meanLoss
to the finite free law. The separate raw-sum identity freePay_eq
supplies the exact unnormalized sum contract needed by finite
geometric-moment evaluators. In particular the original source
normalizer is not replaced by an assumed comparator mass.

## Independent exact arithmetic diagnostic

The following standard Python script evaluates the source prefix in
two independent ways: the protected jump recurrence, and the
literal dyadic-block decomposition. All calculations are Fraction,
including the signed payoffs. It exercises both cutoff parities,
empty zero-extended cutoffs, and one extra unused source layer.

```python
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

@lru_cache(None)
def jump(m,z):
    L=2*(m & -m)
    return sum((z**(2*j) for j in range(L)),Q(0))
@lru_cache(None)
def row(m,z):
    if m==0: return Q(1)
    return jump(m,z)*row(m-1,z)+(1+z)**(2*m)*row(m//2,z*z)
def prod(xs):
    p=Q(1)
    for x in xs: p*=x
    return p
@lru_cache(None)
def source(m,a,z):
    return row(a,z)*prod(jump(j,z) for j in range(a+1,m+1))
@lru_cache(None)
def block(m,l,z):
    return (1+z)**(2*(m-l))*(1+z*z)**l*source(m//2,(m-l)//2,z*z) if l<=m else Q(0)
def carry(m,l):return (l+1-m%2)//2
def rho(z):return (1+z*z)/(1+z)**2
@lru_cache(None)
def fm(K,h,m,lo,rs):
    if h==0:return Q(1)
    return sum((rs[0]**l*fm(K,h-1,m//2,carry(m,l),rs[1:]) for l in range(lo,K+1)),Q(0))
def fp(K,h,m,lo,rs,B,F,x):
    if h==0:return F(x)
    return sum((rs[0]**l*fm(K,h-1,m//2,carry(m,l),rs[1:])*fp(K,h-1,m//2,carry(m,l),rs[1:],B[1:],F,x+B[0]*l) for l in range(lo,K+1)),Q(0))/fm(K,h,m,lo,rs)
def ae(h,t,m,lo,z,B,F,x):
    if h==0:
        if t==0:return F(x)
        return sum((block(m,l,z)*ae(0,t-1,m//2,carry(m,l),z*z,(),F,x) for l in range(lo,m+1)),Q(0))/source(m,m-lo,z)
    return sum((block(m,l,z)*ae(h-1,t,m//2,carry(m,l),z*z,B[1:],F,x+B[0]*l) for l in range(lo,m+1)),Q(0))/source(m,m-lo,z)

counts=[0,0,0,0]; slack=None
for m in range(1,10):
  K=m+2
  for z in (Q(1,3),Q(1,2),Q(4,5),Q(8,9)):
    for lo in range(m+1):
      assert sum(block(m,l,z) for l in range(lo,m+1))==source(m,m-lo,z);counts[0]+=1
    for h in range(1,4):
      rs=tuple(rho(z**(2**i)) for i in range(h))
      B=tuple(Q(2**i,1+2**i) for i in range(h))
      for lo,hi in product(range(K+1),repeat=2):
        if lo>hi:continue
        sm=lambda l:source(m,m-l,z) if l<=m else Q(0)
        assert sm(hi)*fm(K,h,m,lo,rs)<=sm(lo)*fm(K,h,m,hi,rs);counts[1]+=1
      for lo in sorted(set((0,m//2,m))):
        for t in (0,1):
          for F in (lambda x:x-Q(3,2),lambda x:max(Q(0),x-2),lambda x:max(Q(0),x*(x-4)) if x>=0 else Q(0)):
            a=ae(h,t,m,lo,z,B,F,Q(0)); b=fp(K,h,m,lo,rs,B,F,Q(0));assert a<=b;counts[2]+=1
            if slack is None or b-a<slack:slack=b-a
      for lo in range(K):
        F=lambda x:x
        assert fp(K,h,m,lo,rs,B,F,Q(0))<=fp(K,h,m,lo+1,rs,B,F,Q(1));counts[3]+=1
print(counts)
print('minimum payoff slack:',slack)
```

Executed output: [216, 4248, 1872, 756], minimum payoff slack 0.
These are diagnostic finite checks of the exact recurrences, not Lean
kernel proof or a moderate-domain scalar replay.

## Verification boundary

The new module BBFM7LiteralCarryComparison is a formal proof candidate,
not a compiled result. The container has no Lean, Lake, elan or gh,
and direct GitHub DNS resolution fails. The board and branch operations
used the GitHub connector; the mandatory local check_research.py and
axiom audit could not run. No protected or existing source files were
modified relative to the pinned verified #410 head. No placeholders,
new axioms, native decision or executable metaprogramming are intended.

Next: compile and kernel-audit the new module; connect its exact finite
raw payoff to a proved finite-to-unbounded moment bound and the
moderate cell/integral closure. The comparison theorem alone does not
prove positive signed Fourier curvature, does not eliminate all
moderate saddle obligations, and does not solve #1/#446. Keep both
issues open.
