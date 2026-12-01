# Concrete signed-deficit witnesses for the original directed cells

## Scope and dependency boundary

Refs #1, #314, #422, #428, #431, #433, #434. Stacked on #433 head
`1ed713d14198cf6ff3ab56e2821e0a62ba53118a`; the row-transport file
`BBFM7LiteralRowTransport.lean` is copied unchanged from #428, blob
`f457aa9c61eea8330207ffb8353a161185dc6577`. The new modules are
ConcreteDeficitGuards, ConcreteDeficitEndpoint, ConcreteDeficitMinimum.
The #431 dependency previously failed Research verification. This branch
does not assert that its dependencies or its new Lean scripts compile.
No existing protected file is edited.

An independent carry-adjoint derivation was also developed on
`agent/bbfm7-exact-window-carry-20261201` (commit
`0c4e9c3b0c0e6063a6bb0c708522cbb873f672f1`). Since #433 appeared
concurrently and already addresses that interface, this contribution
uses #433 rather than opening a duplicate carry PR.

## 1. One common integer lower bound eliminates all selected ratio guards

Set Q=10^20. Every selected row j has j<=cut+12<=16. Since its upper
pivot endpoint b<=1, its exponential argument x=b*2^j/4096 is at most
16. For any nonnegative rational x=a/b0<=16, put d=b0*2^32.
The exact lower seed in #422 satisfies

    floor(Q*(d-a)/d) >= Q-400000000000,

because 16*Q <= 400000000000*2^32. Monotonicity of natural floor
squaring L -> floor(L^2/Q) transports this common lower bound through
all 32 steps. The closed recurrence from the common seed yields
3458418921651 >= 10^12. Thus the actual directed lower exponential
output y is >=10^-8 and <=1. Directed rounding gives

    pl=down(y/(1+y)) >= 1/400000000,
    pl<=1/2,
    vl=down(pl*(1-pl)) >= 10^-9, vl<=1/4,
    0<=rho=up(1-2*vl)<=1-2*10^-9+10^-20<1.

This is uniform on all selected rows, including the unbounded band,
rather than an extra assumed probability law or a guard for each
cell. We deliberately do not assert rho<1 for unselected coarse rows.
The proposed Lean proof contains one small closed natural calculation
using decide +kernel, not native_decide.

## 2. Literal physical geometry and capacity

Let u=lambda*2^P belong to [1/2,1], Nactual=m*lambda>=128, and
D=Nat.log 2 m+1. Set s=max(P-12,0), p=max(12-P,0), d=cut+13-p.
Then p+d=cut+13 and s+d+(19-(cut+13))=P+7. Every actual selected
and coarse physical row has exactly scale

    lambda*2^(s+i) = u*2^(p+i)/4096.

Since lambda*2^(P+6)=64*u<=64<=Nactual, D>=P+7. If s>0 the fine
prefix is below u/4096<=1/4096, while the first omitted coarse row
has scale 128*u>=64. The row bounds are obtained directly from the
unchanged #428 row_sound. For physical capacity M_i=levelRow i m,

    M_i*lambda*2^i<=m*lambda.

Hence in a finite band Nactual<=U and tl<=lambda*2^i, tl>0 imply
M_i<=floor(U/tl). For the unbounded band M_i<=m. These are the exact
K terms of #422, not a new capacity model. The sqrtDown lower
bound follows from sqrtRound_sound and N>=128.

The new candidate endpoints actual_finite_cell_deficit and
actual_unbounded_cell_deficit instantiate #433's carry endpoints.
The hypotheses are original real region/pivot/cell containment and
band/cut data, not hdom, hres, hF, hH, hH1, row or ratio witnesses.
They use the actual dependent jointExpect.

## 3. Actual componentwise minimum

Write X=lambda*meanLoss. For every cut 1..4 the three original
dominator entries bound sqrt(E[(X-4)^2]), E[(X-4)_+], and
sqrt(E[(X-4)_+^2]), respectively; in the unbounded band each actual
quantity is normalized by sqrt(Nactual). Therefore the same
quantities are bounded simultaneously by the componentwise minimum
of the four triples. bestDeficit_literal identifies the original
fold expression in #422; no requirement that the minimizing cuts
agree across components. The actual_finite_best_deficit and
actual_unbounded_best_deficit endpoints are the proposed connection.

## Exact diagnostics (not Lean verification)

The following independently reproduces the shared lower-seed result
and selected-ratio audit with integer arithmetic, no float/exp call:

```python
Q=10**20
L=Q-400000000000
for _ in range(32): L=L*L//Q
assert L==3458418921651 and L>=10**12
vs=[]; rs=[]
for i in range(128):
    for j in range(17):
        d=256*4096*2**32
        a=(129+i)*2**j
        y=Q*(d-a)//d
        for _ in range(32): y=y*y//Q
        p=Q*y//(Q+y)
        v=p*(Q-p)//Q
        rho=Q-2*v
        assert y>=10**12 and v>=10**11 and 0<=rho<Q
        vs.append(v); rs.append(rho)
assert len(vs)==2176
print(L,min(vs),max(rs))
```

Executed equivalent BigInt replay: L=3458418921651,
min(v numerator)=11253514603052, max(rho numerator)=99999977492970793896.
Denominator Q for both. Earlier independent carry diagnostics checked
355679 capacity-admissible carry steps and 7910 padded weighted paths;
these are tests, not theorems. A larger geometry sample was attempted
but timed out; no result is claimed from it.

## Remaining verification

No local Lean/Lake/elan/gh is installed and direct git DNS failed.
The new Lean scripts are uncompiled proof candidates. The proposed
closed natural calculation is not a verified kernel replay until
Research verification succeeds at the precise head. In particular
the full #422 512-cell acceptance and actual low/mid/high signed
Fourier integral budget (including quadrature transport) are not
proved by this PR. Neither hlow_margin nor RevisedConjecture7 is
claimed solved. The branch is a draft for verification, not a merge
or an axiom change.
