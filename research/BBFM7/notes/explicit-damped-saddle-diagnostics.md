# Exact scalar-budget and indexing diagnostics

Companion to `explicit-damped-saddle-reverse-variation.md`. Run the following with Python 3; all assertions use exact integer/rational arithmetic. Floating point is used only to display the final quotient. The fourth-order integral at exponent 80 is deliberately not asserted. These are diagnostics of scalar constants and one recurrence case, not kernel verification of the analytic proof or an exhaustive check of the omitted finite range.

```python
from fractions import Fraction as F
from math import factorial, comb
for e in (80,96):
    for r in (0,2,4):
        a=r//2
        bound=F(180*e*factorial(a)*256**(a+1)+128*factorial(a+1)*128**(a+2),2**(1+e//2))
        print(e,r,bound)
        if e==80 and r<=2: assert bound<F(1,1000)
        if e==96: assert bound<F(1,500)
for r, target in [(1,2**24),(2,2**34)]:
    value=4096*512**r+8192*896**r
    print('gap derivative constant',r,value,'bound',target)
    assert value<target
assert F(3,4)/F(101,100)**2-F(11,20)>F(1,8)
assert F(101,99)**3<F(11,10)
assert F(2**33,2**48)+F(2**45,2**96)<1
assert F(97,103)>F(9,10) and F(103,97)<2
assert (1+F(32,2**40))**2<F(9,8)
print('All scalar budgets pass.')
m,k=2458,14
rows=[[1]+[0]*(k+1)]
for a in range(1,m+1):
    jump_length=2*(a & -a)
    A=[sum(rows[-1][i-2*j] for j in range(min(jump_length-1,i//2)+1)) for i in range(k+2)]
    B=[sum(rows[a//2][j]*comb(2*a,i-2*j) for j in range(i//2+1) if i-2*j<=2*a) for i in range(k+2)]
    rows.append([x+y for x,y in zip(A,B)])
L=2*(A[k-1]*B[k]-B[k-1]*A[k])*(B[k+1]*A[k]-A[k+1]*B[k])
R=A[k]**2*(B[k]**2-B[k-1]*B[k+1])
assert 0<18*L<R<19*L
assert rows[-1][k]**2>rows[-1][k-1]*rows[-1][k+1]
print('literal mixed slope L/R:',float(F(L,R)))
```

Actual output:

```text
80 0 353/134217728
80 2 353/524288
80 4 321/1024
96 0 199/17179869184
96 2 199/67108864
96 4 183/131072
gap derivative constant 1 9437184 bound 16777216
gap derivative constant 2 7650410496 bound 17179869184
All scalar budgets pass.
literal mixed slope L/R: 0.05508344952559519
```

The recurrence uses nonnegative exponents only, so truncation after k+1 never affects retained coefficients. The last comparison is the literal determinant in `BBFM7VariationSlopeReduction.lean`, not a different sufficient condition.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
