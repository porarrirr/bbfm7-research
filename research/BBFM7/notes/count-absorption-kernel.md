# Compact count absorption and central-route audit

Refs #1, #86, #160, #161, #162, #166, #168, #171.

## Exact remaining count obligation

At #86 head 07a0f3c1bab0a4d8a247447dbf6fbb5c56badfe1 the literal
`source_lc_of_core_margin` assumes `8*M <= b (2*m)`. The weakest proposed
core margin in #162 has M=2^31*m^2. This module attempts to discharge that
count obligation unconditionally, including its entire infinite domain,
using protected main lemmas rather than the unformalized partition
injection in #161 or the external exact count in #160.

For naturals a,d, iterating b_even and monotonicity gives

    b(2*(a+d)) >= b(2*a) + d*b(a).

Use the lower certificate L(0)=1. For the increasing even grid
2,4,...,16, then j*2^k for k>=1 and 9<=j<=16, stopping at 24576,
let p be the previous grid point, a=p/2, d=(n-p)/2, and t the
largest already certified grid point <=a. Set L(n)=L(p)+d*L(t).
Each step follows from the displayed inequality and monotonicity.
There are 92 steps, with

    L(16384)=2671435043152415415 > 2^34*12288^2
    L(24576)=119278488093313514167 > 2^34*32768^2.

So the desired count inequality holds for 8192<=m<32768 by two
monotone intervals, split at 12288. For m>=32768, let q=floor(m/4).
Then q>=8192, q<m, m<=5q, and the same block bound with a=floor(m/2)
gives b(2m)>=25*b(2q) (since d>=25, b(a)>=b(2q), and b(2a)>=0).
Strong induction gives b(2m)>=25*2^34*q^2>=2^34*m^2. No assumption
about curvature or smaller rows' log-concavity.

Independent exact Python arithmetic reproduced the lower certificate:

```python
L={0:1}; p=0
for n in list(range(2,17,2))+[j*2**k for k in range(1,13)
                            for j in range(9,17) if j*2**k<=24576]:
    a=p//2; t=max(x for x in L if x<=a)
    L[n]=L[p]+((n-p)//2)*L[t]; p=n
assert L[16384] > 2**34*12288**2
assert L[24576] > 2**34*32768**2
print(len(L)-1,L[16384],L[24576])
```

The numerical checks are not the evidence accepted by the proposed Lean
theorem: every block lower bound is explicit inside the new module.
No native proof shortcuts are used.

## Independent partial audit of #162

Reviewed immutable head c7a346bbd7b284d83f864ba81e6546bd1a46ab24,
both the mathematical note and the GMP reproducer. The three-uniform
difference identity is exact; the rounded index is
j=floor((k+1-r)/W)-1, so its offset from
(k-r-3(W-1)/2)/W is (W-1)/(2W)-((k+1-r) mod W)/W, in [-1/2,1/2].
The moment bound does not require independent actual lags: conditioning
on the mixture labels and then Jensen, followed by removing the good
event from the nonnegative expectation, correctly charges the
unconditional fine conditional variance and lag mean budgets.
The lower overlap endpoint in #162 uses 5*(M+1)/128 because
M<=m/W<M+1; with -log(y)>=128/M the fine-plus-coarse reference
mean is monotone in y. Thus it is consistent with the shifted
N=128 saddle of #160, conditional on the two source estimates.

The code's signed lower-bound inequality for negative R2-distance^2
uses the integer ceiling (-d-q-1)/(-q), which is conservative.
The fixed-point and integer overflow proofs remain external and the
4.95-billion reported coefficient constructions have not been
independently rerun here. In particular this is not an end-to-end audit
of #162 or an assertion that its interval/rounding checker is kernel
sound. The actual path-law identification, conditional moment theorem,
central certificate and outer saddle certificates remain substantial
unformalized obligations.

## Verification status

Local `lean`, `lake`, and `gh` are unavailable; `git ls-remote`
failed DNS. Board claim/branch/commits use connector equivalents, not
a local board.py invocation. The new Lean candidate has NOT been
elaborated locally; request pinned Research CI. Keep #171 open until
the literal count theorem passes verification and #1 open until the
actual terminal theorem is checked on main. No protected or existing
source files changed. No claim of terminal proof or refutation.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
