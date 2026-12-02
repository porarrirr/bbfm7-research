# Partial synchronization scan and a ratio-monotonicity counterexample

Date: 2026-11-30
Branch: `devin/1796047018-bbfm7-terminal`

## Kernel-certified negative result

`Swarm.BBFM7RatioCounterexample.recurrence_summand_ratio_not_monotone_at_m5`
in `Swarm/Contributions/BBFM7RatioCounterexample.lean` proves the exact integer
inequality

```text
A(10) B(9) > A(9) B(10)
```

for

```text
A = jump 4 * numB 8
B = (1+X)^10 * (numB 5).comp (X^2).
```

The certified coefficients are `A(9)=4586`, `A(10)=5054`, `B(9)=8136`, and
`B(10)=8932`. Thus the weak synchronization of the two recurrence summands
cannot be proved by a universal adjacent ratio ordering between them. This is
not a counterexample to BBFM7: at `m=5` the sum of the two summands is still
log-concave, and the terminal problem remains open.

## Exact rectangular partial-synchronization scan

Despite that ratio obstruction, exact integer arithmetic found no failure of
the stronger Hu--Wang--Zhao--Zhao partial-synchronization rectangle inequality

```text
A(M) B(N) + A(N) B(M)
  ≥ A(M+1) B(N-1) + A(N-1) B(M+1),   N ≤ M,
```

for recurrence parameters `5 ≤ m ≤ 20`. Both summands have common support
`[0, 2*center(2m)]`; the scan included one zero index outside each end, so all
integer pairs in the support-extended rectangle were tested. The closest
positive relative margin `(lhs-rhs)/lhs` was always small and usually central:

| m | center(2m) | tested rectangles | failures | minimum positive relative margin | location (M,N) |
|---:|---:|---:|---:|---:|---|
| 5 | 13 | 435 | 0 | 1.019e-02 | (13,13) |
| 6 | 16 | 630 | 0 | 2.547e-02 | (15,15) |
| 7 | 17 | 703 | 0 | 2.568e-02 | (17,17) |
| 8 | 32 | 2278 | 0 | 1.812e-03 | (31,31) |
| 9 | 33 | 2415 | 0 | 3.825e-03 | (33,33) |
| 10 | 36 | 2850 | 0 | 4.269e-03 | (36,36) |
| 11 | 37 | 3003 | 0 | 4.459e-03 | (37,37) |
| 12 | 44 | 4186 | 0 | 6.726e-03 | (44,44) |
| 13 | 45 | 4371 | 0 | 6.760e-03 | (45,45) |
| 14 | 48 | 4950 | 0 | 6.899e-03 | (48,48) |
| 15 | 49 | 5151 | 0 | 6.910e-03 | (49,49) |
| 16 | 80 | 13366 | 0 | 4.910e-04 | (80,80) |
| 17 | 81 | 13695 | 0 | 8.976e-04 | (81,81) |
| 18 | 84 | 14706 | 0 | 9.566e-04 | (84,84) |
| 19 | 85 | 15051 | 0 | 9.856e-04 | (85,85) |
| 20 | 92 | 17578 | 0 | 1.141e-03 | (92,92) |

For `m < 5` the rectangle condition does fail, so any induction using partial
synchronization needs the finite base cases already isolated in the recurrence
reduction. The scan is computational evidence only; it is not a proof of the
universal quantifier.

## Reproduction

The scan used only exact Python integer arithmetic and the recurrence

```text
numB(2m) = jump(m-1) numB(2m-2) + (1+X)^(2m) numB(m)(X^2),
jump(m-1) = sum_{r < 2*(m & -m)} X^(2r).
```

A compact reproduction is:

```python
from math import comb

def center(n):
    return sum((1 << j) * (n // (1 << (j + 1)))
               for j in range(n.bit_length() + 1))

rows = [[1]]
for mm in range(1, 21):
    n = 2 * mm
    L = 2 * (mm & -mm)
    prev, half = rows[-1], rows[mm // 2]
    ln = max(len(prev) + 2 * (L - 1), 2 * len(half) - 1 + n)
    A, B = [0] * ln, [0] * ln
    for i, c in enumerate(prev):
        for j in range(L):
            A[i + 2 * j] += c
    binom = [comb(n, j) for j in range(n + 1)]
    for i, c in enumerate(half):
        for j, w in enumerate(binom):
            B[2 * i + j] += c * w
    rows.append([a + b for a, b in zip(A, B)])
    if mm < 5:
        continue
    C = center(2 * mm)
    coeff = lambda P, x: P[x] if 0 <= x < len(P) else 0
    failures = []
    for M in range(-1, 2 * C + 2):
        for N in range(-1, M + 1):
            lhs = coeff(A,M) * coeff(B,N) + coeff(A,N) * coeff(B,M)
            rhs = coeff(A,M+1) * coeff(B,N-1) + coeff(A,N-1) * coeff(B,M+1)
            if lhs < rhs:
                failures.append((M, N, lhs - rhs))
    print(mm, len(failures))
```

## Research consequence

The results separate two proof routes:

1. adjacent ratio ordering of the geometric and smoothing recurrence summands
   is already false in a kernel-certified finite instance; but
2. the stronger rectangular partial-synchronization inequality survives every
   exact test in `5 ≤ m ≤ 20`.

The missing mathematical step is therefore not a better one-dimensional ratio
comparison. It is a convolution/transport proof for the full rectangular
synchronization of the aggregate geometric prefix and the top smoothing block,
or a counterexample at a larger parameter.
