# Residual-only induction and mixed power defect

Status: candidate Lean reductions and exact integer computation; no passing Lean check is asserted.

## Reduction

For an even source parameter n=2m+2 >= 100, suppose its residual R has power-concavity parameter n-2. Multiplication by 1+X preserves quantitative concavity with parameter n-1, by the upstream Bernoulli closure theorem. The source differs from (1+X)R only at the center. Below the center minus one, every triple is unchanged. At the center minus one, upstream proves ordinary discrete concavity (not merely a Turan inequality); monotonicity and the identity

D_p(a,b,c) = p(b^2-ac)-(b-a)(c-b)
           = p b(2b-a-c)+(p-1)(b-a)(c-b)

give the desired power inequality. At the center, symmetry and the maximum property give it directly. Reflection handles the other half.

Thus the source power-concavity step needs no independent geometric source or source mixed-defect estimate. The exact residual recurrence is R_new = F + G, with

F = jump(m) R_old + central signed correction,
G = (1+X)^(2m+1) numB(m+1)(X^2).

The upstream refinement theorem proves G power-concave with parameter 2m from the half-source hypothesis. For any two triples a,b,c and A,B,C,

D_p(a+A,b+B,c+C) = D_p(a,b,c)+D_p(A,B,C)+M_p,
M_p = p(2bB-aC-Ac)-(b-a)(C-B)-(B-A)(c-b).

Therefore only D_{2m}(F)>=0 and M_{2m}(F,G)>=0 remain as sufficient inductive step obligations. The exact statement is ResidualStep, with hypotheses PairPC m and half-source power-concavity. These are not yet proved. The finite PairPC bases for 6<=t<=49 and the ordinary log-concavity cases 6<=n<12 are separate unverified obligations. The conditional theorem in the new module has these hypotheses explicitly and is not a terminal theorem.

## Exact screening

Using integer polynomial multiplication packed into nonoverlapping byte slots, I tested the lower half including the zero-extended left boundary. Source summands had symmetric arrays; dividing out 1+X after subtracting the central alternating amplitude gave two symmetric residual summands. Each slot width was at least the bit length of the total coefficient mass, so no multiplication carries can change adjacent coefficients.

Observed output through 640:
- 390278 source triples (even n=10..640): source cross LC and source mixed power defect nonnegative; source summand power defects also nonnegative for the subset n>=18.
- 389884 residual triples (even n=18..640): both individual power defects and the mixed power defect nonnegative, with p=n-2.
- No failures in any tested condition. The command printed its final result before the outer runtime's 45-second timeout; this is computational evidence, not a Lean certificate.
- The restriction n>=18 matters: separate small scans found failures in residual geometric PC at n=12,16 and residual mixed PC at n=16.

Reproduction (save the following as cross.py outside proof modules and run python3 cross.py 640):

```python
from math import comb
from sys import argv
limit = int(argv[1]) if len(argv) > 1 else 640
rows = [[1]]
counts = [0, 0]
failures = {}
def check(tag, n, k, delta):
    if delta < 0:
        failures.setdefault(tag, [0, (n, k)])[0] += 1
for m in range(1, limit // 2 + 1):
    n = 2 * m
    L = 2 * (m & -m)
    p, q = rows[-1], rows[m // 2]
    w = ((sum(p) * L + (sum(q) << n)).bit_length() + 7) // 8
    N = max(len(p) + 2 * (L - 1), 2 * len(q) - 1 + n)
    def pack(xs, stride=1):
        a = bytearray((stride * (len(xs) - 1) + 1) * w)
        for i, x in enumerate(xs):
            a[i * stride * w:(i * stride + 1) * w] = x.to_bytes(w, 'little')
        return int.from_bytes(a, 'little')
    def unpack(x):
        a = x.to_bytes(N * w, 'little')
        return [int.from_bytes(a[i:i+w], 'little') for i in range(0, len(a), w)]
    f = unpack(pack(p) * pack([1] * L, 2))
    g = unpack(pack(q, 2) * pack([comb(n, i) for i in range(n + 1)]))
    a = [x + y for x, y in zip(f, g)]
    rows.append(a)
    c = N // 2
    assert f == f[::-1] and g == g[::-1]
    amp = sum(f[::2]) - sum(f[1::2])
    r, s = [], []
    x = y = 0
    for k in range(N):
        x = f[k] - x - (amp * (-1)**c if k == c else 0)
        y = g[k] - y
        r.append(x); s.append(y)
    assert r.pop() == s.pop() == 0
    assert r == r[::-1] and s == s[::-1]
    def triple(v, k):
        return (v[k-1] if k else 0, v[k], v[k+1] if k+1 < len(v) else 0)
    def defects(A, B, p):
        a,b,c=A; x,y,z=B
        cross = 2*b*y-a*z-x*c
        mixed = p*cross-(b-a)*(z-y)-(y-x)*(c-b)
        return (p*(b*b-a*c)-(b-a)*(c-b), p*(y*y-x*z)-(y-x)*(z-y), cross, mixed)
    if n >= 10:
        for k in range(c+1):
            df, dg, cross, mixed = defects(triple(f,k), triple(g,k), n-1)
            counts[0]+=1
            check('source-cross-LC',n,k,cross)
            check('source-cross-PC',n,k,mixed)
            if n >= 18:
                check('source-geometric-PC',n,k,df)
                check('source-smoothing-PC',n,k,dg)
    if n >= 18:
        for k in range(c):
            dr, ds, cross, mixed = defects(triple(r,k), triple(s,k), n-2)
            counts[1]+=1
            check('residual-geometric-PC',n,k,dr)
            check('residual-smoothing-PC',n,k,ds)
            check('residual-cross-PC',n,k,mixed)
    if n in (128, 256, 512, 640):
        print('through', n, counts, failures, flush=True)
print('final',limit,counts,failures)
```

Output:
```
through 128 [10758, 10620] {}
through 256 [50342, 50140] {}
through 512 [232038, 231708] {}
through 640 [390278, 389884] {}
final 640 [390278, 389884] {}
```

## Next actions

1. Prove or refute ResidualStep's geometric and mixed inequalities, perhaps separating off the central correction and treating the even-spaced convolution in the remaining region.
2. Generate kernel-checked finite PairPC bases using the existing source and residual packed coefficient certificates (through n=96; n=98 has an existing central source certificate requiring a residual bridge). 
3. Verify the candidate Lean module. This runtime lacks Lean/lake/gh and GitHub DNS. The baseline protected build failure is tracked in #17.

Candidate source: Swarm/Contributions/BBFM7ResidualPCBridge.lean, initial commit ff9ce9e8925858ecf65d4c5f7619e28fc2ccb76c. No change to protected sources or the fixed target.
