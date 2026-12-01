# Finite bridge: source-linked rounded replay

Task #166; dependent on #168, independently auditing #160's finite certificate. This is a **proof candidate**, not a checked proof of the conjecture or even of the full finite bridge. The original definitions are unchanged.

## Mathematical audit

For mantissa (a,e) representing a*2^e, normalized with 0 <= a < 2^64 and either e=0 or a >= 2^63, exact doubling adds no rounding depth. Rounded addition discards less than one unit at the larger exponent (or two on normalization). With S=2^63 it preserves the lower bound (1-1/S)(x+y) and upper bound x+y. If the output exponent is zero, both input exponents are zero and the operation is exact. Inductively, for an expression DAG of rounded additions and exact doublings, at addition depth D:

    (S-D)*T <= S*L <= S*T.

Here T is the exact nonnegative coefficient and L the computed lower bound. Sharing subexpressions does not change this estimate. For the finite stream, row m with v=valuation_2(m) increases each old depth by 2*min(r,v+1)+max(0,v+1-r) in the mask pass, then adds at most v+1 along the deepest-to-shallowest carry chain. Thus D_max(m) <= D_max(m-1)+3*(v+1). For 1 <= m <= 8191, v <= 12, so D_max(m) <= 39*m <= 319449 < 2^23. The relative loss is at most 2^-40. The executable replay also checks its recorded depth directly.

For rounded triples, align the mantissa products at the larger product exponent, rounding the middle square down and neighbor product up. With aligned products A',B', checking A' >= B'+ceil(B'/2^38) proves (1+2^-38)*L_left*L_right <= L_middle^2. Since (1+2^-38)*(1-2^-40)^2 >= 1, the true Turan inequality follows. The all-zero-exponent branch is exact, including equality cases, and zero mantissas force exact zero in the finite-depth regime.

## Candidate Lean implementation

- BBFM7ShiftStreamDepth.lean: Expr.eval_accuracy, Expr.eval_zero_exp_exact, streamDepth_finite.
- BBFM7ShiftStreamCompare.lean: directed integer comparator and goodTriple_sound.
- BBFM7ShiftStreamArrays.lean: executable full arrays, per-coefficient expression witnesses, exact tail and RowState.check_sound.
- BBFM7ShiftStreamReplay.lean: maskOps_poly, nextLayers_rep, runCheck_sound and finiteBridgeCheck_sound. The checker starts with 14 constant layers, applies the exact source mask and newest-row carry, and checks all indices of original rows m=3..8191.

The explicit outstanding obligation is finiteBridgeCheck = true. No external output is asserted as a Lean theorem. Kernel evaluation of the full arrays may be prohibitively expensive; chunking with checked checkpoint states or a more efficient kernel-compatible representation may be required. Do not use native_decide to bypass the repository's trust policy.

## Independent diagnostics (Python exact integer arithmetic, not proof)

- 114674 layer-depth updates through m=8191: all satisfy the proved bound; final layer-zero depth 32751, matching #160.
- 100000 shared expression nodes: normalization, relative error, zero-exponent exactness and zero mantissa checks all pass.
- 100000 triple comparisons: all 49974 accepted comparisons satisfy the true exact inequality.
- Full-array vs centered half-array mantissa replay: all 1408512 compared coefficients through m=128 across all 14 layers agree. This checks representation and operation ordering, not additional conjecture coverage.

The following exact diagnostic reproduces the depth bound and checks the independently implemented arithmetic:

```python
from random import Random
S=1<<63; U=1<<64; rng=Random(6237)
def add(x,y):
    if x[1]<y[1]: x,y=y,x
    a,e=x; b,f=y; s=a+(b>>(e-f))
    return (s,e) if s<U else (s//2,e+1)
def twice(x):
    a,e=x
    return (a,e+1) if a>=S else (a*2,e)
def val(x): return x[0]<<x[1]
def ceil(x,d): return (x>>d)+bool(x%(1<<d))
def good(l,a,r,ex):
    if not l[0] or not r[0]: return True
    if not a[0]: return False
    A,B=a[0]**2,l[0]*r[0]; ea,eb=2*a[1],l[1]+r[1]; e=max(ea,eb)
    A=A>>(e-ea); B=ceil(B,e-eb)
    return A>=B if ex else A>=B+ceil(B,38)
dep=[0]*14
for m in range(1,8192):
    v=(m&-m).bit_length()-1
    for r in range(14): dep[r]+=2*min(r,v+1)+max(0,v+1-r)
    for r in range(v,-1,-1): dep[r]=1+max(dep[r],dep[r+1])
    assert max(dep)<=39*m<1<<23
assert dep[0]==32751
nodes=[((0,0),0,0),((1,0),1,0)]
for i in range(100000):
    a=rng.choice(nodes)
    if rng.randrange(3)==0:
        x,t,d=twice(a[0]),2*a[1],a[2]
    else:
        b=rng.choice(nodes); x,t,d=add(a[0],b[0]),a[1]+b[1],1+max(a[2],b[2])
    if i%20==0:
        for j in range(65): x,t=twice(x),2*t
    assert 0<=x[0]<U and (x[1]==0 or x[0]>=S)
    assert (S-d)*t<=S*val(x)<=S*t
    if x[1]==0: assert val(x)==t
    if x[0]==0: assert t==0
    nodes.append((x,t,d))
accepted=0
for i in range(100000):
    l,a,r=(rng.choice(nodes) for _ in range(3)); ex=all(x[0][1]==0 for x in (l,a,r))
    if good(l[0],a[0],r[0],ex):
        assert l[1]*r[1]<=a[1]**2
        accepted+=1
assert accepted==49974
```

No local Lean/lake/gh installation or GitHub network checkout was available; the board actions and source commits were made through the GitHub connector. Local research/axiom audit was not executed. CI, elaboration fixes, proof of the Boolean equality, and the analytic certificates are still required.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3248 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
