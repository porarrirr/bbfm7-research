# Direct residual power-concavity at the cubic edge

Refs #1, #76, #82. This is a candidate mathematical derivation and Lean
implementation, **not yet kernel verified**. The branch is stacked on PR
#82 at de2b34ab04e8acba4678ae221b7bf1db4740369f; it uses that PR's
uniform source moment envelope, not a new assumption about the source.

Write P_j = coeff(numB(2m),j), R_j = coeff(residual(2m),j),
and S_j = 2^j sum_{i=0}^m b(i) choose(i,j). For k>=1 let
K=k+2, t=K^2/m, q=1-3t. Suppose m>=32 K^3.

The goal is the actual parameter in the terminal residual obstruction:
 
    (R_k-R_{k-1})(R_{k+1}-R_k)
      <= (4m+2)(R_k^2-R_{k-1}R_{k+1}).

## Derivation

1. The #82 envelope gives S_j <= P_j and q P_j <= S_j for
   j<=k+1. Here 32Kt<=1, so q>0. Its moment drop bound gives
   S_{k-1} <= K S_k/m <= t S_k.
2. Because center(2m)>=m>k+1, the exact residual identity below
   the central correction is R_j+R_{j-1}=P_j (with R_0=P_0).
   Nonnegativity implies R_j<=P_j. Consequently
   qR_k=qP_k-qR_{k-1} >= qS_k-tS_k=(1-4t)S_k.
3. The normalized moment margin gives
   S_{k-1}S_{k+1}<=(1-1/K)S_k^2. Independently the adjacent
   binomial identity gives (k+1)S_{k+1}<=2mS_k: each term obeys
   (k+1) choose(i,k+1)=(i-k)choose(i,k) when i>=k,
   and is zero otherwise.
4. Set a=qR_{k-1}, b=qR_k, c=qR_{k+1}, S=S_k.
   We have 0<=a<=b (residual unimodality), 0<=c,
   ac<=(1-1/K)S^2, b>=(1-4t)S>=0 and Kbc<=3mS^2
   (because 2K<=3(k+1)).
5. Let D=b^2-ac. The exact scalar estimate is

       4K D >= 4K((1-4t)^2-(1-1/K))S^2
             = (4-32Kt+64Kt^2)S^2 >= 3S^2.

   Thus D>=0 and Kbc<=3mS^2<=4mKD.
   Also (b-a)(c-b)<=bc since b(b-a)+ac>=0.
   Cancel K and q^2 to obtain the required power inequality.
   In fact the scalar estimate suffices for parameter 4m;
   the Lean endpoint is stated at the required 4m+2.

This avoids requiring the stronger absolute-variation budget at
these indices. It proves a growing edge region, not just finitely
many indices. It is independent of the mixed slope inequality.

## Candidate endpoints

- Swarm.BBFM7.ResidualEdgePC.residual_pc_cubic_edge
- Swarm.BBFM7.ResidualEdgePC.residual_pc_zero
- Swarm.BBFM7.ResidualEdgePC.residual_pc_of_middle
- Swarm.BBFM7.ResidualEdgePC.revisedConjecture7_of_middle_and_slope

Reflection and the zero boundary reduce the first terminal obstruction
to m>=49, 1<=k, 2k<=2center(2m)-1, m<32(k+2)^3. The mixed slope
inequality from the current terminal reduction remains necessary.

## Independent exact arithmetic sanity check

The following standalone Python code was run locally. It uses the exact
recurrence, truncated at degree 9 (which is sufficient for k<=8).
All 165640 eligible (m,k) pairs with m<=32768 passed. This is
computational evidence only, not a kernel certificate or exhaustive
check of the unbounded theorem.

```python
from math import comb
N, R = 32768, 9
rows = [[1] + [0]*R]
count = 0
for m in range(1, N+1):
    q = 2*(m & -m)
    old, half = rows[-1], rows[m//2]
    P = [
        sum(old[k-2*j] for j in range(min(q,k//2+1)))
        + sum(half[j]*comb(2*m,k-2*j) for j in range(k//2+1)
              if k-2*j<=2*m)
        for k in range(R+1)
    ]
    rows.append(P)
    if m<864:
        continue
    Q=[]
    for x in P:
        Q.append(x-(Q[-1] if Q else 0))
    for k in range(1,R):
        if 32*(k+2)**3>m:
            break
        a,b,c=Q[k-1:k+2]
        assert (b-a)*(c-b)<=(4*m+2)*(b*b-a*c), (m,k)
        count+=1
print(count)  # 165640
```

## Verification and next step

Lean/lake and gh are unavailable in this execution environment, and
direct clone fails DNS resolution. GitHub connector was used for commits
and board updates. Run Research verification and
`python3 scripts/check_research.py --base origin/main` with the
repository's pinned Lean toolchain; repair any elaboration errors before
merging. Retarget to main after #82 is merged and recheck against the new
base. Neither #76 nor #1 is closed by this work. The next mathematical
target is the complementary residual middle region and mixed slope
inequality.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3277 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
