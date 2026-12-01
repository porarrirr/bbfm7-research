# Second edge via a prefix bound

Root #1; task #4. Put t=m+1, A_i(n)=(numB n).coeff i. The recurrence gives A3(2t)-A3(2t-2)=A1(2t-2)+choose(2t,3)b(t)+2t A1(t). The first balance yields the exact expression 3ΔA3=(4t³+2t)b(t)-6 sum_{j<t}(t-j)b(j). Since b(t)=sum_{j≤floor(t/2)}b(j), this weighted sum is at least t b(t)/2, hence 3ΔA3≤4t³b(t). Together with ΔA2=2t²b(t), induction proves 3A3(2m)≤2m A2(2m). Also 3Σj²b(j)≥(2m+1)Σjb(j): induction uses 2Σ_{j≤m}jb(j)≤m(m+1)b(m+1) by monotonicity. Thus 2m A1≤3A2 and multiplication proves the second edge.

Independent integer check: iterate odd n by copying previous entries, even n=2t by b[n]=b[n-2]+b[t], A1[n]=A1[n-2]+n*b[t], A2[n]=A2[n-2]+2*t*t*b[t], A3[n]=A3[n-2]+A1[n-2]+comb(n,3)*b[t]+n*A1[t], starting at b[0]=1 and A1=A2=A3=0. For 5000 even parameters 2..10000, checked 3ΔA3≤4t³b(t), (2t+1)A1≤3A2, 3A3≤2t A2, A1*A3≤A2²; all passed. This checks only the recurrence arithmetic, not source equality or Lean.

Lean theorem `Swarm.BBFM7.SecondEdgePrefix.second_edge` now compiles locally with `lake env lean -M6144 -DwarningAsError=true Swarm/Contributions/BBFM7SecondEdgePrefix.lean`. The import was narrowed from the protected aggregate `BBFM.Results` to `BBFM.Binary.Results`; no protected file is changed. This proves the unconditional second edge `(numB n).coeff 1 * (numB n).coeff 3 ≤ (numB n).coeff 2 ^ 2` for every `n`, but it is not a terminal proof. Full verification command: `python3 scripts/check_research.py --base origin/main`.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3277 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
