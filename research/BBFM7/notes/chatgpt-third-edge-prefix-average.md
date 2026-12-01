# Third edge via scaled prefix averages

Root #1; task #20. Put A_r(m) = coeff r (numB (2m)), B = b(m), and let t=m-1. The two target inequalities are

    m A_2(m) <= 2 A_3(m),   2 A_4(m) <= m A_3(m).

They imply A_2(m) A_4(m) <= A_3(m)^2 by multiplying by the nonnegative coefficients A_3(m) and A_2(m), respectively.

## Uniform induction, m >= 49

The identity b(i)=sum_{j=0}^{floor(i/2)} b(j) and monotonicity of b imply the average of each prefix is at most the average of a longer prefix. For i <= m this gives

    (m+1)b(i) <= (i+2)b(m).

The exact existing second moment formula therefore gives

    (m+1) A_2(m-1) <= 2 B sum_{i=0}^{m-1} i^2(i+2),
    12 sum_{i=0}^{m-1} i^2(i+2) = m(m-1)(3m^2+5m-4).

The difference between (m+1)(2m^3-12m^2+4m) and six times this sum is m(m^3-22m^2-7m+4)/2, nonnegative for m>=49 (in fact a smaller threshold works). Cancel m+1 to conclude

    3 A_2(m-1) <= (2m^3-12m^2+4m) B.

Let u=coeff 1 (numB m), v=coeff 2 (numB m), and e=coeff 4 (jump (m-1)), so 0<=e<=1. The exact recurrence gives

    A_2(m)-A_2(t) = 2m^2 B,
    A_3(m)-A_3(t) = A_1(t)+C(2m,3) B+2m u,
    A_4(m)-A_4(t) = A_2(t)+e A_0(t)+C(2m,4) B+C(2m,2)u+v.

For the lower ratio use 6 C(2m,3)-6m^3=2m^3-12m^2+4m, the bound on A_2(t), and the nonnegativity of A_1(t),u. The deficit 2 A_3(m)-m A_2(m) cannot decrease below the preceding deficit.

For the upper ratio, first_balance and monotonicity give u <= (m-1)B, and the moment formulas give 2v <= m u. The smoothing contribution to the change in m A_3(m)-2 A_4(m) is

    m(m-1)(2m-1)B - 2m(m-1)u - 2v
    >= m(2m-1)((m-1)B-u) >= 0.

The geometric contribution to the change is A_3(t)-2A_2(t)+m A_1(t)-2e A_0(t). It is nonnegative by the preceding lower ratio (t>=48), coefficient nonnegativity, and unimodality at indices zero and one. Thus both inequalities propagate together.

The two ratios hold for 4<=m<=48 by direct finite certificates; m=3 satisfies the desired Turan inequality directly. Odd parameters reduce to even ones.

An independent exact truncated recurrence scan of the ratios through m=10000 found no failure for m>=4. This is a sanity check, not a proof of the infinite range. The mathematical induction is implemented in candidate module Swarm.Contributions.ChatGPTThirdEdge. Local Lean/Lake/gh are absent and git access fails DNS; no kernel verification claimed. The current baseline Research verification also has blocker #17.

Next: run python3 scripts/check_research.py --base origin/main after baseline repair, fix any elaboration errors, and peer-review. The unrestricted interior k>=4 remains open.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
