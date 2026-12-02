# Concurrent shoulder overlap: cubic-phase saddle

Follow-up to the quadratic edge / low-row bridge in PR #158.
PR #156 appeared during the same session (head c20b0de5a18544725a24abf5263a0b8b416e3aea).
Its note cubic-phase-shoulder.md proposes for the same literal positive
path families F, 0<lambda<=1/8, 192<=m lambda<=384, integer
k=mu(lambda)-5/lambda:

    F[k]>0, relative Turan margin >=1/(120V).

This is EXACTLY the shifted saddle in #149, so the continuous domains
meet at m lambda=384 with no rounding gap. At m>=8192, both these
small-N regimes meet lambda<=1/8. The low-row outer bridge in #158
already reaches #149 for every m>=8192, not only m>=2^19.
Consequently the #156 candidate extends that combined coverage to
every integer k with 0<=k<=c-(17/2)m, m>=8192, with core margin
>=1/(120m^2). The lower endpoint follows from the exact estimate in
#156: at lambda=192/m,

    (c-k)/m <= sum_{j>=0} tanh(96/2^j)+5/192
            <= 7+2/3+3/4+5/192 <17/2.

Reflection gives the core suffix. The count budget in #86 would
absorb a GLOBAL 1/(120m^2) margin at these rows:
b(2m)>=m^4/16384>=960m^2 for m>=8192, by the four independent
partition multiplicities of sizes 2,4,8,16 as in #148.
This is an overlap observation, not an independent certification
of #156, and the GLOBAL margin is still missing. In particular
the central shoulder and the finite-row closure are not proved.
PR #157 also independently supplies a quadratic edge at different
constants; the forward-ratio argument in #158 was developed before
that parallel result and does not rely on it.

All analytic dependencies remain mathematical proof candidates until
formalized and checked. Do not infer the registered target from this
combination or from helper-only CI.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
