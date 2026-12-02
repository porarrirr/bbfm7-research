# Polynomial count absorption without enumeration

Refs #1, #169, #160, #161, #162, #86. This is a new Lean proof candidate
of an unconditional count inequality needed by the positive-core route,
not a proof of the analytic margin or the registered conjecture.

Let B(m)=b(2m). The protected recurrence and odd/even equality imply
B(0)=1 and B(m+1)=B(m)+B(floor((m+1)/2)). Define
A_0=1 and A_(d+1)=(d+1)2^d A_d. Then for all natural d,m,

    (m+1)^d <= A_d B(m).

Proof by induction on d and then m: monotonicity gives B>=1 for d=0.
The m=0 inequality follows from A_d>=1. For the step, the previous degree
bound at q=floor((m+1)/2), together with m+2<=2(q+1), gives

    (d+1)(m+2)^d <= A_(d+1) B(q).

The elementary inequality (x+1)^(d+1) <= x^(d+1)+(d+1)(x+1)^d
for x>=0 follows by induction, and gives the increment bound.
Combining with the same-degree bound at m and B's exact recurrence proves
the claim. No finite table or analytic curvature hypothesis is needed.

A_8=8! * 2^28 < 2^44. For m>=8192, m^6>=2^78, hence
2^34*m^2*A_8<=m^8<=(m+1)^8<=A_8*B(m). Cancel A_8>0.
This is precisely the count premise 8*(2^31*m^2)<=b(2m)
of #86 for the weakest current candidate margin in #162.

Lean candidate: Swarm.BBFM7.CountAbsorption.polynomial_count_lower and
count_absorption. The toolchain and direct git DNS are unavailable in this
session, so local pinned verification was not performed. Await Research CI
and audit before treating this source proof as kernel-certified; #169 and
the root issue remain open. This does not remove the need to prove the
analytic core margin or the finite source base in Lean. No protected files
were modified.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
