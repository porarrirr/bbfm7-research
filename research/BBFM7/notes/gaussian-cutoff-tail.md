# BBFM7 Gaussian cutoff tail (issue #225)

Root: #1. Outer saddle certificates #148, #149 and #158 require small
cutoff-dependent Gaussian integral budgets, not only the whole half-line
moments treated by #215/#218. Main base: 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

Let d>0, a>0 and M_n(a,b)=integral from a to b of x^n exp(-d*x^2).
The two exact finite identities are

    2*d*M_1(a,b) = exp(-d*a^2)-exp(-d*b^2),
    2*d*M_(n+2)(a,b) =
        (n+1)*M_n(a,b) + a^(n+1)*exp(-d*a^2)
                        - b^(n+1)*exp(-d*b^2).

They follow from differentiating -exp(-d*x^2) and
x^(n+1)*exp(-d*x^2), respectively. On a<=x<=b,
a*exp(-d*x^2)<=x*exp(-d*x^2), and the upper endpoint
terms are nonnegative. Hence the zeroth tail is bounded by
exp(-d*a^2)/(2*d*a). Integrability follows from the pinned mathlib
Gaussian integrability theorem (natural powers are the special case
of real powers). Passing to the limit of interval integrals gives
an unconditional recurrence inequality on (a,infinity).

In particular the second moment is bounded by
exp(-d*a^2)*(a/(2*d)+1/(4*d^2*a)). The even-moment budget
recursively factors out this same exponential:

    B_0 = 1/(2*d*a),
    B_(j+1) = ((2*j+1)*B_j+a^(2*j+1))/(2*d).

This avoids numerical quadrature and preserves the sharp cutoff
dependence of the outer certificate. For rational d,a, the coefficients
B_j can be enclosed by rational arithmetic; the exponential factor
is the only transcendental evaluation remaining in this budget.

The Lean module states finite identities, integrability/limit transport,
the zeroth and second moment estimates, and the recursive even-moment
estimate. It does not assert the terminal conjecture or replay the
actual interval certificate. Other gaps (source path damping,
saddle transport, interval replay and finite bridge) remain distinct.

Verification status: this is an uncompiled proof candidate. Direct
GitHub git transport failed DNS resolution in the available container;
Lean, Lake and gh are not installed there. The claim and branch were
recorded through the GitHub API, not scripts/board.py. Required next
command on a pinned checkout:

    python3 scripts/check_research.py --base origin/main

Do not count the contribution as kernel verified until Research
verification succeeds for the exact PR head and base. No protected
source or registry changes are intended.
