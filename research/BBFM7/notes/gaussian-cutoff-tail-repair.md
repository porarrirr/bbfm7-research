# Gaussian cutoff-tail repair (#225, #226)

Root #1. Independent branch based on main `076a1cd75734ec8b7b2f9411fd373035d2ce6d27`.
Original mathematical and Lean candidate: #226, head
`6ae4e2cd6f5bfa18d8e7f00ab25cd34578089edd`.
The failed run 46539923771, job 142275743798, pinpoints the actual
compile failures. The contribution preserves all four stated conclusions
and the original namespace; it is an alternative repair of #226, not a
second independent copy to merge together with it.

Independent mathematical audit: for d,a>0, let
M_n(a,b)=integral over [a,b] of x^n exp(-d*x^2). Differentiating
x^(n+1) exp(-d*x^2) gives the exact recurrence
2d M_(n+2)=(n+1)M_n+a^(n+1)exp(-d*a^2)-b^(n+1)exp(-d*b^2).
For b>=a the last term can be discarded, with the indicated sign.
The first moment identity follows by differentiating -exp(-d*x^2).
Since a<=x on the interval, a M_0<=M_1. Dividing by positive 2da
gives the zeroth bound. Natural-power Gaussian integrability justifies
passing both sides of the recurrence to the limit. Taking n=0 and
substituting the zeroth bound gives the second moment bound
exp(-d*a^2)*(a/(2d)+1/(4d^2a)), which is no greater than the
TG(d,a,2) budget of #158. Induction on n gives the stated all-even
recurrence; there is no assumed quadrature, tail estimate or independence.

Repairs from CI: avoid failing redundant simp calls in derivative
conversion; explicitly unfold the integrand before natural-power
integrability; fix the implicit volume measure in interval monotonicity;
use a direct ordered-addition transitivity proof after commuting the
positive multiplier; avoid unnecessary sequence-focus lint failures.
The mathematical constants and theorem types are unchanged.

Local Lean, Lake and gh are absent and git access failed DNS. Claim
7296827268 recorded in board-compatible format via the connector;
local board CLI and mandatory local check could not run. CI on this
branch is required before reporting verification; the next exact
command is `python3 scripts/check_research.py --base origin/main`.
No original main Lean module, protected source, registry, dependency or
verification code changed. The actual certificate cell replay and
the terminal theorem remain open.
