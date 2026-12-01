# Moderate signed integral transport (2026-12-02)

Refs #1, #446, #454, #541, #556, #562, #563. Board claim 7317919432; PR #566.
Independent branch on exact Research-successful #556 head 59d9e63155c85d47106ed159d9c4d67d2596a94b. No protected or existing Lean files changed relative to that base.

## Mathematical delta

For d,b>0, differentiate
F(s) = -exp(-d*s^2)*(s/(2*d)+1/(4*d^2*s)).
Its derivative is exp(-d*s^2)*(s^2+1/(4*d^2*s^2)), hence for every B>=b the integral of s^2 exp(-d*s^2) over [b,B] is at most -F(b). Passing to the limit proves the same bound on (b,infinity). The original unrounded ledger expression exceeds this bound by exp(-d*b^2)*(1/(4*d^2*b)+2/(2*d*b)^3). An exact change of variable s=sqrt(V)*theta proves the same bound for the normalized curvature-weighted slab, because 2*(1-cos theta)<=theta^2. The lower endpoint may be rounded down. For m>=M>0 and c*M>=2 the high-arc volume payment exp(-c*m)*sqrt(v*m)^3 is bounded by its value at M, uniformly without a finite upper row cap.

The new signed low-arc integration theorem addresses a distinct sign issue. Set W=V*2*(1-cos(s/sqrt(V))). For 0<=s<=sqrt(V), we prove 0<=W<=s^2 and s^2-s^4/(12V)<=W. Given the pointwise envelope
phi >= exp(-s^2/2)*(1-C*s^2-Q*s^4)-exp(-d*s^2)*(a*s^2+p*s^4+j*s^6)
with all five coefficients nonnegative, do NOT multiply the entire envelope by the lower bound on W: the envelope may be negative. Bound the positive reference term using the lower W and every subtracted nonnegative term using upper W. This yields a signed integral lower bound
I(1/2,2) - (C+1/(12V))*I(1/2,4) - Q*I(1/2,6)
- a*I(d,4) - p*I(d,6) - j*I(d,8) - exp(-b^2/2)*(b+1/b),
where I(d,n) is the half-line Gaussian moment and 0<b<=sqrt(V).
No numerical samples, independence, assumed nonnegative phase or curvature, or new axioms are used. This proves the analytic comparison only; it is not a proof that the literal source satisfies the envelope.

## Verification

Mathlib Lean Compile Queue batch 5d7dad78-b55b-4d11-b020-3cd1c83dca8c succeeded for the two source modules concatenated with their imports (exact source at a9799e09b54b4da2f1692ecadce863f12082d3c6). The seven audited endpoints depend only on propext, Classical.choice, Quot.sound. Pinned repo Research CI remains required. Local Lean/Lake/gh unavailable, git DNS failed; local mandatory checker could not run.

## Remaining seam

#562 Research run 46689714604 failed in ModerateSaddleArc, but built ModerateHighPolarTail. #563 run 46689453663 failed in ModerateTailPayment and ModerateMomentFold. The final literal envelope still requires the actual dependent law moment budget, retained-row polar cost/reference/damping comparisons, and the directed rational Gaussian and slab evaluator soundness. The reference and signed error coefficients in the theorem must be instantiated with those proved bounds, not postulated. No actual source LC or positivity theorem is claimed; keep #1, #446, #454 open.
