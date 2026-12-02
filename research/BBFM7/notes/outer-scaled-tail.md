# Uniform high-arc payment (#441)

Root #1. Dependencies: #410 head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6 and byte-identical root damping module from #308 head e0c0408a41f17df96bd1f883d49ccec53a914ff9. Both dependency heads had successful Research runs. The new module is BBFM7OuterScaledTail.lean.

For z>0 and 1<=theta<=pi, cos(theta)<=11/20 by the sine cubic lower bound at 1/2 and cosine monotonicity. Apply the exact all-path root prefix estimate with M=9/10, lo=q=0. Dividing by the strictly positive literal numerator mass yields |phase| <= 3 exp(-0.9 m z/(1+z)^2). No bad-path remainder, independent-law replacement or finite grid.

For 0<z<=1/3, unit variance >=9z/16, giving 3 exp(-mz/2). For 1/3<=z<=8/9, unit variance >=3/16, giving 3 exp(-m/6). These inequalities apply to all k.

For z=exp(-lambda), the actual reference variance V satisfies V<=5N for large tilt N=mz>=49 (lambda>=1); V<=18m for moderate tilt m>=2048 (lambda>=1/9). For A>=1 and 0<=V<=A, V sqrt(V)<=A^2. Since 2(1-cos theta)<=4 and pi-1<=4, the absolute curvature integral on [1,pi] times V sqrt(V) is at most 1200 N^2 exp(-N/2) or 15552 m^2 exp(-m/6). For x>=n>0, c>=2/n, the exponential tangent bound proves x^2 exp(-cx)<=n^2 exp(-cn). Using exp(-1)<=3/8, the endpoint rational bounds 1200*49^2*(3/8)^24 and 15552*2048^2*(3/8)^64 are both <=1/1000.

New Lean proof candidates: large_scaled_tail and moderate_scaled_tail. They quantify over the full large/moderate parameter domains and remove the high arc estimate as a separate analytic premise; they do NOT establish positivity of the signed integral on [0,1], or full log-concavity. No terminal theorem is asserted. Local Lean/Lake/gh unavailable; git DNS failed; required local check not run. Exact-head Research verification remains necessary; keep issue open until CI and review. Next: connect signed lower-frequency estimates to these absolute payments, including small-variance endpoints.
