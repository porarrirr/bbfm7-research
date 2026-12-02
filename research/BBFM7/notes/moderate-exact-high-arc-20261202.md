# Exact moderate high arc (1 <= theta <= pi)

Refs #454 #446 #568 #566 #570. Claim 7330461095, independent stacked contribution on exact #568 d8baa86efbb99dc10272288bcb29f0a8f4c36274.

For h=ceil(m/2)=(m+1)/2, the actual root bad prefix has mass at most rho(z)^h times the source mass, by the audited root_bad_le. With v0 the directed lower root variance, rho(z)<=1-2v0<=exp(-2v0). Thus the bad fraction is <=exp(-m*v0) even for odd m. Outside that prefix there are at least m unit factors. On [1,pi], 1-cos(theta)>=2(23/48)^2; the exact complex unit factor modulus is <=exp(-2v0(23/48)^2)(1+z). This proves the good-root rate at least the unchanged ledger's c0=2(1-2/M)v0(23/48)^2. Summation, not an assertion of independent lags, gives the two exponential payments for the literal normalized numB phase.

The verified signed_high_integral theorem uses nonnegative curvature weight and its UPPER bound theta^2 on the negative phase envelope. It multiplies by sqrt(V)^3, uses V<=m*vu and the actual rate guards 2<=c0*M, 2<=v0*M, and compares to the real endpoint volumes at M, even on the unbounded band. accepted_high_guards and row_zero_variance were checked against the original literal ledger and #567 row_enclosures. No new cell or guard. Use #570's volume_arithmetic for the final outward rational rounding; a duplicate unverified rounding draft was removed.

Independent Lean 4 Compile Queue:
- 780f5ee3-9f8d-45f6-b087-974290d6f623: five core theorems passed.
- 419817e2-cea0-402e-8132-5d53923c0096: two normalized signed volume theorems passed.
- 34699063-dcf0-4c2c-b0b1-42b202e031b4: five core and three exact ledger theorems passed, using the verbatim SingleGeometricLedger and ModerateLedgerPolarRows.
Ten distinct new theorem audits report propext, Classical.choice, Quot.sound only. Standalone tests, not an exact repository build. Queue then returned Session terminated, even for a trivial check. Actual-source module endpoints family_high, actual_high_arc, accepted_high_arc, accepted_high_integral are candidates using existing audited root mass and exact Fourier evaluation; not independently compiled. Exact repository CI is required, including the inherited #563/#567 frontiers. Local required checker unavailable as in #568. No protected changes or placeholders.

Remaining: verify the literal wrapper; apply #570 volume_arithmetic and recursive slab soundness; finish low-arc literal source envelope and full integral assembly, 460-cell kernel acceptance and saddle closure. Do not claim full LC or close issues.