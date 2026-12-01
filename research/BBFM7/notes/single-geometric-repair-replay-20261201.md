# Single-geometric moderate ledger repair and replay (2026-12-01)

Refs #454 #446 #510 #498 #500 #493 #478 #397. Claim 7312911429.

Base #410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6; #510 source e973bcda93148f2fdf5df00cc94840c7969cc2bb. Main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. The repair is stacked on #410 so that every Lean module in the contribution is new relative to the PR base and main.

- Original Research run 46638653776 failed in SingleGeometricMoments at lines 45, 193, 205, 277, 292, 413. Candidate fixes at 18d4562645b29d4ba4c86459b6922a77b79a1cc1 address simplification and ordered additions without changing the theorem statements.
- SingleGeometricTransport provides candidates for bounded-cap mean and variance, exact prefix law, monotone reward comparison and directed prefix weight transport.
- SingleGeometricLedger uses the existing #500 115 cells, four row bands, deterministic angular damping, and #498 amplitude deletion charge E=up(2*hi^2/(M*(1-hi^2)^2)). Only the moment box is replaced by the #510 single geometric bounds. For a finite cap K, use min(K,r/(1-r)) and min(K^2/4,r/(1-r)^2) rounded up; r=1 is treated as deterministic. On the last band use the ratio bounds for arbitrary finite K, rejecting r=1. No independent actual lags are assumed.
- Four band modules stage 115 individual decide +kernel obligations each. LedgerCover stages the exact rational acceptance extraction, contiguous cell coverage and row-band coverage. These are proof candidates, not confirmed kernel results.

Independent Python Fraction transcription of the ledger completed with exact rational arithmetic (integer square roots, no floating-point), reproducing all four #510 elementary-cap minimum margins. Each band had 115 accepted cells; threshold 79/1000.

| M | U | Minimum margin | Cell (lower index, upper index, cutoff) |
|---|---|---|---|
|2048|2560|7952134437810532969/100000000000000000000|(3848,3856,9)|
|2560|4096|14992556103197798111/100000000000000000000|(896,1024,29)|
|4096|6144|14418610750266255253/50000000000000000000|(2432,2560,18)|
|6144|none|5133233418869920937/20000000000000000000|(2304,2432,18)|

This arithmetic confirms the feasibility of the unchanged four-band ledger, not the source theorem. Remaining: literal suffix and full moment budget transport, outward rational-to-real and Gaussian/tail soundness, #498/#500 actual characteristic function bounds, nonnegative signed Fourier integral and moderateShift/refMean seam. The existing audited source_lc_of_joint_integral (#410) supplies the final implication once curvature is proved.

Local Lean/Lake/elan/gh were unavailable and git DNS failed. The mandated local checker could not execute; the connector was used for board, commits, scope comparison and draft PR. Do not claim the CI repairs, 460 Lean decisions, or unconditional moderate theorem have passed before exact-head Research CI and proof review. Keep #454 and #446 open.
