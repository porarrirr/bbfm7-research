# Full finite linear-guard computation and closed range proof attempt

Refs #1, #166, #377, #387, #389; claim 7301563009.
See finite-linear-guard.md for the exact GMP reproducer and mathematical
guard proof. The complete new external run (same code as the m=512
benchmark, invocation ./half_stream 2047) exited 0:

```text
m=512 p=34 c=5120 tests=1053947 guard_attempts=37024 accepted_blocks=20697 fallback=0 maxBlock=256 independent_matches=100608 seconds=1.87502
m=1024 p=66 c=11264 tests=4730363 guard_attempts=106390 accepted_blocks=62688 fallback=0 maxBlock=256 independent_matches=100608 seconds=20.7501
m=1280 p=82 c=13568 tests=7845755 guard_attempts=150621 accepted_blocks=90952 fallback=0 maxBlock=256 independent_matches=100608 seconds=49.4708
m=1536 p=98 c=16384 tests=11551483 guard_attempts=199226 accepted_blocks=122556 fallback=0 maxBlock=256 independent_matches=100608 seconds=86.8436
m=1792 p=114 c=18688 tests=15977595 guard_attempts=252591 accepted_blocks=157947 fallback=0 maxBlock=256 independent_matches=100608 seconds=133.983
m=2047 p=130 c=20481 tests=20972539 guard_attempts=309766 accepted_blocks=196354 fallback=0 maxBlock=256 independent_matches=100608 seconds=187.815
exit=0
```

All 20,972,539 lower-half inequalities through m=2047 passed, with no
singleton fallback and 100,608 independent exact coefficient matches.
Including rejected parent blocks there are 309,766 guard tests (98.523%
fewer test calls than scalar Turan tests). This is an external test-count
reduction, not a Lean speedup; the external whole run is slower than
#377's scalar 48-bit mantissa version. The purpose is removing per-triple
kernel reductions by a mathematically sound sufficient condition.
It adds no new external range beyond #160/#377.

The 16 independent closed Lean range declarations cover 0<m<=2047:
(0,128], (128,256], ..., (1792,1920], (1920,2047].
The proof filters m>=3; each actual range uses ordinary decide +kernel
and source-generated initial states, not external checkpoints.
The aggregate proof explicitly splits arbitrary m by these thresholds;
source_through4095 reduces odd rows and covers every k>=1. It has no
Boolean certificate argument in its statement. This is a full proof
attempt only: neither the new soundness modules nor the closed range
decisions were verified locally. Exact-head Research CI is required,
including kernel replay and axiom audit. The full attempt may exceed
resource budgets; #387 isolates the first 128 rows and the soundness
modules for diagnosis. No claim of a completed finite theorem.
#166's original m<=8191 criterion is not superseded until the
row-2048 analytic coverage is independently established.
