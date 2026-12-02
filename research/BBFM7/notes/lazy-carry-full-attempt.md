# Closed reduced finite replay attempt

Refs #1, #166, #392, #389. This branch is intentionally separate from the soundness and base candidate. All sixteen concrete range acceptance declarations use ordinary kernel decisions; the final source_through4095 statement has no remaining Boolean premise. This is a submitted proof attempt, not a claim of kernel acceptance. Each module imports the previous range, deliberately serializing expensive kernel reductions to reduce peak parallel memory pressure. Each range chooses its own radix and final low-prefix length (exact mass determines the width; the checker itself verifies the mass guard and actual center). Unlike #389 the literal generator advances only the changed dyadic child, using cached batch factors. The independent ranges still regenerate their own prefixes; materialized checkpoints remain a possible further improvement, not implemented or claimed here. Kernel time and memory remain unmeasured. Local Lean/Lake/gh unavailable, so mandatory verifier and audit must run in Research CI. Keep root and #166 open. The original task cutoff 8191 is larger: 2047 suffices only if the separate analytic coverage beginning at m=2048 is established.

| lo (excluded) | hi | p | N | depth |
|---|---|---|---|---|
| 0 | 128 | 512 | 1026 | 8 |
| 128 | 256 | 1024 | 2306 | 9 |
| 256 | 384 | 1536 | 3330 | 9 |
| 384 | 512 | 2048 | 5122 | 10 |
| 512 | 640 | 2560 | 6146 | 10 |
| 640 | 768 | 3072 | 7426 | 10 |
| 768 | 896 | 3584 | 8450 | 10 |
| 896 | 1024 | 4096 | 11266 | 11 |
| 1024 | 1152 | 4608 | 12290 | 11 |
| 1152 | 1280 | 5120 | 13570 | 11 |
| 1280 | 1408 | 5632 | 14594 | 11 |
| 1408 | 1536 | 6144 | 16386 | 11 |
| 1536 | 1664 | 6656 | 17410 | 11 |
| 1664 | 1792 | 7168 | 18690 | 11 |
| 1792 | 1920 | 7680 | 19714 | 11 |
| 1920 | 2047 | 8192 | 20483 | 11 |
