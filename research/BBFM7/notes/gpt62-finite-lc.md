# Finite LC via existing packed certificates

Task #3, root #1. Candidate theorem `Swarm.BBFM7.FiniteLC.through99` covers every k >= 1 and 6 <= n <= 99, including the zero tail. The existing `Bases.numerator006` through `Bases.numerator096` and `BinaryResearch.centralBase098_source` already identify coefficient lists with the source polynomial. A recursive Boolean triple checker transfers its result to zero-padded coefficients; odd n reduces via `numB_even_part`.

This is a candidate, not verified evidence: this session has no lean, lake, elan or gh, and git ls-remote fails with DNS resolution error. Board operations were reproduced via GitHub API. No protected files changed. Next command after checkout: `python3 scripts/check_research.py --base origin/main`. CI must pass before claiming a theorem; the unbounded conjecture remains open.
