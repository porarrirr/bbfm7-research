# Bounded log-concavity certificates

Issue #3, parent #1. Reuse existing `BinaryCertificate.Bases.numeratorNNN` and `BinaryResearch.centralBase098_source`, whose packed evaluations identify the original numerator. A finite check of triples indexed by `Fin p.length` suffices; outside the list the right factor is zero. The proposed theorem `Swarm.BBFM7.PackedLC.through99` covers all k≥1 for 6≤n≤99, including odd n via `numB_even_part`.

Status: unverified Lean candidate. This environment lacks `lean`, `lake`, `elan`, `gh`, and cannot resolve github.com for git clone. GitHub API used for claim/branch/commit instead. Next command in a checkout: `python3 scripts/check_research.py --base origin/main`. Inspect CI diagnostics before treating any theorem as certified. Even n≥100 remains unproved; extending the certificate range alone does not establish the conjecture.
