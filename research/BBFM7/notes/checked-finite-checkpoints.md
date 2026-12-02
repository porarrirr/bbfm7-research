# Fully checked finite-bridge checkpoints

Refs #1, #166, #179 (verified head 153b2a98a41897c387571c58f5f90ce853105cef, Research verification run 46469935292). This is a partial Lean proof candidate, not a verified finite bridge or terminal proof.

## Logical reduction and concrete certificates

* Compute the protected center with a logarithmic-depth halving recurrence, justified by center_odd and center_double. Only lower-half triples need testing; the existing source shape/symmetry theorem proves the upper half and zero tail. The local exactness flag is justified independently for each triple; it need not scan the whole row. The same proved depth bound and directed comparison as #179 are retained.
* A chunk computes both its acceptance Boolean and next state. The soundness theorem is for any positive layer count, with an explicit no-top-carry capacity condition, so small chunks need not start with 14 layers. All layers remain related to the actual protected source polynomials.
* Each checkpoint is a literal serialization of every mantissa, exponent and depth. The next-state serialization must equal the entire submitted checkpoint, not a hash or externally trusted proposition. The decoder is a left inverse of the encoder. Therefore the accepted transition establishes the next representation invariant and all new source coefficient inequalities. A previous accepted chunk is used through its theorem, rather than evaluating the complete earlier history to build the next chunk.
* Eight closed candidate acceptances, each using ordinary decide, cover m=1..31 with six layers and give source_through63 for every 6 <= n <= 63. They require pinned CI acceptance before they are called kernel results. The endpoint has no Boolean premise.

Independent exact BigInt diagnostic: generated all checkpoint values from the rounded mask/carry recurrence; compared 24,954 entries (all six layers, all 31 rows) against a separately expanded exact polynomial recurrence using multiplication by (1+X)^j and composition with X^2. Every entry satisfied both one-sided depth bounds and exponent-zero exactness. All 2,059 lower-half triples for 3 <= m <= 31 passed both the directed comparison and the independent exact inequality; 938 had three zero exponents. This is diagnostic evidence, not Lean certification. Degree of the final source row is 258.

## Remaining obstacle

The full finite bridge through m=8191 is **not** established. The sample uses six layers, and the general capacity hypothesis permits fourteen layers for the target. The certificate generator must produce larger batches, and the kernel's time/memory must be measured. Literal lists are a deliberately simple first representation, not a scalability claim. If checkpoint size or reduction is prohibitive, split row data into compact fixed-radix blocks with a proved decoder and avoid recomputing large prefixes. Full-row transitions still cost O(degree); symmetry reduces the comparator count but does not halve storage. Independent chunk checks avoid repeating the complete prefix, but do not remove the underlying finite work.

Local lean, lake and gh were unavailable; direct git ls-remote failed DNS. Required local check_research.py could not be executed. The repository CI must elaborate and audit these new files. Do not close #166 or #1.