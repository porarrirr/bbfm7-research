# Exact forward checkpoint pilot for the first failing range

Refs #1, #166, #294, #377, #389, #392, #394, #528, #533. Claim 7313820668.

## Verified starting point and failure

Pinned #533 head e09c7ae5d3aa5fc6359b64c4bf266bd1353d9000, Research run 46659006687, job 142683121527. The exact-tree equivalence, split composition, 16 closed prefix checks and source_through257 built; the latter printed only propext, Classical.choice, Quot.sound. The workflow failed at BBFM7LazyCarryRange256.lean:12:2 with kernel excessive memory consumption; full leanchecker and audit were not reached. #528 failed in the interpreter in Split128 (run 46658663890). Do not redo the successful join proof.

## Candidate

The pilot isolates the first failing range with exactly p=1024, N=2306, d=9. It imports unchanged #533 built modules but not its failing and untested later range modules. A separate ordinary kernel decision checks each complete pair of destination states and the accumulated exact checker result. The generic projection and append theorems turn each result into the same original rangeCertificate statement. Each prefix theorem is a proof composition from its predecessor, not a new closed computation from row zero.

For prefix rows 1..128, eight 16-row transitions are checked without repeating the already built row tests. For rows 129..256, sixteen 8-row transitions check both complete states and every original exact row guard. The root is a direct numeral. Child words are reconstructed from the much smaller unweighted child core, using bit-slice dilation (no large-power division in the decoder), bounded modular squaring and the original fixed factor. For q=0 or q=1 there is no child core decoding. No decoder correctness or external certificate acceptance is assumed: the full Stream equality, including every word and fixed factor, must actually be proved by the kernel. Mass is also a complete checked state, not an assumed bound.

The proposed endpoint is LiteralCheckpoint.accept256 : rangeCertificate 128 256 1024 2306 9 = true, and Swarm.BBFM7.LazyCarry.source_through513 with the original coefficient inequality and no acceptance premise.

## Exact external generation and evidence

Let p=1024, C=2^(p*2306). The generator implements the CI-built lazy carry transition with integer shifts and truncation modulo C. For each r, F_r = product over j=0..r of (1+2^(p*2^j))^(2^(r+1-j)) modulo C. The mass factors use base 1. Start with all words and root equal to one. At old row m, update cache entry r,q: if q odd first recursively update r+1,floor(q/2); pre=F_r*word modulo C; if q even retain pre, otherwise multiply pre by the jump (shift-add at stride 2^(r+1)) and add the updated child. Then update root by its jump and the new entry zero. A jump applies shifts for j=0..v2(q+1) inclusive. For the sparse checkpoint of entry r at q=floor(m/2^r), compute the independent protected recurrence at radix 2^(4*floor(q/2)), truncated to ceil(2306/2^(r+1)) digits. Dilation to the target stride p*2^(r+1), multiplication by F_r^q and reduction modulo C were compared exactly with the actual cached word at all 24 checkpoint boundaries.

The external BigInt generator additionally checked every lower-half adjacent coefficient triple of rows 129..256 (181568 comparisons: 76256 for 129..192 and 105312 for 193..256), the exact mass bound and the center plus two digit halo bound. No failures. This does not enlarge the external coverage of #377, and is not a kernel proof.

A separate direct literal-size diagnostic for the same p,N,d found 45872609 hexadecimal characters for direct root and changed cache words at 16-row boundaries through 256 (plus 1508358 fixed-factor characters). The new 24 generated modules total 13904723 characters, including proofs and data, despite a finer 8-row schedule for the latter half. The 16 checked subranges of 129..256 would require 3136 root advances if each regenerated its prefix; the forward candidate uses 256 root advances including its initial preparation (91.84% fewer root advances). These are counts of mathematical transitions, not kernel timing or RSS measurements. Reconstruction and large integer products still cost time and memory. At the full 2047 cutoff exact fixed-radix literal checkpoints are likely too large; a scalable rounded/bit-parallel or radix-transfer design may still be necessary.

## Remaining verification and scope

This is an isolated draft proof attempt, not a claim of new Lean-accepted coverage. No local pinned Lean, Lake, elan or gh; git ls-remote failed DNS. Mandatory local check_research.py and audit could not be run. Research CI must check the generic projection lemmas, each complete run equality and the final endpoint, then leanchecker and the audit. No protected settings are changed. Do not merge before exact-head CI and peer review. Do not close #166 or #1. The remaining m=257..2047 and original #166 cutoff m=8191 are not solved by this pilot.
