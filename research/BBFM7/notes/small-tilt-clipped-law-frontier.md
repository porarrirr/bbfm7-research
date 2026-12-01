# Small-tilt clipped-law frontier repair

Refs #314, #440, #494, #504, #505, #509; root #1. Claim 7312546279.
Base candidate: #509 exact head f5dabc1c8f92483459f330fdea595c40611d9e51, main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

## Reproducible frontier

Research run 46638459055/job 142611056281 was cancelled, but its log identifies three errors in BBFM7ClippedGeometricLaw:
* L84: unused hr1 under warningAsError;
* L118: failed rewrite of clippedMean;
* L127: failed rewrite of clippedSecond.

The clipped moment definitions use tail sums M(K+1)=M(K)+r^(K+1), T(K+1)=T(K)+(2K+1)r^(K+1).
The exact recursion of the clipped law also gives M(K+1)=r(1+M(K)) and T(K+1)=r(1+2M(K)+T(K)).
Prove the latter identities by induction with explicit one-step definitional equalities and ring normalization, rather than unqualified repeated recursive rewrites. The identities hold for every real r and natural K. No assumption is added and the law is not changed. The unused binder is renamed, not removed. Two unused proof parameters of max3_nonneg and max4_nonneg in the downstream actual-rate module are likewise renamed.

## Replay obstacle and scope

#509 built DirectedReplayBand2 in 1101 s before the 45-minute job limit; #504 run 46637657805/job 142608456534 built Bands 2 and 1 in 981 s and 946 s before cancellation. These are successful build messages for individual modules, not a completed independent kernel replay or a full Research success. Four bands plus dependencies and leanchecker cannot be presumed to fit the existing timeout. Preserve the 512 cells, literal margin function, strict 9/500 threshold, every soundness theorem and the existing shift-four seam. #505 is diagnostic evidence only. #494 run 46632787101 succeeded and is reused verbatim.

No local lean/lake/elan/gh; direct git ls-remote failed due to DNS. The local verifier and independent replay were not run. This is a static repair of the known first proof frontier, not a verified finite-region endpoint. Do not close #314 or #1. Next: inspect exact-head CI, continue downstream analytic errors, and address replay runtime using proof-producing evaluation or independently kernel-checkable exact subcertificates, without changing acceptance or weakening verification. Require all_cells_accepted, hlow_margin_small_tilt, actual_small_tilt_log_concavity and actual_shift4_small_tilt_lc to pass the full audit.
