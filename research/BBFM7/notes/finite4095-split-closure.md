# Finite bridge: exact split-composition CI repair

Refs #166, #294, #377, #389, #392, #394, root #1.
Claim 7312937327. This is a repair of the full reduced-range proof attempt, not a completed finite proof.

- Pinned #394 head: e1d2751dc32df7273699de9b43c04a2ed443d453.
- Research run 46637667610, job 142608343266: the only reported error in BBFM7LazyCarrySplit.lean is the residual goal `(true && true) = true` after rewriting the two adjacent range decisions in `join_range_checked`. The additional `rfl` closes that definitional equality. This is a source repair; its new CI result must still be checked.
- All 16 initial eight-row decisions in BBFM7LazyCarrySplit128.lean, all 15 later interval acceptances, and the original full endpoint in BBFM7LazyCarryFull.lean are unchanged.
- The source recurrence and soundness path are unchanged: batched_step, update_rep, Stream.step_rep, fastCheck_sound, rangeCertificate_sound. The prior CI run 46635499164 built these declarations; it stopped at the original unsplit accept128.
- The final source theorem uses BinaryCertificate.numB_reduce_half to reduce every n in 6..4095 to even index 2*(n/2), m in 3..2047. It has no extra acceptance premise, provided all imported closed decisions pass.
- The alternative #392 compact-checkpoint run 46638095485 (job 142609805800) now has a genuine kernel memory failure at BBFM7CompactPackedState64.lean:26:2. Do not infer that #394's later independent ranges are feasible solely from exact external computation.

Local pinned Lean, Lake, elan and gh are absent; direct git DNS failed, so mandatory local verification cannot be executed here. Main-relative scope is additions only. No protected source or verification-policy changes. No extra external computation or claims of new verified coverage.

Next: inspect exact-head Research build of BBFM7LazyCarrySplit, then splitAccept8 through splitAccept128, then all later acceptances and the complete source_through4095 kernel replay and audit. If resource failure occurs, isolate the exact subdecision before further splitting. Keep #166 and #1 open; the original Issue #166 cutoff m<=8191 is distinct from the reduced target m<=2047.
