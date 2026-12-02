# Concrete finite kernel replay attempt

Stacked on #372. The initial generated all-row attempt covered 6469 witnesses,
1270 nonempty tilt groups, and 213477 prefix comparisons in 32 modules. Local
repair showed that the homogeneous-mass evaluator exceeds the per-file kernel
memory limit even for large individual groups. Splitting the row-256 pilot into
31 independent kernel decisions made each module compile, but the repository's
single-process `leanchecker` recheck accumulated about 29 GiB before it had to
be stopped on the 32 GiB worker. A further singleton-group experiment still
exceeded about 28 GiB in the same whole-repository recheck and was stopped to
avoid exhausting the worker.

The merged module therefore keeps only the executable packed engine, exact
finite pilot metadata, and the scheduling/soundness bridge. The verified kernel
facts are that the singleton pilot task is exactly `(256,0)` and that the group
label equals the actual witness numerator. No packed acceptance bit is asserted.

This is diagnostic partial infrastructure only. It does not prove `packedFull`,
`fullReplay`, `ReplaySound`, or even one `groupCheck` acceptance. The remaining
rows require a memory-efficient validated evaluator or compositional kernel
certificates. No protected source edits.
