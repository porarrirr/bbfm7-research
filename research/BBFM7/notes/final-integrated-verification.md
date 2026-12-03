# Integrated proof of BBFM7

`Swarm.Results.BBFM7.proof : BBFM.RevisedConjecture7` is closed. The
[endpoint](../../../Swarm/Contributions/Results/BBFM7.lean) supplies the finite
and small-tilt proofs to the coverage assembly, which already supplies the
moderate input.

| Input | Source revision |
| --- | --- |
| `FinalCoverageAssembly.revisedConjecture7_of_finite_small` (#578) | `f50eb267be341117f126f8bac458128370150c7b` |
| `ActualCellRateSeam.smallInteriorLC` (#560) | `74ef8fbd78511aec606596ef66a6eb678f429b42` |
| Finite replay implementation (#579) | `4c908dfe27b3fe0264e7300bd012fcbb924a405b` |
| `LazyCarry.BitReplay.Resume.finiteInteriorLC` | `FinalFiniteInterior.lean` from `finite-interior-final-extension-sources-logs.tar.gz`, SHA-256 `9d036abf38c5e6b1a65f863cabbf7ae53d5856fbfd6e912e20d2fbbfc7920b6f` |
| Shared central certificate sources | `9f11be27826263df2a8eaf4c2a4eb616b86a9c4c`, as imported by #578 |

The base was `0edeca83954928d0ad37951259ca68bd465ff6e8`. Lean v4.36.0
reports commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The pinned
Mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The dependency lock and protected sources match the base.

## Integration run

The run used one compiled import tree, with the pinned package imports,
on macOS arm64. Project artifacts were matched against Lake trace source
and artifact hashes where available. For the 45 central modules without
matching traces, the exact source bytes at the two central revisions and
the compiled bytes in their worktrees matched. The finite certificate
artifacts were taken from the previous v4.36.0 finite run, which used
macOS and Colab CPU High-RAM. The source manifest records each consumed
generated source and its digest.

Three shared modules differ between #578 and #560. The integration uses
#578's versions of `BBFM7JointCurvatureIntegral`,
`BBFM7ReferenceVariance` and `BBFM7SourceFourierTail`. The source
differences affect proofs and recursion limit settings. After rebuilding
the three modules, their public declaration types, universe parameters,
and definitions matched the #560 artifacts. The integration also rebuilt
and independently replayed the final coverage assembly, its moderate
bridge, the small-tilt margin and seam, the finite strict helper, the
closed finite input and the endpoint.

| Check | Result |
| --- | --- |
| Endpoint build with `lean -j1 -M16000 -DwarningAsError=true` | Exit 0, 2.377 s |
| Independent `leanchecker --verbose Swarm.Contributions.Results.BBFM7` | Exit 0, 6.982 s |
| Registry audit using `Swarm/Audit.lean.in` | `BBFM7: verified proof (Swarm.Results.BBFM7.proof)` |
| Endpoint axiom audit | `[propext, Classical.choice, Quot.sound]` |

The integrated run reused 654 compiled project and generated modules.
A full build and replay from an empty project cache and repository-wide
CI remain unverified. The sources, command logs and compiled overlay are
retained in this worktree. The branch is local.

## Reproduce

With the integrated repository as the working directory and the pinned
Lake packages available, rerun the integration checks using the saved
compiled imports.

```sh
bash .lake/bbfm7-final/verify-current.sh
```

For a cold build of the full proof import closure, keep the four files
in `.lake/bbfm7-final/deliverable/` together and run the following. The
driver checks the generated archive and all source digests and uses a
fresh build directory. Its `--stage-only` mode passed in this worktree.
The large finite replay modules are sized for CPU High-RAM.

```sh
BBFM7_MEMORY_MB=47500 bash .lake/bbfm7-final/deliverable/reproduce.sh
```

The individual build, replay, and audit logs are in
`.lake/bbfm7-final/logs/`. The source manifest and archive checksum
are in `.lake/bbfm7-final/deliverable/`.
