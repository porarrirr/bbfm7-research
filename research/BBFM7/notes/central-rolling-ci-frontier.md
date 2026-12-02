# Repair the observed central rolling replay CI frontier

Refs #1, #178, #367, #477, #486, #492. Claim 7312932999.
Base: verified #367 head 0dfa7fcbfb1597a0c2a3fc692af1e21d9163e287
(Research run 46607230480). Successor of #486 head
a5d075396bc4129561afd95a681fe1204b990d68. Main at inspection:
076a1cd75734ec8b7b2f9411fd373035d2ce6d27.

## Exact failing frontier

Research run 46625888247, job 142567374241, failed compiling
BBFM7CommonScaleCarry.lean. The only required target reported as failed was
that module. At line 109 the residual scalar embedding goal was
`(C 2 = 2 ∨ z = 0) ∨ 1 + z = 0`. Instead of relying on simplification of
a product, establish the ring-hom identity C(2)=2 explicitly using map_add
at 1+1 and map_one. At line 130 the unnecessarySeqFocus warning was fatal;
use sequential field_simp and ring. Neither change alters any statement,
numeric checker, witness or guard.

The original #486 candidates for rollingFull_true and fullReplay_true
are retained, including all 32 kernel-decision block modules and the
exact schedule_eq obligation. The existing verified #367 theorem
actual_numB_central_lc_concrete is specialized to fullReplay_true in
CentralRollingKernel.actual_numB_central_lc, giving the strict original
numB inequality for every m >= 512 and every k in the stated central band,
without a Boolean-acceptance premise. This is a candidate, not a verified
theorem until the complete replay and audit pass.

## Independent source/schedule diagnostic

Read all 16 actual CentralWitness modules and 32 RollingKernelBlock modules
at the pinned #486 head. Counted 256 coarse rows, 6469 witnesses, 213477
mode entries, and 1270 distinct tilt definitions with 1270 closed
groupCheck proof candidates. Groups 2445..3282 contain 1842 tasks;
groups 3283..4096 contain 4627 tasks. No duplicate task within either
16-block half; both the additive and xor fingerprints of (M, witness index,
tilt numerator) match the original witness data across all halves.
This is a diagnostic only (not a collision-free proof). The exact Lean
schedule_eq proof remains required. No numeric group replay was executed
in this repair session.

Reproduce the fingerprint using the following integer function, then take
the sum modulo 2^127 and xor over each sequence of triples:

```python
mask=(1<<127)-1
def fingerprint(M,j,n):
    t=M*10000000+j*10000+n
    t=((t+0x9e3779b97f4a7c15)*0xbf58476d1ce4e5b9)&mask
    t=((t^(t>>31))*0x94d049bb133111eb)&mask
    return t^(t>>27)
```

Both sources give sum 0x564bbc355ae7e542cb90133c3b0e2ac1 and
xor 0x7a8a02e06963dae49127336635a11835.

## Alternatives and verification boundary

#477 Research run 46624079346 failed in CentralAdaptiveCurvature (ambiguous
second_add, deterministic timeouts). #492 run 46631037540 failed in
DyadicRetilt (deprecated rewrites and a casted power rewrite). Both are
unverified alternatives; this branch deliberately retains the original
213477-guard full replay, rather than changing the acceptance target.

No existing main or #367-base Lean files changed. The connector comparison
against main reported 89 added paths, no modified paths before this note.
Local Lean/Lake/gh absent and direct git DNS failed, so mandatory local
check_research.py could not run. Exact-head Research CI must compile all
groups, prove schedule_eq and audit the endpoint. Do not merge or close
#178/#1 before verification and independent review.
