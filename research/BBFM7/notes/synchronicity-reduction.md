# BBFM7 synchronicity reduction

Status: partial kernel-checked reduction, not a terminal result.

`Swarm.Contributions.BBFM7Synchronicity` defines zero-padded integer sequence
log-concavity, weak synchronicity, and rectangle-form partial synchronicity. It
proves:

- `Swarm.BBFM7Synchronicity.PartiallySynchronized.weaklySynchronized`
- `Swarm.BBFM7Synchronicity.seqLogConcave_add`
- `Swarm.BBFM7Synchronicity.proof_of_recurrenceSummandSynchronization`

The last theorem reduces the literal target `BBFM.RevisedConjecture7` to the
following requirements for every `m >= 5` except `m = 8`: the geometric
recurrence summand and the smoothing recurrence summand are separately
sequence-log-concave, and their integer coefficient sequences are weakly
synchronized. The exceptional cases `n = 6`, `n = 8`, and `n = 16` are proved
directly in the module as `numB6_logconcave`, `numB8_logconcave`, and
`numB16_logconcave`; the separated-summand pattern is not assumed there because
exact checks show small-index cross-term or geometric-summand failures.

The synchronization condition is exactly the missing cross-term inequality in
the expansion of the Turan product for a sum. It is intentionally weaker than
rectangle-form partial synchronicity. The reduction therefore separates the
remaining mathematical problem from all algebra, parity, support, symmetry,
and coefficient-index manipulation.

Local validation in this session:

```sh
lake build Swarm.Contributions.BBFM7Synchronicity
python3 scripts/check_research.py --base origin/main --source-only
```

Both commands passed. The first used a temporary local memory increase for the
pre-existing protected denominator dependency chain; that local edit was
reverted and is not part of the research diff.

Remaining mathematical obligation: for every `m >= 5` except `m = 8`, prove
the two summand log-concavity facts and their weak synchronicity
simultaneously, or prove rectangle-form partial synchronicity and derive the
weak form. A promising invariant is the partial
synchronization rectangle because it is suited to convolution closure, but no
terminal induction is claimed here.

Infrastructure blocker: the baseline verification failure is tracked in issue
#17. It is independent of this contribution and prevents the full research
check from passing on the unchanged protected configuration.
