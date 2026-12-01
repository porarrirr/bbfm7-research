# Repair of literal omitted-high dyadic phase bounds

Task #247, root #1. Independent recheck and replacement of failed draft #248 at 7225cfa08ab26df00428e29cc8fbddb61f05564b, not a new competing mathematical route. Main base 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. Previous mathematical derivation: [original note](https://github.com/porarrirr/bbfm7-research/blob/7225cfa08ab26df00428e29cc8fbddb61f05564b/research/BBFM7/notes/omitted-high-dyadic-budget.md). Actual target: [#160 section 2](https://github.com/porarrirr/bbfm7-research/blob/c42ddc1327f7d1fbf83b30ad453d6a07838ec00a/research/BBFM7/notes/modulus-reweighted-phase-48.md).

## Independent audit

The source phase formula uses the logarithm of the squared one-bit modulus, and the two-stride group has half the corresponding logarithm. At omitted relative level j >= 7, t = u * 2^j >= 64, z = exp(-t), n = floor(N/t), and x = beta*t with 0 <= N <= 512, 0 <= beta <= 8. Thus n <= 8, n*x <= 4096, and n vanishes from j >= 11 onward. The lower real-part bound 1+z*cos(x) >= 1-z >= 1/2 is valid at all frequencies, so no phase branch assumption is needed. From |atan(y)| <= |y|, we get |g| <= 2z, |alpha| <= z*(x+2), |b| <= 6z. For a = 4*p*(1-p)*sin(x/2)^2, 0 <= a <= 4z <= 1/2, hence -2a <= log(1-a) <= 0. The same argument with z^2 controls the two-stride log. With 0 <= lag <= n, the absolute group sums per level are bounded by 8224z, 48z and 64z, respectively. Since exp(1) >= 2, all three sums over the at most four occupied levels are <= 32896/2^64 < 10^-12, exactly by integer cross multiplication. These match the actual omitted high terms in #160; no earlier-row shape, phase clipping, numerical interval premise or infinite-tail approximation is used.

## Exact CI repair

[Failed Research run 46545358096](https://github.com/porarrirr/bbfm7-research/actions/runs/46545358096) reports two errors in the candidate module and no other errors in that module:
- Line 145: the local abbreviation a = 4*(p*(1-p))*sin^2 differs from the left-associated expression in logOne. Replace the invalid definitional change with an explicit ring identity and rewrite. This is an equality of real expressions, not a changed hypothesis.
- Line 170: eliminate the unnecessary simpa by simplifying with the proved exp_nat_eq 64 equality.

The theorem statement Swarm.BBFM7.OmittedHigh.literal_omitted_high_budget is unchanged. This replacement branch adds the corrected module relative to main and this note only. It must not be integrated together with the superseded #248 file. Source-token check against main's forbidden-token expression passed. Local Lean/Lake/gh are unavailable and git DNS fails; the mandated local check_research.py cannot be run here, so actual pinned Research verification on this replacement head is required before treating the omitted-high condition as kernel-proved. No terminal claim; remaining continuous interval replay, actual phase assembly, central region, finite rows and endpoint assembly remain separate.
