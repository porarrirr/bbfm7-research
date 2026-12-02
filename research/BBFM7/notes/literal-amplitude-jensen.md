# Literal path amplitude Jensen bound (#260)

This is a candidate formalization of the amplitude step in #160, §3, stacked on #180 at 8175ea5d40258c4d2b2cabbd59107e4a5aa71bf8. It is not a proof of BBFM7 and does not claim the numerical interval replay or any preceding-row LC assumption.

For the finite constrained paths let $j_i$ be the retained count, $m_i=\lfloor m/2^i\rfloor$, $l_i=m_i-j_i$, and $w_i=2^iw$. The root has $lo\le j_0\le a$, each continuation has $0\le j_{i+1}\le\lfloor j_i/2\rfloor$. Take positive local real factors $A_i,B_i$ and complex-path modulus factors $C_i,D_i$, with $r_i=B_i/A_i^2$, $R_i=D_i/C_i^2$, $e_i=\log(R_i/r_i)$. The real path weight after extracting its all-level baseline is $\prod_i r_i^{l_i}$. For deletion of $q\le 2lo$ factors at the root, both baselines use exponent $2m-q$ there. The retained path law is unchanged by this common baseline.

Define $M=\sum_p\prod_i r_i^{l_i}$, $L=\sum_p(\prod_i r_i^{l_i})\sum_i l_i e_i$, and $T=\sum_p\prod_i R_i^{l_i}$. Then $M>0$ and, for every real $u$, the finite tangent inequality

$$
(1-u)M+L\le e^{-u}T
$$

follows by $1+x\le e^x$ on each path. The Lean candidate proves this directly by induction on the actual path recursion, shifting $u$ by $l_i e_i$ before recursing; no independence or limiting measure is needed. With $u=L/M$, it gives $e^{L/M}\le T/M$. The deterministic upper bound is $T/M\le\exp(\sum_i m_i\max(0,e_i))$. Multiplying both by the positive baseline ratio gives bounds for the actual modulus partition divided by the actual real partition. This is not a lower bound for the norm of a complex sum: cancellation is treated separately by the phase inequality.

With $A_i=1+|t|^{w_i}, B_i=1+|t|^{2w_i}, C_i=|1+t^{w_i}|, D_i=|1+t^{2w_i}|$, positivity is automatic for $|t|<1$, including $w=0$. The all-path normalizer is the protected numB evaluation when depth is sufficient; the deleted-root normalizer is the exact rootCore evaluation. The source module also provides monotonicity of the signed log moment, useful when replacing local charges by interval lower endpoints.

## Verification status

- Exact rational diagnostic, independently enumerating all constrained paths for three rational tilts $t=-z$, $m=1..12$, all root cutoffs and valid $lo\in\{0,1\},q\le2lo$: 972 root/tilt cases, 16278 enumerated paths, all exact mass factorizations, deterministic upper bounds and rational additive moment identities passed. This is a diagnostic of identities, not a Lean certificate or a transcendental inequality check.
- Kernel repair verification passed locally: `python3 scripts/check_research.py --base origin/main` completed successfully (3244 jobs; `leanchecker` replayed all contributions and the audit reported no added axioms). This verifies the finite path Jensen/amplitude component, but not the remaining numerical continuous-cell replay.
- Remaining work: replace the exact signed log-moment expectation with certified numerical lower bounds using the literal conditional lag tail / mean bounds and #231's interval enclosures; combine with the phase step and replay the continuous boxes. The finite and central certificate replay remain separate barriers. In particular, the exact moment recursion alone is not an assertion that all the numerical amplitude bounds of #160 hold.
