# Arbitrary-depth two-scale source Fourier tail

Root #1, task #200, extending the mathematical small-angle estimate in #206.
Base #180 head 8175ea5d40258c4d2b2cabbd59107e4a5aa71bf8 (Research CI
successful when inspected). #206 head e8c4d80 had failed Research CI,
so this module does not import it. Distinct from signed inversion #208
and adaptive phase bounds #210/#211. Lean candidate, not a verified theorem.

## Result

Write F for the actual source numB(2m), positive core C_m, or
(1+X)C_m, identified by the literal path expansion and root deletion.
For every positive integer m, real 0 < theta <= 1/4,
0 <= lambda <= theta/8 and m theta >= 128,

    |F(exp(-lambda+i theta))|
       <= (4/3) exp(-3 m theta/20) F(exp(-lambda)).

There is no previously-row LC/PC premise, independent-lag premise,
selected-scale hypothesis, or finite numerical test in the result.
The prefactor improves #206's 2 and #160's 4. It applies for beta>=32
and N>=4, or beta>=8 and N>=48, with theta=lambda beta<=1/4.
The factor is 2/3 of the #206 bound and 1/3 of the #160 bound.

## Proof, independent of selection by a logarithm

At a nonroot scale w let x=theta w, u=lambda w. If x<=1,
then 0<=u<=1/8 and 0<=2u<=1/4. Both y=exp(-u), exp(-2u)
belong to [3/4,1] by 1+s<=exp(s); throughout this interval

    (6/25)(1+y)^2 <= y.

In fact y-(6/25)(1+y)^2 equals
(6/25)(y-3/4)(1-y)+y/10-3/50. Using sin(t)>=t-t^3/6
on [0,1] and 1-cos(2t)=2 sin(t)^2 gives

    1-cos(x)   >= (5/12)x^2,
    1-cos(2x)  >= (5/6)x^2.

The exact identity

    |1+y exp(i x)|^2 = (1+y)^2 - 2y(1-cos x)

and 1-b<=exp(-b) give, with G=exp(-x^2/5),

    |1+t^w|^2       <= G (1+z^w)^2,
    |1+t^(2w)|      <= G (1+z^(2w)),
    t=exp(-lambda+i theta), z=exp(-lambda).

Hence every one of the m_w groups at that scale, whether retained
unit-pair or doubled-stride, pays G. All other factors have modulus
at most the real evaluation, and all real summands are nonnegative.
Uniform suffix envelopes therefore lift through arbitrary preceding
layers by triangle inequality, termwise multiplication and summation.
The root may delete zero, one or two unit factors without changing
any of these selected nonroot groups.

For the rigorous arbitrary-depth selection, track a current capacity
c and scale w with m < (c+1)w and c < 2^d, where d is the remaining
depth. At the root suffix c=floor(m/2), w=2, x<=1/2. If x<=1/4,
descend once to c'=floor(c/2), w'=2w, d'=d-1. The two invariants
persist because c+1<=2(c'+1) and c'<2^(d-1).
At d=0 or d=1 while x<=1/2, the capacity and floor inequalities
would force m theta<1, contradicting m theta>=128. Therefore the
induction reaches a first x in (1/4,1/2] with at least two real
layers left. Both x and 2x are <=1, so both group bounds apply.

At those two layers,

    c x^2 + c' (2x)^2
      >= (m theta - x)x + (m theta - 2x)2x
       = 3m theta x - 5x^2
      >= (3/4)m theta - 5/4.

This gives a common envelope exp(1/4-3m theta/20) for the
literal selected suffix and then for the entire root family.
Finally exp(1/4)<=4/3 follows by exp(-1/4)>=3/4 and inversion.

The Lean candidate contains the direct induction
`suffix_small_angle`, the quantitative `two_scale_scalar`,
and literal endpoints `source_small_angle`, `core_small_angle`,
`once_core_small_angle`. In particular this is not merely a
conditional two-layer estimate with the required dyadic scale
left as an assumption. The base is the verified literal paths
rather than an earlier-row curvature estimate.

## Verification boundary

No terminal proof or refutation. The local environment has no
lean/lake/gh or DNS access to GitHub; the board and GitHub connector
are used for the claim, branch and draft PR. The mandatory
`python3 scripts/check_research.py --base origin/main` could not
be run locally. The new Lean code is an uncompiled candidate and
needs CI plus independent review. The mathematical inequality
above is separate from that formalization claim.

The next required step for the Fourier route is the kernel-checked
signed integral / tail payment and interval certificates. Those
are separate work (see #208 and #210/#211); this contribution does
not claim them, or the finite Boolean replay equality from #179.
Keep #200 and root #1 open until the literal endpoint is verified.
