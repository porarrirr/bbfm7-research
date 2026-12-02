# Nonlocal power-concavity and exact dyadic defect identity

Refs #69, #55, #1. Independent of PR #64. Mathematical derivation and
Lean candidate; local kernel verification is not available in this session.

Write `d_i = f(i+1)-f(i)` and
`D_p(i,j) = p*(f(i+1)*f(j)-f(i)*f(j+1))-(j-i)*d_i*d_j`.
The adjacent case D_p(i,i+1)>=0 is precisely PowerConcaveAt p at i+1.
For all integer indices (including signed sequences) we have the identity

    d_t D_p(i,j) = d_j D_p(i,t) + d_i D_p(t,j).

Consequently, if f is nonnegative, has globally descending ratios in
cross-product form, and satisfies all adjacent PC inequalities, then
D_p(i,j)>=0 for i<=j and p>=0. If the endpoint differences have opposite
signs or one is zero, both terms in the defect are nonnegative. If both
are positive, descending ratios force all intermediate differences to be
strictly positive: once f(t)>0, nonincrease at t contradicts strict
increase at j by the ordered cross-product inequality. Use the identity
and induction on j-i. If both are negative, reflect the sequence.

## Exact minimal dyadic refinement

Take h=k-1 and use the zero-extended integer binomial coefficients of
order p>=0:

    u_i = choose(p,h-2i), v_i = choose(p,h-2i-1),
    U = sum_i u_i f_i, V = sum_i v_i f_i,
    U' = sum_i u_i f_(i+1), V' = sum_i v_i f_(i+1).

The coefficients of (1+X)^(p+1) f(X^2) at h,h+1,h+2 are respectively

    A = U+V, B = U+V', C = U'+V'.

Set T_U=sum_i i*u_i*d_i and T_V=sum_i i*v_i*d_i. The adjacent
binomial identity r*choose(p,r)=(p-r+1)*choose(p,r-1)
works for all integer r with zero extension. In particular

    2i(u_i+v_i) = h*u_i-(p-h+1)*v_i
    2i(u_i+v_(i-1)) = (h+1)*v_(i-1)-(p-h)*u_i.

Apply these pointwise identities to f_i and f_(i+1) and reindex the
shifted v terms. This gives exactly

    2T_U = h*U'+(p-h)*U-p*V'
    2T_V = (h-1)*V'-p*U+(p-h+1)*V.

The key identity (no sign or symmetry premise) is

    (p+1)B^2 - B(A+C) - (p-1)AC
      = sum_(i,j) (v_i*u_j-u_i*v_j)*D_p(i,j)
      = 2 sum_(i<j) (v_i*u_j-u_i*v_j)*D_p(i,j).

To check it, the double sum expands to

    2p*(V'*U - V*U') - 2*((V'-V)*T_U - T_V*(U'-U)).

Substitution of the two first-moment identities and polynomial
expansion yield the asserted equality. Binomial minors are nonnegative
when i<=j: for x=h-2i>=y=h-2j with the relevant coefficients nonzero,
multiply the minor by (p-x+1)(p-y+1)>0. The resulting expression is
(p+1)(x-y)*choose(p,x)*choose(p,y)>=0. Outside the nonzero interval,
the sign follows directly from zero extension.

Thus nonnegative input f with cross-ratio inequalities and PC(p) is
sent to PC(p) by the minimal dyadic mask (1+X)^(p+1), with no global
symmetry or monotone-envelope premise. The signed identity is also
available, but the sign argument does not extend automatically.

## Evidence and remaining BBFM7 obstruction

The exact quadratic identity was independently checked by integer
coefficient comparison for mask parameters p=1..100 and both output
parities, including zero boundaries. This is a check of the derivation,
not a substitute for the general proof.

For an antisymmetric first-difference sequence g_i=f_i-f_(D-i),
the above quadratic identity remains valid. However D_p(i,j) can be
negative when i and j straddle the reflection center. For example
g_0=1,g_1=-1 and all other entries zero has D_3(-1,1)=-5.
The signed case therefore requires grouping minors across reflection,
rather than treating each pair separately. Generic signed subtraction
does not preserve PC. One potential approach is to express the reflected
quadratic form in nonlocal defects of f alone, including zero-support
boundary defects. This remains open.

Lean candidate modules:
- BBFM7NonlocalPC: defect_trans, nonlocal_nonneg;
- BBFM7DyadicDefect: nonlocal_sum_formula, dyadic_defect_from_moments;
- BBFM7BinomialDyadicPC: binomial_moments, mask_wedge_nonneg,
  binomial_refined_split, binomial_refined_pc.

This is not the terminal theorem. No protected files are changed. Local
Lean/lake/gh are unavailable and direct git access fails DNS. The
repository Research verification and peer review are required.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3247 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
