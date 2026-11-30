# Central coarse-prefix fixed-point arithmetic soundness

Root #1; task #177; original central certificate #162 at head
c7a346bbd7b284d83f864ba81e6546bd1a46ab24. Independent audit of
the exact directed arithmetic, not a replacement for its source
path law or for the finite envelope replay. #176 and #179 address
different layers.

## Improvement

Write delta=2^-61. A positive leading-62-bit normalization loses
less than delta times its input; a zero or left-shift branch is exact.
If x'<=x and y'<=y are nonnegative approximations losing at most
e*x and f*y, then

    xy-x'y' = (x-x')y+x'(y-y') <= (e+f)xy.

Successive downward roundings also add their error budgets.
Starting at the exact power 1, the jth rational tilted power therefore
loses at most j*delta. Truncating the coefficient once and normalizing
the final product once gives (j+2)*delta. The new Lean module contains
candidate proofs of these statements and of exact natural division
bounds for right shifting and alignment.

For degree D let w_j be the exact nonnegative tilted weights,
v_j their rounded values, A_j=u*a_j the aligned values, where u is the
common binary unit and a_j is the aligned natural mantissa. Put
S=sum w_j, T=sum A_j. Each alignment loses less than u; at least one
maximum-exponent nonzero mantissa is >=2^61, so u<=delta*S.
Consequently S-T <= (2D+3)*delta*S.

A sharper coordinate normalization argument than the original
l1 estimate is available. For any coordinate,

    0<=A<=w, A<=T<=S, w-A<=S-T,
    |A/T-w/S| <= (S-T)/S.

Indeed A*S <= T*(w+S-T) by multiplying A<=w by T and A<=T
by S-T. The opposite inequality (w-(S-T))*T <= A*S follows
from w-A<=S-T, A>=0, and T<=S. Both denominators are positive.
This controls each coordinate directly, with no factor two.

Let t=sum a_j and r_j=floor(2^60*a_j/t), exactly the integer
division in the original C++ checker. The quotient/remainder
identity implies 0<=a_j/t-r_j/2^60<2^-60. Hence

    |r_j/2^60 - w_j/S| <= ((2D+3)/2^61)+2^-60
                       <= (4D+16)/2^60.

This derives the original conservative probability error budget
without assuming a normalized probability or total-mass error premise
in the array-level theorem. For the signed second difference the
three errors have multiplicities 1,2,1; thus the integer check

    B_int*Q <= 2*r_j-r_(j-1)-r_(j+1)-4*(4D+16)

implies (B_int/2^60)*Q <= 2*p_j-p_(j-1)-p_(j+1) for either sign of Q.
In particular Q may be the signed quadratic R2-(j-xi)^2. These
statements do not require preceding-row LC.

## Evidence and boundaries

Independent exact Python integer arithmetic:
902 arrays, 200858 coordinate checks, 200858 signed second-difference
checks all PASS. This included actual prefix rows m=1..36 with up to
four intervening jumps at five rational tilts and separately synthetic
extreme exponent/zero cases through degree 9198. It verifies the
per-weight budget, alignment unit, mass budget, stronger coordinate
normalization, and original signed correction by integer cross-products.
This is a diagnostic, not a replay of the 4.95-billion accepted
coefficient constructions in #162.

Candidate Lean module BBFM7CentralFixedPoint.lean, endpoints
Swarm.BBFM7.CentralFixedPoint.fixedpoint_array_sound and
curvature_from_fixedpoint. It is separate from #176/#179. The local
environment has no Lean/Lake/gh and git DNS fails, so the local
pinned check could not execute; connector operations are substituted.
CI is required. The module models exact arithmetic, not a verified
C++ machine model: a future replay must generate the integer arrays
from the actual coarse polynomial, prove the local operation
contracts and machine-width facts or implement the checker with
unbounded naturals, and prove every accepted envelope/overlap
certificate. No terminal theorem. Keep #177 and #1 open.
