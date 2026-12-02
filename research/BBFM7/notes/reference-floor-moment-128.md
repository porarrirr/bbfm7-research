# Floor-sensitive literal reference variance at N=128

Root #1, task #234, claim 7300472369. Stacked on the new #350
moment telescope (head cf6b0a29e5c613ba59453a54258a95d50b5b5fee),
with the unchanged verified #236 reference variance module
(head 2f2d2b9646185fc84f078643e147190444c5ecc7, blob
c5f60a60dae1a98cbca2fb05385cd7140b492be2, Research 46554481766).
This is a stronger small-tilt threshold than the existing verified
N>=65536 theorem, not a claim that #236 is broken.

## Exact finite reference floor payment

Use the actual reference variance of #236:
w_i=2^i, t_i=lambda w_i, n_i=floor(m/w_i),
p(t)=1/(1+exp(t)), v(t)=p(t)(1-p(t)), and

    V_d = sum_{i<d} 2 n_i w_i^2 v(t_i).

For any t>=0, the exact logistic identity is

    (p(t)-p(2t))(1+exp(2t)) = v(t)(exp(2t)-1).

The quotient (exp(2t)-1)/(exp(2t)+1) is <=t:
for t>=1 it is <=1; for t=0 equality holds; for 0<t<1
use the Mathlib exponential bound
exp(2t)<(2+2t)/(2-2t) and positive denominators.
This is an algebraic proof of p(t)-p(2t)<=t v(t).

The floor capacity satisfies n_i w_i >= m-w_i by Euclidean
division, even if the right side is negative. Also v(t)<=exp(-t).
Consequently, for every finite depth,

    lambda^2 V_d
      >= 2 (m lambda) [p(lambda)-p(lambda w_d)]
            -2 sum_{i<d} t_i^2 exp(-t_i)
      >= 2 N [p(lambda)-p(lambda w_d)] - 100/27.

The first inequality follows by multiplying the floor lower bound
by 2 lambda t_i v(t_i), replacing the positive term by the logistic
drop and the negative error by the exponential bound. The positive
term telescopes exactly; the error is the derivative-free finite
second-moment telescope in #350. No pivot scale search, no lower
endpoint induction and no numerical premise.

## Exhaustion and N=128

Let 0<lambda<=1, N=m lambda>=128, d=Nat.log 2 m+1.
Then w_d>m, so lambda w_d>N>=128>10. The elementary exponential
bounds exp(1)<=11/4 and exp(1)>=2 imply

    p(lambda)>=p(1)>=4/15
    p(lambda w_d)<=p(10)<=1/1024.

Therefore

    lambda^2 V >= 2N(4/15-1/1024)-100/27 >= N/2.

The last rational inequality holds already at N=128 because

    4/15 - 1/1024 - 50/(27*128) - 1/4 > 0

(exact slack 259584/212336640). Thus the actual reference variance
satisfies V>=m/(2 lambda), the #143 lower bound, all the way down to
N=128. No hypothesis on the path or previous rows.

The already verified absolute small-tilt tail estimate of #236
has no N threshold:

    lambda tailV(8/lambda) <= 2m (32/3)(3/8)^8 <= m/100.

Using the new lower bound gives tailV<=V/50 for N>=128 as well,
so the 49/50 reference low-stride reserve is available there.

## Normalize the actual path moments

The actual bit list of #310/#304 includes the original and merged
factors with valid root deletions q. The #350 theorem bounds its
actual moments by B3 <= (916/189)m/lambda^2 and
B4 <= (3382/315)m/lambda^3. Combine the newly discharged reference
bound with those inequalities:

    N B3^2 <= 8(916/189)^2 V^3 <= 188 V^3,
    N B4   <= 4(3382/315) V^2 <= 43 V^2.

No reference variance premise, independent lag assumption, prior-row
LC/PC, good-path cutoff, or supplied moment inequality remains.
These are deterministic bounds valid for all supported paths,
all depths, and all valid root deletions. They can be averaged
under the actual joint law without any independence assumption.

## Verification boundary

New module BBFM7ReferenceVariance128.lean: logistic_double_drop,
floor_sensitive_reference, variance_small_lower_128,
small_reserve_128, normalized_actual_moments_128. Exact rational
scalar payments checked independently. #236 already provides
the large-tilt, upper and global variance bounds; this module
does not re-prove or modify those existing results. Only new source
and note relative to #350, plus the byte-identical verified #236
dependency. Local Lean/Lake/gh absent; direct Git DNS failed.
The new Lean code and parent #350 are candidates until exact-head
pinned CI and independent review. This does not establish that
all normalized signed Gaussian/Fourier integral error budgets
are positive at N=128, nor actual all-region or terminal curvature.
