# Exact outer saddle endpoint coverage (BBFM7, issue #228)

## Scope and status

Independent mathematical derivation and a Lean candidate, not a verified proof
of RevisedConjecture7. No curvature estimate or external numerical certificate
is used in the coverage theorem. The analytic curvature claims themselves
remain separate. The module is Swarm/Contributions/BBFM7OuterEndpoints.lean.
It does not alter any existing definitions or the target.

The relevant paper-level domains are #158 (edge, shifted large tilt and
moderate tilt), #143 (aggregate effective count), #142 (unshifted small tilt),
and #149 (shifted small tilt). #188 addresses the subsequent 384/512/128
overlaps; it is not duplicated here. #160 and #162 require these outer
connections in their complete-coverage candidates.

## Exact inequalities

Write m >= 8192, w_i = 2^i, and
`mu(z) = sum_{i=0}^{floor(log_2 m)} 2 floor(m/w_i) w_i z^(w_i)/(1+z^(w_i))`.
This is the reference mean in the analytic candidates, not a new approximation.
Write L(lambda) = mu(exp(-lambda)). For 0 <= x <= y <= 1,
all summands are nondecreasing and the i=0 summand gives

    mu(y)-mu(x) >= 2m (y-x)/((1+x)(1+y)) >= m(y-x)/2.

This is a finite-sum secant, not an invocation of an unformalized derivative.
For 0 <= z < 1, w_i >= i+1 and floor(m/w_i) w_i <= m give

    mu(z) <= 2m sum_i z^(i+1) <= 2mz/(1-z).

At z=15/m, z <= 1/100, hence mu(z)-1 <= 31-1=30.
The edge claim covers integer k <= 29. For the large-tilt switch,
if 65538/m <= 1/3, the secant proves

    mu(65538/m)-mu(65536/m) >= 1.

Consequently the shifted large-tilt interval joins the unshifted aggregate
interval without a missing integer, even without knowing the sign of the
derivative of any shifted map.

The moderate left endpoint is mu(1/3)-6, which is at most the large
shifted right endpoint mu(1/3)-1. For the moderate right endpoint,
the tangent inequality exp(t)>=1+t gives

    exp(1/8) = exp(1/16)^2 >= (17/16)^2,
    exp(-1/8) <= 256/289 < 8/9.

Thus L(1/8)-40 <= mu(8/9)-36 for every m.
For m >= 65536 the stronger statement is

    mu(8/9)-L(1/8)
       >= (m/2)(8/9-256/289)
        = 4m/2601 >= 36.

The latter connects the moderate endpoint to the unshifted small-tilt
endpoint. All constants here are exact rationals.

## Full outer chain

All displayed mean and shifted-mean maps are continuous on their indicated
compact intervals. For a covered interval [30,u], adjoining any continuous
map f on [a,b] with f(a)<=u extends coverage to f(b), by the intermediate
value theorem; in the reverse direction use f(b)<=u. This does not assume
monotonicity of a shifted saddle map or even that the new endpoint exceeds u.

1. Start at z=15/m. Use the shifted large-tilt claim through
   z=min(1/3,65538/m). If m/3>65538, use the aggregate large-tilt claim
   from z=65536/m through 1/3; exp(-1)>=1/3 follows from exp(1)<=3.
2. For m<=1048576, use the moderate claim on [1/3,8/9].
3. If 8192<=m<=65536, start the shifted small-tilt claim directly
   at lambda=1/8: N=m/8 belongs to [1024,8192]. The endpoint is below
   the moderate right endpoint. Continue to lambda=384/m. In particular,
   no comparison with log(9/8) or an extra analytic interval is required.
4. If 65536<m<=1048576, the stronger secant above reaches L(1/8).
   For m>1048576, instead use the aggregate claim from z=1/3 through
   exp(-1), then lambda from 1 down to 1/8. The effective counts
   in both pieces are at least 65536.
5. For m>65536, extend to L(4096/m). If m<=524288, all of
   lambda in [4096/m,1/8] has N in [4096,65536] and is admissible in
   #142. Otherwise use #143 down to lambda=65536/m, and #142 from
   there to 4096/m.
6. For these larger m, the shifted #149 interval is lambda in
   [384/m,8192/m]. Its starting value
   L(8192/m)-5m/8192 is <= L(4096/m) by antitonicity of L.
   Apply the IVT extension to its other endpoint L(384/m)-5m/384.

Therefore for every m>=8192 every real k in
[30,L(384/m)-5m/384], in particular every integer k there, belongs
to at least one of the actual analytic parameter domains. No interpolation
error or sampled boundary test enters this assertion. In the Lean candidate
`Admissible` describes precisely membership in a parameter domain, not
the conclusion of the analytic estimate. `outer_coverage` and
`outer_integer_coverage` express the unconditional geometric coverage.

For completeness the larger-m final endpoint is genuinely above
L(4096/m): choose a dyadic w with m/8192 < w <= m/4096. For
p_L(t)=1/(1+exp(t)), 0<=x<=y<=1 gives
p_L(x)-p_L(y)>=(y-x)/16 using exp(y)-exp(x)>=y-x and exp(1)<=3.
Apply to x=384w/m, y=4096w/m. The summand weight
2 floor(m/w)w is at least m, giving
L(384/m)-L(4096/m)>232m/8192=29m/1024>5m/384.
This extra strict ordering is not needed by the IVT extension theorem,
and is recorded here as mathematics rather than claimed as a separate
kernel-checked lemma.

## Verification and next work

The environment has neither lean, lake nor gh; git remote access failed at
DNS resolution. Board operations and commits use the GitHub connector
instead. The mandated local command
`python3 scripts/check_research.py --base origin/main` could not be run.
The module contains no sorry/admit, new axioms, or external proof oracle,
but its elaboration and axiom audit must still be confirmed by CI.
Submit as draft, keep issue #228 open until verification. Even a successful
coverage check would not establish the analytic curvature claims, central
certificate verification, finite bridge equality, or the terminal theorem.
