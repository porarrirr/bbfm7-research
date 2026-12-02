# Exact algebraic residual moments for the central-region proof

Task #192, claim 7297141142. This addresses the actual source polynomial
interface in #162 section 6, rather than another conditional scalar
inequality. Based on the literal classification of #264
(df87ee970c4b60eea2ed5e0209ac7decc27d643d). The latter's CI run
46549688581 failed; fixes for its reported elaboration failures are
included in this branch only, not applied to #264.

## Mathematical argument

For a finite real polynomial P define M(P)=P(1), A(P)=P'(1),
B(P)=P''(1)+P'(1) and S(P,x)=B(P)-2xA(P)+x^2 M(P).
Expansion into monomials gives exactly
S(P,x)=sum_k P_k (k-x)^2 over the entire coefficient support.
In particular S is nonnegative on nonnegative polynomials, additive,
and the formal product rule gives

S(P Q,x+y) = S(P,x) M(Q) + M(P) S(Q,y)
  + 2 (A(P)-x M(P)) (A(Q)-y M(Q)).

If U has mass one and first moment c and U,G,E have nonnegative
coefficients, substitution of P=U, Q=G, y=x-c gives the identity

S(U G+E,x) = S(G,x-c) + M(G) S(U,c) + S(E,x).

Thus the residual moment is bounded by the original coefficient moment.
No positive mass assumption on G is necessary; no conditional label law,
coupling, or independence hypothesis is needed. In #264 U is the cube
of the mass-one uniform polynomial of width W, and c=3(W-1)/2.
Take E to be the exceptional tilted-mask product from its classification.
The same G works for every center x and the exceptional mass bound is
preserved.

For one factor 1+t X^w, t >= 0, put p=t/(1+t). Its mass is 1+t,
its normalized first moment is w p, and its normalized centered
second moment is w^2 p(1-p). The product rule above adds the means
and variances exactly under multiplication, including powers. For the
literal fine product the stride is w_i=2^i and t_i=z^(2^i);
the doubled stride has t_{i+1}. Consequently the defined sums are

mu = sum_i [s_i w_i p_i + l_i (2w_i) p_{i+1}],
v = sum_i [s_i w_i^2 p_i(1-p_i)
           + l_i (2w_i)^2 p_{i+1}(1-p_{i+1})].

The bound S(G,x-c) <= M(F)(v+(mu-x)^2) is therefore an exact
coefficient inequality on the classified fine product F, not a
postulate about an auxiliary random variable. The sufficient path
exponents include the actual root deletions q<=2.

## Lean deliverable and remaining gap

- BBFM7AlgebraicCentralMoment.lean: square_coeff, square_mul,
  remove_centered, literal_classification_moment, sufficient_source_moment.
- BBFM7AlgebraicFineMoments.lean: bernoulli_moments, fine_moments,
  fine_square, literal_residual_payment.
- The existing mathematical classification from #264 is inherited,
  with proof-script repairs in the newly added dependency file.

This does not assert the aggregate path expectation bounds, central
certificate replay, or the final curvature/terminal theorem. Next,
instantiate the literal residual bound in the path sum, combine the
exact fine variance with #186's lag bounds and #181's residue transport,
and discharge the full coarse certificate and final margin.

The local execution environment has no Lean, Lake, elan or gh and cannot
resolve github.com for git. Connector-equivalent issue claim and branch
commits were used. The required local check_research.py command could
not be run. This submission is a Lean proof candidate, not a claim of
kernel acceptance. Do not merge or close the task without successful
repository CI and review. The upstream #264 repairs also need CI.
