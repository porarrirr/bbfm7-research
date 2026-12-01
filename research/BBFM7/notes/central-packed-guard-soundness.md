# Source-linked packed curvature guard soundness

Refs #1, #178, #345, #362, #363, #367, #370. Claim 7301309556.
Stacked on #363 head faacd02d63f6b22a95086ec42f89f6995e32707d.
No protected source or existing parent file is edited.

## Mathematical deliverable

The previous packed guard lemma required a digit-offset identity as a
hypothesis. That identity is the core issue: signed borrows or carries
would invalidate all the bit tests. The new modules derive it instead
from uniqueness of carry-free polynomial evaluation.

- CentralPackedDigits.decode_eq_of_eval replaces the stronger total-mass
  bound of the protected packed polynomial theorem by a coefficientwise
  radix bound. This also works for the guarded residual polynomial.
  decode_mul, decode_add, packed_mul_floor, lower_mul and mass_mod provide
  the proof-only decoding and directed fixed-point operations.
- CentralPackedGuard.offset_bounds proves every residual digit lies
  in [0,2^161), including exterior indices. The actual executable
  guardCheck is the evaluation of this polynomial, and
  guardCheck_sound derives the signed coefficient inequality without an
  assumed digit equation.
- CentralPackedEnvelope.lower_monomial, lower_const, lower_add,
  lower_scalar, lower_mixture and normalized_add/mul provide the
  normalized source recurrence interfaces. sourceGuardCheck_sound uses
  the exact total missing mass (one remainder), two disjoint neighboring
  coordinates and explicit exterior radius tests. actual_prefix_henv
  gives precisely the real unnormalized envelope field of #345 for the
  literal protected prefixNumerator, from its lower packed representation
  and the successful guard. This is the semantic output required by
  #367; the slow exact reference checker need not be run a second time.

Use S=2^80, b=2^161, G=2^160. The decoded lower polynomial L has
nonnegative coefficients summing to at most S. Therefore multiplication
of two such packed polynomials is carry-free: every product coefficient
is at most S^2<b. A single shift and mask takes floor of every
coefficient divided by S. The same argument applies to a scalar
mixture weight. A source-normalized lower representation satisfies
L_j <= S p_j and E=S-sum L_j. The polynomial S P-L has nonnegative
coefficients and mass E, so the two distinct neighbor errors together
are at most E. This proves the signed curvature payment at every index.

For N=D+3, c=xi+1, A=B_integer*2^20, the guarded polynomial is

    sum_{i=0}^{N-1} (G-E-A*(R-(i-c)^2))*X^i - (1-X)^2*L(X).

At X=b this is exactly the one packed integer checked by the guard.
For D<=10000, xi<=D, R<=10^9, A,E<=S, and 0<=L_j<=S, its digits
are bounded below by G-3S-10^9 S and above by
G+2S+10002^2 S, hence strictly within the radix. Outside the finite
window its coefficients are zero. Thus the top guard bit of each
digit tests exactly its signed residual, without carries or borrows.

## New exact geometric-moment evaluation

Let u=b^N. The three weighted geometric sums are obtained by
one power and three exact divisions:

    g = (u-1)/(b-1)
    h = ((N-1)*u-g+1)/(b-1)
    t = ((N-1)^2*u-2*h+g-1)/(b-1)

The identities include N=0 and are proved by finite-sum induction in
moments_identity and fastMoments_eq. The guard evaluation is then

    (G-E)*g - (b-1)^2*L(b) - A*(R*g-(t-2*c*h+c^2*g)).

These moments can be shared by degree across every row's prefixes and
tilts. This avoids constructing large coefficient-by-coefficient
quadratic target arrays.

## Executed exact diagnostics (GMP)

Independently executed the #363 positive packed source recurrence on
the actual M=256 stored witnesses at numerator 4096, 4094 and 2445,
denominator 4096. Decoded the 33 little-endian mode digits from each
literal packed Witness.modes integer in BBFM7CentralPackedRow256.
The actual degree D=4608, so the signed window has 4611 positions.

    tilt=4096 prefix_guards=33 cumulative_digits=152163
    tilt=4094 prefix_guards=33 cumulative_digits=304326
    tilt=2445 prefix_guards=33 cumulative_digits=456489
    PASS tilts=3 guards=99 digits=456489

At every position the decoded guard digit equals the independently
calculated signed residual, the residual is >=G and <b, and the
decoded coefficient sum equals S-E. All 99 mask equalities passed.
The initial hand-transcribed last mode list was incomplete; the
reported run regenerates all 33 digits directly from the packed
literal and succeeds. No mathematical exception was suppressed.

Reproduction: use the #363 note's C++ packed source recurrence and
replace its moments() and check() functions by the following.
Supply the literal M=256 witness data, including all 33 modes in
ascending prefix order; check each prefix at xis[32-d]. The source
recurrence, floor arithmetic and scale are unchanged.

~~~cpp
Mom moments(int N) {
  Z u=sh(Z(1),N), g=(u-1)/(base-1);
  Z h=(L(N-1)*u-g+1)/(base-1);
  Z t=(L(N-1)*(N-1)*u-2*h+g-1)/(base-1);
  assert((base-1)*g==u-1);
  assert((base-1)*h==L(N-1)*u-g+1);
  assert((base-1)*t==L(N-1)*(N-1)*u-2*h+g-1);
  return {g,h,t};
}
bool check(Z const& p,int D,int xi,int R,U B,Z& loss){
  Z E=scale-gmass(p); assert(E>=0); loss=max(loss,E);
  auto m=moments(D+3); Z A=Z(B)<<20, c=xi+1;
  Z G=guard*m.g;
  Z v=(guard-E)*m.g-(base-1)*(base-1)*p
        -A*(Z(R)*m.g-(m.t-2*c*m.s+c*c*m.g));
  assert(v>=0 && (v&G)==G);
  Z vv=v, pp=p, prev=0, prev2=0, mask=base-1, sum=0;
  for(int i=0;i<D+3;i++){
    Z curr=pp&mask; pp>>=161;
    Z d=L(i)-xi-1;
    Z residual=guard-E-A*(Z(R)-d*d)+2*prev-prev2-curr;
    assert((vv&mask)==residual);
    assert(guard<=residual && residual<base);
    vv>>=161; sum+=curr; prev2=prev; prev=curr;
  }
  assert(vv==0 && pp==0 && sum==scale-E);
  return true;
}
~~~

Input packed modes for the three diagnostics, copied from the pinned
#363 Lean data (n, R2, B, packed modes):

    4096 7455 65541 1674738638711569948796149630866080738211471547535027040566322359485892009901763796043986318681344833227853041983106750689252470472059128064
    4094 33831 65541 1579513449090024590524897156792585112473851342405945572738817876909721432513961999953409982197577408535600324181285563280970296910110541873
    2445 543 39659290845 279849900810800809960544914686755370715760010745062823286710728937435134684013969459252099040516868105234068080954552541878094477439680873

The full grouped external replay in #370 independently covers all 6469
accepted witnesses and 213477 prefix guards. This contribution focuses
on the semantic guard soundness rather than repeating that whole scan.

## Verification boundary and integration

Local Lean, Lake and gh are unavailable; direct Git DNS fails.
The three Lean modules are proof candidates pending pinned Research CI.
No local check_research.py, leanchecker or axiom audit was run.
Do not merge before the new head is verified and reviewed.
This does not prove the full concrete replay equality; no external
calculation is assumed as a theorem.

Other live claims address exact normalized source mass and executable
shared row/tilt tables. Compose their Lower invariant with
actual_prefix_henv above for each accepted witness, then feed the exact
henv field to #367's toEnvelope/actual_central_band_concrete.
Keep #178 and #1 open until the actual coefficient proof is accepted.
