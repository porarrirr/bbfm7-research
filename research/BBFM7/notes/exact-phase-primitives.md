# Exact modulus-phase analytic primitives

Root #1; task #214; #160 section 2 and its companion directed interval certificate.
Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Mathematical proof and new Lean source candidates; **not yet kernel verified, not a terminal result.**
Distinct from #194 (retained complex-product telescope), #200 (high-frequency tails),
#201/#202 (adaptive phase domination), #204 (Fourier inversion), and #187 (overlap).
This contribution proves the analytic primitives that the #160 C++ verifier previously
used without Lean proofs. It neither asserts the interval output nor changes the target.

## Exact derivative and its Taylor interval

Let 0 <= z < 1, p=z/(1+z), v=p(1-p). Put
g(x)=atan(z sin x/(1+z cos x)), alpha(x)=p x-g(x).
For all real x, 1+z cos x >= 1-z>0, so the denominator is positive
and g is the principal phase of the actual normalized Bernoulli factor.
By the quotient rule and atan derivative,

    g'(x) = z(cos x+z)/(1+2z cos x+z^2).
    alpha'(x) = v(1-2p)(1-cos x)/(1-2v(1-cos x)).

The exact denominator is ((1+z cos x)^2+(z sin x)^2)/(1+z)^2,
strictly positive; alpha' is nonnegative, since 0<=p<=1/2.
This justifies the positive-part clip for all x>=0 in the interval program,
including x>1/2.

Write c=v(1-2p). For 0<=y<=X<=1/2,
1-v X^2 <= 1-2v(1-cos y) <= 1, and 1-v X^2>=15/16.
The global quartic cosine upper bound follows by differentiation:
the derivative of 1-y^2/2+y^4/24-cos y is
sin y-y+y^3/6>=0 for y>=0 by the standard cubic sine bound.
Therefore

    c(y^2/2-y^4/24) <= alpha'(y) <= c y^2/[2(1-v X^2)].

Both polynomial primitives start at zero, as does alpha.
The mean-value monotonicity theorem now gives

    c(X^3/6-X^5/120) <= alpha(X) <= c X^3/[6(1-v X^2)].

No sampled derivatives, Taylor remainder assumption or complex logarithm
is used. In particular alpha(X)<=X^3/6 (c<=1/4, denominator >=15/16).

## Dyadic phase: eliminate the branch ambiguity

Define b=2g_z(x)-g_(z^2)(2x). When sin x,cos x>=0 (in particular
0<=x<=1.5), set A=1+z cos x, B=z sin x,
C=1+z^2 cos(2x), D=z^2 sin(2x).
Then 0<=B<A, C>0, D>=0. Thus u=B/A lies in [0,1),
and 2 atan u=atan(2u/(1-u^2)) exactly on the principal branch.
The second arctan argument is nonnegative; the addition formula
with one nonnegative and one nonpositive argument cannot cross its
branch cut (their product <=0<1). It follows that

    b = atan((2ABC-(A^2-B^2)D)/((A^2-B^2)C+2ABD))
      = atan(2z(1-z^2)sin x /
           (1+z^4+2z^2 cos(2x)+2z(1+z^2)cos x)).

The second equality follows from double-angle identities and
sin^2 x+cos^2 x=1, and the denominator is strictly positive.
This does not rely on approximate arguments or the C++ interval
branch being selected correctly by accident.

For the omitted fine levels let z=exp(-t), 0<t<=1/8192,
0<=x<=1/1024. Then z>=1-t>=3/4, cos(2x)>=9/10, sin x,cos x>=0;
hence the displayed denominator is >=1+2*(9/16)*(9/10)>2.
Also 1-z^2<=2t, sin x<=x and atan r<=r for r>=0 (derivative <=1).
Consequently 0<=b<=2tx=2 beta t^2 for x=beta t, exactly as used
in #160's omitted-fine phase budget.

## Omitted fine log modulus

For 0<=u<=1/2, log(1-u)>=1-1/(1-u)>=-2u;
the last inequality is equivalent to u(1-2u)>=0.
For 0<=v<=1/4 and 0<=x<=1/1024, the elementary sine square bound gives
4v sin^2(x/2)<=x^2/4 and 4v sin^2(x)<=x^2.
Consequently the actual group logs L1=log(1-4v(t)sin^2(x/2))
and L2=log(1-4v(2t)sin^2 x)/2 are both >=-x^2.

## Lean and evidence boundary

New files:
- Swarm/Contributions/BBFM7PhasePrimitives.lean: derivative,
  global alpha positivity, the exact cubic enclosure, arctan upper bound
  and fine logarithmic modulus bound.
- Swarm/Contributions/BBFM7CarryPhase.lean: branch-safe arctan composition
  for the actual dyadic phase and the actual fine-scale bound.

No protected file edited. No extra axiom, placeholder, external
numerical assertion or native proof shortcut. The source files are
uncompiled candidates in this session: lean/lake/elan/gh absent and
direct GitHub DNS fails. Board operations use the connector equivalent.
Run python3 scripts/check_research.py --base origin/main and resolve
any elaboration failures. Do not close #214 until Research verification
passes and the precise interval range is connected (the carry identity
is stated under first-quadrant sine/cosine, which holds on [0,3/2]).
The full source characteristic function identification, all omitted
high-level bounds, kernel-sound rational interval primitives and replay
of the 9,088 boxes remain separate. This is a partial analytic discharge,
not a complete proof of the conjecture.
