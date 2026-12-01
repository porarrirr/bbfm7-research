# Exact small-angle Bernoulli phase and the omitted fine-scale phase budget

Root #1; issue #212; related #160 (modulus-reweighted phase §§1–2), #161, #180, #194, #200–#202. Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. Mathematical proof of the scalar and omitted baseline estimates below; accompanying Lean candidates have NOT yet been elaborated or kernel-checked. No terminal proof or refutation.

## 1. Actual normalized factor and exact derivative

For 0 <= z < 1 put p=z/(1+z), v=z/(1+z)^2, A=z(1-z)/(1+z)^3=v(1-2p), and

    f(z,x)=(1+z exp(ix))/(1+z),
    g(z,x)=atan(z sin(x)/(1+z cos(x))),
    alpha(z,x)=p*x-g(z,x).

The real part of f is at least (1-z)/(1+z)>0. Its principal argument is therefore exactly g, without a wrapping ambiguity. The argument derivative (where cos(x)>=0, which suffices for the fine range) follows from the quotient and arctangent rules:

    g'(z,x)=z(z+cos x)/(1+2z cos x+z^2).
    alpha'(z,x)=A(1-cos x)/(1-2v(1-cos x)).

The denominator is |1+z exp(ix)|^2/(1+z)^2. In particular, for 0<=u<=x<=1/2 it belongs to [1-v x^2,1], with 1-v x^2>=15/16 because v<=1/4. Also A>=0. The elementary cosine inequalities

    u^2/2-u^4/24 <= 1-cos u <= u^2/2

hold here (the first follows by integrating sin u >= u-u^3/6; the second is the standard half-angle estimate). As alpha(z,0)=0, integrate the derivative comparison to obtain the *exact* signed bounds used by #160:

    A (x^3/6-x^5/120) <= alpha(z,x)
      <= A x^3/(6(1-v x^2)).

These are not Taylor approximations with an unstated remainder; they hold throughout the closed interval. In particular 0<=alpha<=x^3/6. No path law or LC premise enters them.

There is extra cancellation not used in the older omitted-level estimate: if z=exp(-t), t>0, then 1-z<=t and

    A=v(1-z)/(1+z)<=t/4.

Consequently alpha(z,x)<=t*x^3/6 for x<=1/2. The stated constant is intentionally loose (A/(1-v x^2)<=4t/15<t).

## 2. Exact two-scale increment and branch check

Let b=2g(z,x)-g(z^2,2x), with 0<=x<=3/2. Write a=z sin x, d=1+z cos x, e=z^2 sin(2x), h=1+z^2 cos(2x). Then d>0, h>0, 0<=a<d, e>=0 (use 3<pi). Thus

    2 atan(a/d)=atan(2ad/(d^2-a^2))

since a/d<1. Also the product of the two arguments in the following atan addition (the second being -e/h) is nonpositive, hence <1. The exact identity is

    b=atan((2ad h-(d^2-a^2)e)/((d^2-a^2)h+2ad e))
     =atan(2z(1-z^2)sin x / D),
    D=1+z^4+2z^2 cos(2x)+2z(1+z^2)cos x.

Both denominator terms before expansion are nonnegative and the first is strictly positive; the numerator after expansion is nonnegative. This proves the signed identity used by the continuous interval code without assuming a quadrant from a sample. The algebra uses sin(2x)=2 sin x cos x and sin^2 x+cos^2 x=1.

For t<=1/4, z=exp(-t)>=3/4; when x<=1/2, cos x>=7/8 and cos(2x)>=1/2. Therefore D>=1+2*(3/4)*(7/8)>2. Also 1-z^2<=2t, sin x<=x. Using 0<=atan y<=y for y>=0 gives

    0<=b<=2t x.

This is the actual small-scale bound required by #160 (x=beta*t). It concerns the same phase on the same normalized factor, not a surrogate centered Gaussian.

## 3. Arbitrary number of omitted fine levels

In #160 the omitted present scales have t<=1/8192 and form a reverse consecutive dyadic sequence t_i=T*2^(-i), i=0,...,n-1, where T<=1/8192. Empty sequences contribute zero. If the original level is absent it is not counted. The counts m_i=floor(m/w_i) satisfy m_i*t_i<=N=m*lambda. For 0<=beta<=8, x_i=beta*t_i<=1/1024.

The improved signed baseline phase estimate above gives

    0 <= 2 m_i alpha(exp(-t_i),beta*t_i)
       <= (N beta^3/3) t_i^3
       <= N beta^3 t_i^3.

By a finite geometric sum,

    sum t_i^3 <= (8/7) T^3 <= (1/4096)^3.

Thus the total omitted baseline phase is at most N beta^3/4096^3. This strictly strengthens the old N beta^3/4096^2 allowance and has no dependence on the number of actual fine levels. No floating point or external grid is involved in this inequality. At each omitted scale the signed increment satisfies 0<=b_i<=2 beta t_i^2. If ||l_i||_2<=5 under the *actual modulus-reweighted law* (as in the separate path-law and moment argument), Minkowski gives

    ||sum l_i b_i||_2 <= 10 beta sum t_i^2 <= 10 beta/4096^2.

This last inference does not assume lag independence. Its application to the actual reweighted path and the complete interval certificate remains a separate obligation; the new Lean modules cover the pointwise increment and the arbitrary-depth deterministic baseline sum, not the actual modulus-law L2 bound.

## 4. Verification boundary

New modules:
- Swarm.Contributions.BBFM7FinePhase: principal-phase formula derivative, signed deficit bounds, quadrant-safe double-scale atan identity, exponential-tilt increment bound.
- Swarm.Contributions.BBFM7FinePhaseSum: identification with the complex principal argument, improved exponential-tilt deficit, finite dyadic cube sum and omitted baseline bound.

No prior-row LC/PC, external numerical inequalities, modified target, new axioms or proof placeholders. Algebraic double-angle numerator and denominator multipliers were independently expanded with SymPy; this is an algebraic diagnostic, not a Lean check. Local Lean/Lake/gh unavailable and direct git DNS failed, so the pinned local verification command and kernel audit could not be run. Connector-equivalent board claim and branch commits used. Only added contribution and note paths. Request pinned Research CI and independent review. Remaining: Lean elaboration fixes if any, omitted log-amplitude and high-scale analytic intervals, actual modulus-law moment instantiation, complete interval replay and terminal theorem. Keep #212 and #1 open until verified.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3360 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
