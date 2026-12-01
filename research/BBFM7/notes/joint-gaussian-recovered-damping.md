# Joint Gaussian lower bound and recovered actual-path damping

Root #1, task #314; follows #149, #322, #329, #334, #335. Base pinned #307
(45f286bac1e24e58e47402fb8acfb3ec8d91ac00).
This is an analytic improvement and external rational certificate candidate,
not a verified actual-source or terminal theorem. In particular neither the
new Lean module nor the final analytic connection has been kernel-checked locally.

## 1. Joint Gaussian curvature

Let a=V_J/V and b=(mu_J-k)/sqrt(V). The exact Gaussian Fourier integral
divided by sqrt(pi/2) is a^(-3/2)(1-b^2/a)exp(-b^2/(2a)).
For a>=16/25 it admits the joint affine/quadratic lower bound

    a^(-3/2)(1-b^2/a)exp(-b^2/(2a))
        >= 1 - (3/2)(a-1) - (13/5)b^2.

Proof: put r=1/sqrt(a) in (0,5/4], x=b^2/a>=0 and multiply by r^2.
It suffices to prove r^5(1-x)exp(-x/2)>= (5/2)r^2-3/2-(13/5)x.
For 0<=x<=1, exp(-x/2)>=1-x/2. Write C=r^5-(5/2)r^2+3/2,
K=(3/2)r^5-13/5. The difference after this replacement is
C-K*x+r^5*x^2/2. C=(r-1)^2(2r^3+4r^2+6r+3)/2>=0.
If r<=11/10 then K<=0. Otherwise the discriminant payment
2*r^5*C-K^2>=0 follows from the exact homogeneous Bernstein identity
in the new Lean module, with all eleven coefficients positive and
u=r-11/10,v=5/4-r. Complete the square. For x>=1,
exp(-x/2)<=2/3, (2/3)r^5<=13/5, and
(5/2)r^2-3/2-13/5<=0; use the sign of 1-x.
This proves the claimed joint inequality, even when the Gaussian
curvature of an individual path is negative.

Averaging over the actual conditional path measure uses only
E a<=1+D/(vl*N) and E b^2<=A^2/(vl*N). The new Gaussian budget is
sqrt(pi/2)*(1-3D/(2vl*N)-13A^2/(5vl*N)).
There is no independence assumption about a and b, nor substitution
of a constant conditional variance in the integrand. The exact Gaussian
Fourier integral identity (as in #149) still requires Lean instantiation;
#317's earlier Jensen-based bound alone is not that exact identity.

## 2. Recover a portion of the discarded angular damping

At any actual dyadic level t=lambda*w, the m_i groups are split into
m_i-l_i original two-bit groups and l_i merged double-stride groups.
Let o,g be respective nonnegative lower bounds on their angular
payment divided by beta^2*t^2/2. Use the previous deterministic reserve
min(o,g) for every group, PLUS (o-g)_+ for each original group.
At beta>=alpha the extra exponent is at least c*(m_i-l_i),
where c=alpha^2*t_lower^2*(o-g)_+/2.
The same applies to variance damping with o=2v(t),g=4v(2t).
For omitted factors charge 9/32 beta^2 per omission as in #335,
after counting the entire reserve.

For m=m_i and 0<=l=l_i<=m, convexity of exp gives

    exp(-c*(m-l)) <= exp(-c*m)+(1-exp(-c*m))*l/m.

Taking the actual expectation uses only E l_i<=3/(2p(t)), from #149,
and the deterministic l_i<=m_i<=U/t_lower; no independence.
If m0=N_lower/t_upper-1>0, and L is the above expectation upper
bound, then E exp(-c*(m-l)) <= e+(1-e)*min(1,L/m0)
where e is an upper bound on exp(-c*m0).
For the square of this damping factor use 2c instead of c.
Take the minimum over single-level bounds; do not multiply marginal
bounds, which would incorrectly assume independence.
The same bound reduces the Gaussian tail beyond the low-arc cutoff.

## 3. One-sided imaginary error and finite arcs

For q=0, put X=lambda*(mu-mu_J)>=0 and S=4, phi=beta*(S-X).
On beta<=9/32, the positive phase is <=9/8, so
max(0,-sin phi)<=beta*(X-S)_+. This is valid for arbitrarily negative
phase. For a logistic bit t>=0, p=1/(1+exp(t)), y=beta*t,
p*t<=1-2p and hence p*y<=9/32. Its centered characteristic has
nonnegative real part and nonpositive imaginary part: the real part
is >=1-2p-(1-p)*(p*y)^2/2>=0; the imaginary part has derivative
-2p(1-p)sin(y/2)sin((1-2p)y/2)<=0 for 0<=y<=4, and for y>=4
use sin(p*y)>=p*y/2 and (1-p)*y>=2. Thus the signed product
inequality of #334 applies on the whole low arc, including wide strides.
The signed cubic and fourth costs are those in #329/#335.

For the same nonnegative dominator Z and predecessor remainder R
as #322, X<=Z+R, ||R||_2<1/40. The old bound A controls ||X-S||_2.
Also Aneg controls E(X-S)_+ by
(upper EZ-S+sqrt(upper E(Z-S)^2))/2+1/40, clipped nonnegative,
and Ap controls ||(X-S)_+||_2 by sqrt(upper E(Z-S)^2)+1/40.
Cauchy-Schwarz with the recovered damping W2 gives the phase charge
min(Aneg, Ap*sqrt(W2)). The real and pair charges use W1. W1,W2
are recovered damping expectation bounds (power one and two),
NOT independent probabilities. The coefficients for the three
integrals s^6,s^8,s^6 are respectively B4/(24*vl^2*N),
B3^2/(72*vl^3*N), B3/(6*vl^2*N).
The actual outer arc uses W1, and the Gaussian reference tail uses the
variance version of W1. Use V>=64*N*vl for the lattice payment.

For each finite Gaussian arc [a,b] use the smaller of the previous
Mills-tail difference and a direct secant bound. Convexity in s^2 gives
for 0<=a<=s<=b, exp(-d*s^2)<= (1-t)exp(-d*a^2)+t exp(-d*b^2),
t=(s^2-a^2)/(b^2-a^2).
Put v=(b^(r+1)-a^(r+1))/(r+1), v2=(b^(r+3)-a^(r+3))/(r+3),
w=(v2-a^2*v)/(b^2-a^2). Then 0<=w<=v and the integral of s^r
times the Gaussian is <= (v-w)exp(-d*a^2)+w exp(-d*b^2).
Split at the midpoint. This particularly avoids the cancellation
loss from subtracting unrelated tail enclosures near s=0.

## 4. Scope and evidence

Original source q=0, 0<lambda<=1/8, k=mu-4/lambda integral,
N=m*lambda in [128,208], pivot u in [1/2,1].
This is the same shifted saddle as #322/#329/#335. The interval
diagnostic uses exact Fraction arithmetic, inherited omitted-level
paddings and domination of #149/#322, angular bounds of #335,
the new joint Gaussian inequality, and recovered reserve.
No acceptance decision uses a floating point value. Run the companion
script over u-cell batches 0..32, 32..64, 64..96, 96..128:
    
    python joint-gaussian-recovered-damping.py 128 208 128 8 0 32 6
    python joint-gaussian-recovered-damping.py 128 208 128 8 32 64 6
    python joint-gaussian-recovered-damping.py 128 208 128 8 64 96 6
    python joint-gaussian-recovered-damping.py 128 208 128 8 96 128 6

The script covers closed boxes by adaptive bisection; a failed leaf is
a failed sufficient budget, not a counterexample to the conjecture.
Exact run results are reported on the PR/board. The proof obligations
remain: source path instantiation, exact shifted Gaussian Fourier
identity and integrated errors, kernel replay of every interval,
other tilt ranges and all-region terminal connection. Local Lean/Lake/gh
absent; direct Git DNS unavailable. Pinned verification and peer review
are required. Keep #314 and #1 open.
