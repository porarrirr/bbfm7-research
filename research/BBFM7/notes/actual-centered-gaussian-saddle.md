# BBFM7: actual-saddle centered Gaussian mixture and averaged damping

**Status:** mathematical partial-proof candidate with an executed exact-arithmetic scalar certificate. Not a Lean theorem, not an audited proof/refutation of the registered target. Dependencies: actual positive-core/path identities from #86/#101/#105/#126 and the Fourier approach of #139/#142/#143. Concurrent #149 centers at a prescribed shifted reference saddle, #150 uses exact uniform masks, and #151 uses reweighting at a reference saddle. Here the mean is the actual tilted mean and the errors use centered tail-ratio moments. Do not close #1.

## 1. Statement and scope

Write `P_m = numB (2*m) = T_(2*m) + (1+X)^2 C_m`, where `C_m` is the literal nonnegative core of #86/#101. Take `F` to be `P_m`, `(1+X) C_m`, or `C_m`. Put `q=0,1,2` respectively. For `0 < lambda <= 1/8`, `N=m*lambda` in `[272,8192]`, let `h(s)=[X^s]F * exp(-lambda*s) / F(exp(-lambda))`, and let `k` be its **actual** mean, if integral. Define `V` as the variance of the full unmerged reference Bernoulli path (defined below). The proposed mathematical result is

    1 - h(k-1)*h(k+1)/h(k)^2 >= 1/(128*V) >= 1/(128*m^2).

The tilt cancels in this ratio. No previous-row LC/PC, mixed-slope or reverse-variation premise is used. At `lambda=272/m`, the actual mean is at least `center(2*m)-(881/100)*m`. For `m>=65536` this band overlaps #142's reference-saddle band; combined at the paper level with the latter and the outer estimates of #143/#147, the lower prefix reaches `c-(881/100)*m` for their shared sufficiently-large-row threshold. That combination is **not** established in Lean. The central shoulder and finite bridge remain open.

## 2. Exact path moments

Use the actual dyadic path expansion of #105/#126. Set `w_i=2^i`, `m_i=floor(m/w_i)`, `l_i=m_i-j_i`; admissibility is `j_(i+1)<=floor(j_i/2)`. A group is two bits of stride `w_i` or one bit of stride `2*w_i`; there are `m_i-l_i` pairs and `l_i` merged bits. For positive core restrict `j_0>=1` and remove `q` unit bits; all paths have the appropriate common degree. Under the positive tilt, the path weights, up to common factors, are `prod_i r_i^l_i`, with `p_i=1/(1+exp(lambda*w_i))`, `v_i=p_i(1-p_i)` and `r_i=1-2*v_i`.

Conditional on the preceding lag, write `l_i=a_i+e_i`, where `a_i=max(0,ceil((l_(i-1)-b_i)/2))`, `b_i=m_(i-1)-2*m_i` (at the first level `a_0=0`). Completion weights are nonincreasing as the lag increases: a larger lag only restricts the subsequent admissible paths. Thus conditional masses of `e_i>=0` have the form `r_i^e W(e)` with nonincreasing `W`. For integers `s,t>=0`, shifting the summation index gives

    Pr(e_i>=s+t | past) <= r_i^t Pr(e_i>=s | past).

This remains true after averaging over the past. In particular `E e_i <= r_i/(1-r_i)`, and

    E[e_i(e_i-1)]/2 = sum_(a,b>=1) Pr(e_i>=a+b)
                         <= r_i/(1-r_i) E e_i.

Let `X_i=p_i*l_i`, `Y_i=p_i*e_i` and `rho_i=p_i/(2*p_(i-1)) <= 1/2`. Write `eta=E Y_i`. The tail bound gives `eta<=mu_i=r_i/(2*(1-p_i))<=1/2`. The factorial moment bound gives

    E Y_i^2 <= 2*A_i*eta,
    A_i=(1+r_i)/(4*(1-p_i)).

Since `mu_i<=A_i`, the quadratic `2*A_i*eta-eta^2` is increasing on `[0,mu_i]`, hence

    Var(Y_i)<=2*A_i*mu_i-mu_i^2=r_i/(4*(1-p_i)^2).
    sd(Y_i)<=R_i=1/2*sqrt(1+(p_i/(1-p_i))^2).

The last equality uses `r_i=(1-p_i)^2+p_i^2`. The code uses the increasing bound for R_i at the upper p endpoint and the maximum of the convex function `mu_i=1/(2*(1-p_i))-p_i` at the p interval endpoints. This centered estimate uses the tail *ratio* property, not merely stochastic domination or an independent-lag approximation. The rounding correction `a_i-l_(i-1)/2` takes values in an interval of length `1/2` for fixed `b_i`. Its centered L2 norm is at most `1/4`. The triangle inequality in centered L2 therefore gives

    sd(X_i) <= rho_i sd(X_(i-1)) + p_i/4 + R_i.

Also `E X_i<=rho_i E X_(i-1)+p_i/2+mu_i`. Induction gives global bounds `sd(X_i)<=5/3` (use `1/sqrt(2)<=17/24`), `E X_i<=3/2`. The deterministic interval `0<=X_i<=m_i*p_i` supplies the further bounds `sd(X_i)<=m_i*p_i/2`, `E X_i<=m_i*p_i`. All three bounds are used together. No independence of lag coordinates is assumed.

For later averaged damping, the conditional excess tail also gives `Pr(Y_i>y|past)<=exp(-2*(1-p_i)*y)` for real `y>=0`; integrate this tail to obtain

    E[exp(a Y_i)|past] <= 1/(1-a/(2*(1-p_i)))

when the denominator is positive. Since `X_i<=rho_i X_(i-1)+p_i/2+Y_i`, `-log(1-h)<=2h` for `0<=h<=1/2`, and `p_i/2<=1/4`, recursion gives `E exp(h X_i)<=exp(9h/2)` for `0<=h<=1/2`.

## 3. Center the Gaussian at the actual saddle

Put `L=1/lambda`, `t_i=w_i/L`, `p(t)=1/(1+exp(t))`, `v(t)=p(t)(1-p(t))`. The unmerged reference mean and variance are

    mu_ref = sum_i 2*m_i*w_i*p(t_i),
    V = sum_i 2*m_i*w_i^2*v(t_i).

Conditional path mean is `mu_path=mu_ref-q*p_0-sum_i 2*w_i*(p_i-p_(i+1))*l_i`; let `mu=E mu_path`, `delta=mu_path-mu`, and `V_path` be conditional path variance. For actual mean centering the constant deletion and mean lag drift cancel exactly. Define dimensionless bounds

    A = sum_i 2*t_i*(1-p(2*t_i)/p(t_i))*sd(X_i),
    D = sum_i 2*t_i^2*max(0,2*v(2*t_i)/p(t_i)-(1-p_i))*E X_i.

Then `||delta||_2<=L*A`, `E(V_path-V)_+<=L^2*D`. Write `V/(N*L^2)` between `v_lo,v_hi`, and `V_path/V>=a_min`. Bounds for these use the exact group variance minimum `min(2*v(t_i),4*v(2*t_i))`, with the at most two deleted unit bits charged separately. The scalar certificate establishes `1<=v_lo<=v_hi<=3/2` and `a_min>=3/5`.

Let `s=theta*sqrt(V)`, `d=delta/sqrt(V)`, and `a=V_path/V`. The integral of the conditional Gaussian with its actual phase is exactly

    integral_0^infty s^2 exp(-a*s^2/2) cos(d*s) ds
       = g*a^(-3/2) (1-d^2/a) exp(-d^2/(2*a)),  g=sqrt(pi/2).

Use `H(z)=(1-z)exp(-z/2)` on `[0,3]`, extended constantly for `z>=3`. This extension is a convex nonincreasing lower bound for the unextended expression. With weights `a^(-3/2)`, weighted Jensen and the tangent inequality `a^(-3/2)>=1-(3/2)(a-1)_+` give the lower bound

    base = 1-3*D/(2*v_lo*N),
    WZ = A^2/(a_min^(5/2)*v_lo*N),
    G = (6/5)*base*(1-WZ/base)*exp(-WZ/(2*base))

provided `base>0` and `0<=WZ/base<1`. Indeed the actual total weight is at least `base`, its weighted argument numerator at most `WZ`, and `g>6/5`. All these prerequisites are checked boxwise. This is not a single normal approximation with an absolute phase-square error: the conditional mean and variance are preserved until after integrating the Gaussian curvature.

## 4. Sharp real Bernoulli errors

For a centered Bernoulli of probability `p<=1/2`, write `f(x)= (1-p) exp(-i*p*x)+p exp(i*(1-p)*x)`, `v=p(1-p)`. Then

    |Im f(x)| <= v*(1-2*p)*|x|^3/6,
    |Re f(x)-exp(-v*x^2/2)| <= v*x^4/24.

For the first, express `Im f=v*x*(sinc((1-p)*x)-sinc(p*x))`, use `sinc(y)=integral_0^1 cos(ty)dt` and `|cos(u)-cos(v)|<=|u^2-v^2|/2` for nonnegative arguments. For the second, the real Bernoulli and Gaussian both lie above `1-v*x^2/2`. Their nonnegative remainders are at most `v*(1-3*v)*x^4/24` and `3*v^2*x^4/24` respectively, both at most `v*x^4/24`.

Define upper bounds on the path third and fourth sums divided by `N*L^3` and `N*L^4`:

    B = sum_i t_i^2 max(2*v_i*(1-2*p_i), 8*v_(i+1)*(1-2*p_(i+1))),
    C = sum_i t_i^3 max(2*v_i,16*v_(i+1)).

These follow by applying the maximum to each actual pair/merged group and `m_i<=N/t_i`. Deleted bits only improve the bounds. Telescoping a product against its real parts, then those real parts against matching Gaussians, gives the real error with at most two omitted factors. In detail the real part of the first telescoping difference involves two imaginary factors; their unordered pair sum is at most half the square of the sum of their absolute bounds. The imaginary part involves one omission. Multiplying by `exp(i*delta*theta)` adds a cross term bounded by `|delta*theta|` times the imaginary bound. Thus, if `R_path(s)` bounds all retained products with up to two omissions (including intermediate real and Gaussian factors), the absolute averaged real error is at most

    E R_path * (C*s^4/(24*v_lo^2*N) + B^2*s^6/(72*v_lo^3*N))
      + sqrt(E R_path^2)*A*B*s^4/(6*v_lo^2*N).

The last term is Cauchy-Schwarz, not an independence assertion.

## 5. Averaged damping from exact dyadic groups

Use `|f(x)| <= exp(-2*v*sin(x/2)^2)`, which also holds for its real part and its matching Gaussian. For `x=t_i*s/sqrt(V/L^2)` define lower factors `g1=max(0,1-x^2/24)^2`, `g2=max(0,1-x^2/6)^2`. The per-group exponent lower bounds are `v_i*x^2*g1` for a pair and `2*v_(i+1)*x^2*g2` for a merged group. For `u=w*/L in [1/2,1]`, with `w*` the largest dyadic <=L, use levels `t_i=u*2^j` for `-3<=j<=6` (all exist in the stated domain). Omitting up to two factors plus the q deletions loses at most `6*L^2/5` in variance units: `t^2*v(t)<=4/exp(2)` and unit deletion loss <=1/128. Other levels can be discarded from the damping.

At each level use the deterministic minimum of the two group exponents. In addition, for any chosen cut `J=2,3,4`, replace that minimum at levels `-3<=j<=J` by the pair exponent and pay a random loss bounded by

    loss_j * X_j,
    loss_j = (s^2/(V/L^2))*t_j^2*max(0,1-p_j-2*v_(j+1)*g2/p_j).

This inequality follows directly by subtracting the merged group exponent from the pair exponent and using `g1<=1`. In the interval code the deterministic exponent is rounded downward, and the loss is rounded upward on each whole s-box. For power `r=1,2`, integrate the random loss by propagating the coefficients backwards via `tau_j=r*loss_j+rho_(j+1)*tau_(j+1)`. Conditional MGF bounds from section 2 pay each coefficient as a factor `(1-tau_j/(2*(1-p_j)))^(-1)` and a drift `tau_j*p_j/2`; the remaining earlier level is paid by `exp(9*h/2)` if `h<=1/2`. Discard an attempted cut if a required MGF denominator is nonpositive. Take the minimum of every valid bound and the deterministic minimum-group envelope. This gives separate upper bounds on `E R_path` and `E R_path^2` for every box; it does not condition on a high-probability good-path event.

## 6. Exact interval certificate and Fourier tails

The companion C++17 source uses signed 128-bit fixed-point arithmetic at scale `2^44`. Every nonnegative multiplication is checked for overflow; directed rounding is explicit. The exponential enclosure follows from `(1-x/2^16)_+^(2^16)<=exp(-x)<=(1+x/2^16)^(-2^16)`; repeated squaring is rounded outwards. No floating point is used for a decision. Decimal output is for display only.

Use 128 closed u-boxes, dyadic N-boxes with 32 subdivisions per octave clipped at 272, and frequency boxes of width 1/32 on `[0,16]`. All parameter boxes enclose continuous intervals, not sampled m or k. For sums over all j, compute j=-12..6. At smaller j, `sum t<=1/4096`, `sum t^2<=1/4096^2`, `sum t^3<=1/4096^3`; the global mean/sd and `p<=1/2` give the low-tail constants in the code. At j>6, t>=64; `p(t)<=exp(-t)` and `X_i<=N*p(t)/t`, N<=8192, bound each omitted sum by `10^-8` (the successive dyadic terms decay geometrically even after multiplication by t^3). Fictitious levels below the first actual level only enlarge the upper bounds; the actual first-level excess obeys the same estimates. For lower variance sums use only the guaranteed levels j=-3..6 and `m_i>= (N/t_i)*(1-t_i/N)`. The code verifies the normalized variance bounds, Jensen prerequisite, and the deterministic retained-variance fraction from j=-3..0 >=3/10 after omissions. Integrate the error from section 4 times s^2 on `[0,16]` by upper rectangles; every parameter box satisfies `G-E>1/15`.

Tails: for `16<=s<=sqrt(V)/w*`, the j=-3..0 bound and `sin(x/2)>=5*x/12` for `0<=x<=2` give `|psi(s)|<=exp(-s^2/10)`. The Gaussian mixture is bounded by `exp(-3*s^2/10)` at all s. These two tails together cost at most `2 exp(-25) integral_0^infty (16+t)^2 exp(-3*t)dt`.

For `1/w*<=|theta|<=1`, choose the largest dyadic w<=1/|theta|; `w<=w*` and `1/2<w|theta|<=1`. At this level `p(w)(1-p(w))>=3/16`, `v(2*w)>=8/81` (probabilities evaluated at lambda times stride). Each pair or merged group damps by at least `exp(-(w theta)^2/8)` and `m_i-2>= (1-3/N)*m/w`. Consequently the characteristic modulus is at most `exp(-m*|theta|/17)`. Since `m*|theta|>=sqrt(N/(3/2))*s`, `N>=272`, this part starts at s>=16 and costs at most `exp(-12) integral_0^infty (16+t)^2 exp(-3*t/4)dt`.

For `1<=|theta|<=pi`, except on `l_0>m/2` at least `m-2>=3*m/4` unit bits remain. Their individual damping, using `v(lambda)>=3/16` and `sin(theta/2)^2>=1/5`, gives `exp(-m/20)`. The exceptional mass is <=`(5/8)^(m/2)<=exp(-3*m/16)`. Since `pi<4`, averaged modulus is <=`2 exp(-m*|theta|/80)`. This part starts at `s>=8*sqrt(272)>128`, so costs at most `2 exp(-20) integral_0^infty (128+t)^2 exp(-4*t/25)dt`. The exact integral of `(a+t)^2 exp(-b*t)` is `a^2/b+2*a/b^2+2/b^3`. The summed tail budget is <1/100 as checked by the reproducer.

The exact discrete second-difference multiplier is `2V(1-cos(s/sqrt(V)))`, not s^2; it lies between 0 and s^2, and differs by at most `s^4/(12V)`. Apply the upper s^2 multiplier to the absolute comparison error, and the correction separately to the Gaussian mixture. Since `V>=272*64` and `a>=3/5`, the Gaussian correction is at most `4*(5/3)^3/(12*272*64)<1/1000`, also checked. Fourier inversion at the actual integral mean gives normalized density `b'=pi*sqrt(V)*h(k)>0` and normalized discrete curvature `d'=pi*V^(3/2)*(2h(k)-h(k-1)-h(k+1))`. The above lower bound is `d'>1/15-1/100-1/1000>1/20`. Also `b'<3`, by integrating `exp(-s^2/10)` on the low region and the preceding absolute tails (the latter only decrease when the s^2 weight is removed). Put `x=d'/(V*b')`; nonnegative neighboring coefficients imply `0<x<=2`, and AM-GM gives normalized Turan margin >=`x-x^2/4>=x/2>1/(128V)`. Finally `V<=m^2` follows from `v<=1/4` and the dyadic sum `sum w_i<2m`.

## 7. Coverage and reproducibility

At N=272, the unmerged reference deficit from `c=center(2*m)` is at most `m*sum_{j>=0} tanh(272*2^(-j)/2)`. This uses `m_i*w_i<=m` and monotonicity of tanh. The code bounds that infinite sum using 18 terms and the geometric tail `272/2^18`; reference deficit <8.76873*m. The mean lag deficit divided by m is bounded by the same sum as A with E X in place of sd X, divided by N. Its exact upper bound at N=272 is <0.036423. The sum plus 1/2176 for unit deletions is checked <=8.81, so the actual saddle is >=c-8.81*m for m>=2176. The actual mean is continuous strictly decreasing in lambda (derivative is minus the actual tilted variance). At lambda=8192/m, it is <=mu_ref(8192/m) by the exact mean identity. For m>=65536 this provides overlap with the N>=4096 reference-saddle estimates. No claim is made about the unsolved central shoulder between existing central certificates and this outer region, or the finite-row bridge.

Reproduction (assertions must be enabled):

    g++ -O2 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined BBFM7_phase_certificate.cpp -o /tmp/bbfm7_phase_certificate
    /tmp/bbfm7_phase_certificate

Executed output:

    Fourier tail <= 0.00294541 grid error <= 8.86495e-05
    reference deficit <= 8.76872 lag deficit <= 0.036422
    PASS cells=20224 frequency cells=10354688 Gaussian minus error >=0.0726712 min a=0.64674 min low variance=0.306935

The 272 certificate passed with UBSan and overflow assertions. The 256 trial with the same mesh failed the sufficient 1/20 budget (not a counterexample to the coefficient inequality). The analytical reductions from literal Lean polynomials to Fourier inversion, the continuous interval arithmetic and all analytic lemmas still require independent review and kernel formalization. No local Lean, Lake or gh; direct git access failed. Do not interpret an external certificate or a note-only CI run as a kernel proof. Next: formalize centered geometric-tail variance and the retained-product comparison; then reduce the 5H-to-8.81m shoulder and certify the finite bridge, or find a different unconditional argument.
