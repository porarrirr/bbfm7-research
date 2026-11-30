# BBFM7: actual-saddle centered Gaussian mixture and averaged damping

Status: mathematical partial-proof candidate with executed external exact-arithmetic scalar certificate. NOT a Lean theorem, NOT a terminal proof/refutation. Do not close #1. Dependencies: actual path and core identities from #86/#101/#105/#126; Fourier framework #139/#142/#143. #149 uses a prescribed shifted reference saddle, #150 uniform masks, #151 reference-saddle reweighting. Here we use the actual tilted mean and centered tail-ratio moments.

## Candidate

Write P_m=numB(2m)=T_(2m)+(1+X)^2 C_m with the literal positive core C_m. Let F=P_m, (1+X) C_m, or C_m, and q=0,1,2 respectively. For 0<lambda<=1/8, N=m lambda in [272,8192], and h(k)=[X^k]F exp(-lambda*k)/F(exp(-lambda)), at an integral actual tilted mean k the proposed bound is

    1-h(k-1)h(k+1)/h(k)^2 >= 1/(128 V) >= 1/(128 m^2),

where V is the full unmerged reference path variance. No previous-row LC/PC, mixed-slope or reverse-variation premise. At lambda=272/m the actual mean is >=c-8.81m, c=center(2m). For m>=65536, overlap at N=8192 with #142's reference-saddle region. Paper-level combination with #142/#143/#147 would leave the central shoulder and finite bridge; none of this combination is certified in Lean.

## Actual path and centered moment estimate

Set w_i=2^i, m_i=floor(m/w_i), l_i=m_i-j_i, j_(i+1)<=floor(j_i/2). A group is two independent Bernoulli bits of stride w_i or one of stride 2w_i; there are m_i-l_i pairs and l_i merged bits. For the positive core require j_0>=1 and remove q unit bits. Put p_i=1/(1+exp(lambda*w_i)), v_i=p_i(1-p_i), r_i=1-2v_i. Tilted path probabilities are proportional to prod_i r_i^l_i.

Conditionally on the previous lags, l_i=a_i+e_i, a_i=max(0,ceil((l_(i-1)-b_i)/2)), b_i=m_(i-1)-2m_i, a_0=0. Completion weight W(e) is nonincreasing since increasing the lag restricts all subsequent admissible paths. Thus from the conditional masses proportional to r_i^e W(e),

    Pr(e_i>=s+t | past) <= r_i^t Pr(e_i>=s | past).

This survives averaging. Consequently E e_i<=r_i/(1-r_i) and E[e_i(e_i-1)]/2<=r_i E e_i/(1-r_i), by summing the tail-ratio inequality for s,t>=1.

Let X_i=p_i*l_i, Y_i=p_i*e_i, rho_i=p_i/(2p_(i-1))<=1/2. Put eta=E Y_i and mu_i=p_i*r_i/(1-r_i)=1/(2(1-p_i))-p_i<=1/2. Then eta<=mu_i and E Y_i^2 <= 2A_i eta where A_i=(1+r_i)/(4(1-p_i)). Since mu_i<=A_i, the quadratic 2A_i eta-eta^2 increases on [0,mu_i], proving

    Var(Y_i)<=r_i/(4(1-p_i)^2)
    sd(Y_i)<=R_i=(1+(p_i/(1-p_i))^2)^(1/2)/2.

The rounding difference a_i-l_(i-1)/2 lies in a fixed interval of length 1/2. Its centered L2 norm is <=1/4. Minkowski yields

    sd(X_i)<=rho_i sd(X_(i-1))+p_i/4+R_i
    E X_i<=rho_i E X_(i-1)+p_i/2+mu_i.

Inductively sd(X_i)<=5/3 (R_i<=17/24) and E X_i<=3/2. Also 0<=X_i<=m_i p_i gives sd<=m_i p_i/2 and mean<=m_i p_i. The code takes the minimum of these and the recursions. It uses the upper endpoint for R_i and maximum of the two endpoints for the convex function mu_i. No independence of lag coordinates is assumed.

For the damping estimate, Pr(Y_i>y|past)<=exp(-2(1-p_i)y) and hence E exp(aY_i)|past <= 1/(1-a/(2(1-p_i))) for a<2(1-p_i). Using X_i<=rho_i X_(i-1)+p_i/2+Y_i and -log(1-h)<=2h for h<=1/2 yields E exp(h X_i)<=exp(9h/2) for 0<=h<=1/2.

## Integrate each conditional Gaussian before taking expectation

Let L=1/lambda, t_i=w_i/L, p(t)=1/(1+exp(t)), v(t)=p(t)(1-p(t)). Reference mu_ref=sum_i 2m_i w_i p_i and V=sum_i 2m_i w_i^2 v_i. Conditional path mean equals mu_ref-q p_0-sum_i 2w_i(p_i-p_(i+1))l_i. Let mu=E mu_path, delta=mu_path-mu, V_path be the conditional variance. Centering at mu removes the deterministic and mean lag shifts. Define

    A=sum_i 2t_i(1-p(2t_i)/p(t_i))*sd(X_i)
    D=sum_i 2t_i^2 max(0,2v(2t_i)/p_i-(1-p_i))*E X_i.

Then ||delta||_2<=L A, E(V_path-V)_+<=L^2 D. Write v_lo<=V/(N L^2)<=v_hi and a_min<=V_path/V; use the group variance minimum min(2v_i,4v_(i+1)), less the q deleted unit variances. The certificate checks v_lo>=1, v_hi<=3/2, a_min>=3/5.

Let s=theta sqrt(V), d=delta/sqrt(V), a=V_path/V. The conditional Gaussian's phase is retained until its exact curvature integral,

    int_0^infty s^2 exp(-a s^2/2) cos(d s) ds
       = sqrt(pi/2) a^(-3/2) (1-d^2/a) exp(-d^2/(2a)).

The function H(z)=(1-z)exp(-z/2) on [0,3], extended constantly for z>=3, is a convex nonincreasing lower bound for the unextended expression. Weighted Jensen with weights a^(-3/2), and a^(-3/2)>=1-(3/2)(a-1)_+, give a lower bound

    base=1-3D/(2 v_lo N)
    WZ=A^2/(a_min^(5/2) v_lo N)
    G=(6/5) base (1-WZ/base) exp(-WZ/(2base)),

provided base>0 and WZ/base<1. Indeed the weight sum is >=base and the weighted argument numerator <=WZ. Both prerequisites are checked boxwise. This avoids subtracting an absolute mean-defect-square error from the Gaussian curvature.

## Centered Bernoulli comparison

For centered Bernoulli f(x)=(1-p)exp(-ipx)+p exp(i(1-p)x), v=p(1-p), p<=1/2,

    |Im f(x)|<=v(1-2p)|x|^3/6
    |Re f(x)-exp(-v x^2/2)|<=v x^4/24.

The imaginary bound follows from v x [sinc((1-p)x)-sinc(px)] and sinc(y)=int_0^1 cos(ty)dt, using |cos(u)-cos(v)|<=|u^2-v^2|/2. For the real bound, both expressions have nonnegative remainder above 1-v x^2/2, at most v(1-3v)x^4/24 and 3v^2 x^4/24 respectively.

Let B=sum_i t_i^2 max(2v_i(1-2p_i),8v_(i+1)(1-2p_(i+1))) and C=sum_i t_i^3 max(2v_i,16v_(i+1)); these bound the third and fourth error sums normalized by N L^3 and N L^4. Telescope the product against its real parts and then against matching Gaussians. Real error from imaginary factors requires at least two omitted factors, with unordered pair sum bounded by half the square of the individual sum. The conditional phase adds a cross term bounded by |delta theta| times the one-omission imaginary error. If R_path(s) bounds the retained products (up to two omissions), Cauchy-Schwarz gives the averaged real comparison error

    E R_path*(C s^4/(24 v_lo^2 N)+B^2 s^6/(72 v_lo^3 N))
      + sqrt(E R_path^2)*A B s^4/(6 v_lo^2 N).

## Average the damping, not only a good-path event

Every retained Bernoulli, its real part, and its matching Gaussian obey the modulus envelope exp(-2v sin(x/2)^2). For x=t_i*s/sqrt(V/L^2) set g1=(max(0,1-x^2/24))^2, g2=(max(0,1-x^2/6))^2. Per-group exponent lower bounds are v_i*x^2*g1 and 2v_(i+1)*x^2*g2. Write u=w*/L in [1/2,1] for w* the largest dyadic <=L. Levels t=u*2^j, -3<=j<=6, all exist. Two omitted factors and q deletions lose <=6L^2/5 in variance units, since t^2 v(t)<=4/e^2 and deleted unit variance <=L^2/128.

Use deterministic minimum group exponents. For a chosen cut J=2,3,4, upgrade the levels -3<=j<=J to pair exponents with random loss <=loss_j X_j, where

    loss_j=s^2/(V/L^2)*t_j^2*max(0,1-p_j-2v_(j+1)g2/p_j).

Subtracting the merged exponent from the pair exponent and using g1<=1 gives this loss. For powers r=1,2 propagate tau_j=r loss_j+rho_(j+1) tau_(j+1) backwards, conditioning with the above MGF bounds. Each level costs (1-tau_j/(2(1-p_j)))^(-1) and exp(tau_j p_j/2); the earlier boundary is bounded by exp(9h/2) if h<=1/2. Discard cuts with invalid denominators. Take the minimum with the deterministic envelope separately for E R_path and E R_path^2. This works without independent lags or a rare-path phase-error bound.

## External arithmetic and tails

The accompanying C++17 reproducer uses fixed point 2^44, directed integer rounding, checked signed 128-bit multiplication, and exponential enclosures by repeated squaring of (1-x/2^16)_+ and (1+x/2^16)^(-1). It partitions continuous u into 128 closed boxes, N into dyadic boxes with 32 subdivisions per octave clipped at 272, frequency [0,16] into boxes of width 1/32. It integrates the error times s^2 by upper rectangles.

For global upper sums compute j=-12..6 and add tails: low sum t<=1/4096, sum t^2<=1/4096^2, sum t^3<=1/4096^3, use the global moment caps. For high j>6, t>=64, p(t)<=exp(-t), X_i<=N p_i/t_i, N<=8192, each omitted sum <10^-8. Fictitious fine levels enlarge the upper bounds; the initial actual excess obeys the same estimates. Lower sums use only guaranteed j=-3..6 and m_i>=N/t_i-1.

The code checks G-E>1/15 for each u,N box and retained deterministic variance from j=-3..0 after omissions >=0.3V. For 16<=s<=sqrt(V)/w*, the latter and sin(x/2)>=5x/12 for x<=2 give modulus <=exp(-s^2/10); Gaussian mixture <=exp(-3s^2/10). Their tail budget is 2exp(-25) int_0^infty (16+t)^2 exp(-3t)dt. For 1/w*<=|theta|<=1 choose largest dyadic w<=1/|theta|; w|theta| in (1/2,1], v(lambda*w)>=3/16, v(2lambda*w)>=8/81. Each group damps by exp(-(w theta)^2/8), and m_i-2>=(1-3/N)m/w; hence modulus <=exp(-m|theta|/17)<=exp(-3s/4), budget exp(-12) int_0^infty (16+t)^2 exp(-3t/4)dt. For 1<=|theta|<=pi, on l_0<=m/2 there are at least 3m/4 unit bits, v(lambda)>=3/16, sin(theta/2)^2>=1/5. Damping <=exp(-m/20). Exceptional probability <=(5/8)^(m/2)<=exp(-3m/16), giving <=2exp(-m|theta|/80)<=2exp(-4s/25) from s>=128. Budget 2exp(-20) int_0^infty (128+t)^2 exp(-4t/25)dt. All integrals use a^2/b+2a/b^2+2/b^3. Their sum is <1/100.

Exact Fourier multiplier is 2V(1-cos(s/sqrt(V)))<=s^2, with error <=s^4/(12V). Charge this latter error only to the Gaussian mixture: V>=272*64 and a>=3/5 give <=4(5/3)^3/(12*272*64)<1/1000. Thus actual normalized discrete curvature d'=pi V^(3/2)(2h(k)-h(k-1)-h(k+1))>1/15-1/100-1/1000>1/20. Normalized density b'=pi sqrt(V)h(k) is positive and <3 by the deterministic low-frequency envelope and absolute tails. x=d'/(V b') is in (0,2] by nonnegativity. AM-GM then yields normalized Turan margin >=x-x^2/4>=x/2>1/(128V). Finally V<=m^2 by v<=1/4, m_i w_i<=m, sum_i w_i<2m.

## Coverage

At N=272, c-mu_ref<=m sum_(j>=0)tanh(272*2^(-j)/2); the code bounds 18 terms and geometric remainder 272/2^18. The mean lag deficit/m is bounded by Am/N (replace sd(X_i) by E X_i in A). The sum plus 1/2176 for unit deletions is <=8.81, so actual mean>=c-8.81m for m>=2176. Actual tilted mean strictly decreases continuously with lambda. At lambda=8192/m it is <=mu_ref(8192/m), supplying overlap with N>=4096 reference-saddle estimates for m>=65536.

## Evidence / limitations

Executed with overflow assertions and UBSan:
    Fourier tail <= 0.00294541 grid error <= 8.86495e-05
    reference deficit <= 8.76872 lag deficit <= 0.036422
    PASS cells=20224 frequency cells=10354688 Gaussian minus error >=0.0726712 min a=0.64674 min low variance=0.306935

The earlier N=288 bound was improved using the centered geometric variance and finer mesh. N=256 trial failed the sufficient budget, not the original inequality. These are continuous scalar interval boxes, not an enumeration of finitely many polynomial rows.

The analytic argument and external certificate need independent review and Lean formalization. No local lean/lake/gh; direct git DNS failed. Connector used for the claim and documentation, not a substitute for scripts/check_research.py or kernel audit. No protected source or target edits. Next: formalize the path law and comparison, close central-to-8.81m shoulder and finite bridge. No terminal theorem or resolution claimed.
