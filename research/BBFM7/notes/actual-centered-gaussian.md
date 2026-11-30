# Actual-saddle centered Gaussian mixture and averaged damping

Status: mathematical partial-proof candidate, external exact-arithmetic scalar check only. Not a Lean theorem or resolution of #1. Depends on literal positive-core/path identities in #86/#101/#105/#126 and Fourier approaches in #139/#142/#143. Distinct from #149's prescribed shifted saddle.

## Proposed scope

Let P_m=numB(2m)=T_(2m)+(1+X)^2 C_m. Take F=P_m, (1+X)C_m or C_m, respectively q=0,1,2. Tilt by exp(-lambda), 0<lambda<=1/8, N=m*lambda in [288,8192]. Let h be the normalized tilted coefficient law and k its actual mean, when integral. The candidate conclusion is 1-h(k-1)h(k+1)/h(k)^2 >= 1/(200 V) >= 1/(200 m^2), with V the unmerged reference variance. At N=288 the actual mean is at least c-9m; for m>=65536 the region overlaps the N>=4096 reference-saddle band in #142. The central shoulder, finite bridge and complete kernel proof remain open.

## Centered moment bound

In the actual path model put w_i=2^i, m_i=floor(m/w_i), l_i=m_i-j_i, t_i=lambda*w_i, p_i=(1+exp(t_i))^-1, v_i=p_i(1-p_i), r_i=1-2v_i. The tilted weight is proportional to the product of r_i^l_i. Each group consists of two stride-w_i bits or one stride-2w_i bit. For the core, restrict j_0>=1 and remove q unit bits; the tilt factor of the deletion is constant across paths.

Write l_i=a_i+e_i, a_i=max(0,ceil((l_(i-1)-b_i)/2)), b_i=m_(i-1)-2m_i; at level zero a_0=0. Since completion weights are nonincreasing in the lag, shifting the conditional sum proves Pr(e_i>=s+t|past)<=r_i^t Pr(e_i>=s|past), also unconditionally. Hence E e_i(e_i-1)/2 <= r_i/(1-r_i) E e_i by double tail summation. With X_i=p_i l_i, Y_i=p_i e_i,

    E Y_i<=1/2,
    E Y_i^2<=2 A_i E Y_i,
    A_i=(1+r_i)/(4(1-p_i))=1/2+p_i^2/(2(1-p_i)),
    sd(Y_i)<=A_i.

The rounding term has interval length 1/2 for fixed b_i; its centered L2 norm is <=1/4. Thus rho_i=p_i/(2p_(i-1))<=1/2 gives

    sd(X_i)<=rho_i sd(X_(i-1))+p_i/4+A_i,
    E X_i<=rho_i E X_(i-1)+p_i/2+1/2.

Use global bounds sd<=2, mean<=3/2, and deterministic interval bounds sd<=m_i p_i/2, mean<=m_i p_i. No lag independence assumed. Conditional Pr(Y_i>y|past)<=exp(-2(1-p_i)y) gives E exp(a Y_i)|past <= (1-a/(2(1-p_i)))^-1 for positive denominator; recursion gives E exp(h X_i)<=exp(9h/2) for 0<=h<=1/2.

## Gaussian mixture rather than absolute phase loss

Set L=1/lambda, mu_ref=sum 2m_i w_i p_i, V=sum 2m_i w_i^2 v_i. The path mean is mu_ref-q*p_0-sum 2w_i(p_i-p_(i+1))l_i. Center at its expectation; delta is the conditional mean minus actual mean. Bound ||delta||_2 <= L A and E(V_path-V)_+ <= L^2 D with

    A=sum 2t_i(1-p_(i+1)/p_i) sd(X_i),
    D=sum 2t_i^2 max(0,2v_(i+1)/p_i-(1-p_i)) E X_i.

Let v_lo<=V/(N L^2)<=v_hi and a=V_path/V>=a_min. Use the minimum group variance (two bits vs one merged bit), charging q deleted unit bits separately. At s=theta sqrt(V), d=delta/sqrt(V), the exact conditional Gaussian curvature integral is

    integral_0^infty s^2 exp(-a s^2/2) cos(ds) ds
      = sqrt(pi/2) a^(-3/2) (1-d^2/a) exp(-d^2/(2a)).

H(z)=(1-z)exp(-z/2), continued constantly for z>=3, is convex nonincreasing and below the original function. Weighted Jensen with weights a^(-3/2) yields lower bound

    base=1-3D/(2 v_lo N),
    WZ=A^2/(a_min^(5/2) v_lo N),
    G=(6/5) base (1-WZ/base) exp(-WZ/(2base)),

when base>0 and WZ/base<1. This keeps actual conditional variance and phase until after integration.

## Bernoulli and averaged damping estimates

For centered Bernoulli characteristic factor f with p<=1/2 and v=p(1-p),

    |Im f(x)|<=v(1-2p)|x|^3/6,
    |Re f(x)-exp(-vx^2/2)|<=v x^4/24.

The first uses the difference of sinc functions, represented by integrated cosines, and |cos u-cos v|<=|u^2-v^2|/2. The second compares the two nonnegative remainders above 1-vx^2/2: they are bounded by v(1-3v)x^4/24 and 3v^2 x^4/24. Define B=sum t_i^2 max(2v_i(1-2p_i),8v_(i+1)(1-2p_(i+1))), C=sum t_i^3 max(2v_i,16v_(i+1)). Telescoping via real parts, then matching Gaussians, leaves at most two omitted factors. A retained-product envelope R gives averaged real error bounded by

    E R * (C*s^4/(24 v_lo^2 N)+B^2*s^6/(72 v_lo^3 N))
      +sqrt(E R^2)*A*B*s^4/(6 v_lo^2 N).

The last term is Cauchy-Schwarz for the phase cross term. For x=t_i*s/sqrt(V/L^2) take g1=max(0,1-x^2/24)^2, g2=max(0,1-x^2/6)^2. Pair and merged exponent lower bounds are v_i*x^2*g1 and 2v_(i+1)*x^2*g2. Use levels j=-3..6 around u=largest dyadic <=L divided by L. Charge omissions and deletions 6L^2/5 in variance units using t^2v(t)<=4/e^2. The deterministic envelope uses group minima. For each cut J=2,3,4, use pair exponent at j<=J and pay random loss loss_j X_j, with loss_j=(s^2/(V/L^2))*t_j^2 max(0,1-p_j-2v_(j+1)g2/p_j). For power r=1,2 propagate tau_j=r*loss_j+rho_(j+1)*tau_(j+1) backwards; pay each conditional MGF factor and drift tau_j*p_j/2, then exp(9h/2) for remaining h<=1/2. Discard invalid cuts. Take the minimum of these and the deterministic envelope separately for E R and E R^2.

## Certificate and remaining analytic verification

Companion C++17 uses signed 128-bit fixed-point scale 2^44, directed rounding and checked products. Exponential enclosures are (1-x/2^16)_+^(2^16)<=exp(-x)<=(1+x/2^16)^(-2^16). 64 closed phase boxes, 16 N-boxes per octave, 256 frequency boxes on [0,16]. Upper sums use j=-12..6, charging lower dyadic tails by geometric series and upper tails by p(t)<=exp(-t), t>=64, N<=8192. Lower sums use only actual guaranteed levels -3..6 and m_i>= (N/t_i)(1-t_i/N). The checker verifies v_lo>=1, v_hi<=3/2, a_min>=3/5, retained low-variance fraction>=3/10 and G-E>3/50 with E the upper rectangle integral of the error times s^2.

For 16<=s<=sqrt(V)/w*, low-level damping gives exp(-5s^2/48), and the Gaussian mixture is bounded by exp(-3s^2/10). For 1/w*<=theta<=1 choose largest dyadic w<=1/theta, with theta*w>1/2. Pair/merged damping >=(theta*w)^2/8 per group, hence characteristic modulus <=exp(-m theta/20). For 1<=theta<=pi, except on l_0>m/2 at least m-2 unit bits remain; tail ratio gives probability <=(5/8)^(m/2). Average modulus <=2 exp(-m theta/64). These bounds justify the tail budget in the code. The discrete curvature multiplier 2V(1-cos(s/sqrt(V))) differs from s^2 by <=s^4/(12V). Apply correction to Gaussian and upper multiplier to comparison error. With V>=288*64, grid budget <1/1000. Fourier inversion gives d'=pi V^(3/2)(2h(k)-h(k-1)-h(k+1))>49/1000; density b'=pi sqrt(V) h(k)<4 from the absolute damping bound. AM-GM yields relative Turan margin >=d'/(2Vb')>1/(200V). V<=m^2 by dyadic sum.

At N=288 reference center deficit divided by m is <=sum_(j>=0) tanh(288*2^(-j)/2); code bounds this and expected lag shift /m jointly by 8.9. The q-bit deletion costs <=1, so mean>=c-9m. Actual mean decreases continuously with lambda; at N=8192 it is <= the reference mean there, ensuring overlap with #142.

Executed command (assertions enabled):

    g++ -O2 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=undefined BBFM7_phase_certificate.cpp -o /tmp/bbfm7_phase_certificate
    /tmp/bbfm7_phase_certificate

Output:
    Fourier tail <= 0.007736 grid error <= 8.37245e-05
    reference deficit <= 8.85119 lag deficit <= 0.037075
    PASS cells=4992 frequency cells=1277952 Gaussian minus error >=0.0603975 min a=0.640594 min low variance=0.304582

A coarser sufficient budget at N=272 failed; not a coefficient counterexample. Arithmetic checks are not Lean proofs; analytic reductions and continuous interval arithmetic still need peer review and kernel formalization. No local Lean/Lake/gh; direct git failed DNS. Do not close #1 or treat note-only CI as verification. Remaining: central shoulder, finite bridge, kernel proof, exact terminal theorem.