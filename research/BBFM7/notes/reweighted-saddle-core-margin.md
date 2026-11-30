# Reweighted saddle: direct positive-core curvature on a substantially larger bulk

Status: mathematical derivation with reproducible exact rational interval checks, NOT a Lean proof of the analytic result or a terminal resolution. Refs #1, #137, #86, #105, #139, #140. No conjectural mixed-slope or signed reverse-variation bound is used. The dependency on #105 is its actual two-level source identity (head 3c5554930c84434e416e120d9f04f24dc0f4d6c6, Research verification 46429095367 successful); the identification of the core is the positive-core identity of #86. Neither dependency is silently assumed to have been merged into main.

## 1. Result and quantitative scope

For the source P_m=numB(2m) and the positive polynomials (1+X)^(2-q) C_m, q=1,2, where C_m is core m, the following argument gives at every integral full-path reference saddle mu=k:

    F[k]^2 - F[k-1] F[k+1] >= F[k]^2/(10 V) >= F[k]^2/(10 m^2).

Here z=e^(-lambda), V is the reference variance defined below, and the covered tilt regimes are:

* 0<lambda<=1, N=m lambda>=1024;
* lambda>=1, N=m z>=512;
* z<=1/256, 20<=N=m z<=512.

This improves the effective-N threshold 2^21 in #139 by changing the actual Fourier comparison, not by a wider finite coefficient scan. The margin is smaller than #139's in its own domain but still polynomially absorbable. The two new ingredients are exponential reweighting of the constrained lag law (so there is no bad-path penalty in the low-frequency estimate) and exact integration of the Gaussian phase (so the squared mean shift is not charged against a weaker Gaussian envelope).

In combination with the *mathematical*, not yet source-level Lean-certified, cubic-edge estimate of #139, the argument covers all 0<=k<=c_m-11m of the positive core when m>=1+32*42^3=2370817; reflection about c_m-1 covers the right side. The earlier explicit bulk cutoff was c_m-22m with m>=1+32*(2^23+2)^3. Thus the unbounded shoulder is narrowed and the finite-size threshold falls drastically. The intermediate shoulder after the central certificate and the finite bridge remain open. This is not a claim of global log-concavity.

## 2. Exact law and bit count

Write w_i=2^i, m_i=floor(m/w_i), d=floor(log_2 m), and let j_i range over 0<=j_i<=m_i with 2 j_(i+1)<=j_i. Iterating sourceBlock_twoLevel of #105 and the prefix-block identity gives

    P_m = sum_paths product_i (1+X^w_i)^(2j_i) (1+X^(2w_i))^(m_i-j_i).

Let ell_i=m_i-j_i. The only j_0=0 path is the all-ones block. Deleting it, then deleting q=1,2 of the unit Bernoulli factors from every remaining path, gives (1+X)^(2-q) C_m, exactly. For q=0 use all paths. At z>0 set p_i=z^w_i/(1+z^w_i), v_i=p_i(1-p_i), r_i=1-2v_i. The tilted conditional path law is proportional to product_i r_i^ell_i on the appropriate path family. The common deleted-unit normalization cancels. Conditional bits are independent. The all-j_i=m_i reference has

    c_m=sum_i m_i w_i, mu=sum_i 2m_i w_i p_i,
    V=sum_i 2m_i w_i^2 v_i <= m^2.

The bound uses sum_(w_i<=m) w_i<2m. Importantly, the actual bit count at stride w_i is at most 2m/w_i, not 4m/w_i: for i>0 it is 2j_i+ell_(i-1)<=m_(i-1), and at i=0 it is at most 2m. The final additional stride has ell_d<=m_d<=2m/w_(d+1). Deletions only improve the count.

Conditional on earlier lags, the minimal feasible lag L_i<= (ell_(i-1)+1)/2, L_0=0. The continuation weight is nonincreasing in ell_i because increasing it only shrinks the set of admissible suffixes. This is true under *any* positive product weights rho_i^ell_i, not just the original tilt. Whenever 0<rho_i<1, shifting a tail sum by s gives

    Pr(ell_i-L_i>=s | past) <= rho_i^s.

Thus conditional excess first moment <=rho_i/(1-rho_i), and L2 norm <=sqrt(rho_i(1+rho_i))/(1-rho_i). Induct with the L1/L2 triangle inequality and the deterministic cap ell_i<=m_i. The restriction j_0>=1 only lowers the first upper cap, preserving the tail argument.

## 3. Damping via a second tilt

In the small-lambda regime put L=1/lambda, N=m/L, x_i=w_i/L. In the large-lambda regimes put L=1, N=m z. Let s=theta sqrt(V). In the useful levels U where |w_i theta|<=1, a centered Bernoulli characteristic factor, its real part, and its matching Gaussian factor all have absolute value <=exp(-a v_i w_i^2 theta^2) with a=9/20. For |w_i theta|<=1/2 use a=12/25. This follows from the exact squared modulus 1-4v_i sin^2(w_i theta/2), the elementary sine lower bound t-t^3/6, and 1-t<=exp(-t).

For any actual product with up to two bits omitted (in addition to q<=2 deleted units), there remain at least 2(m_i-ell_i) original bits in each useful level, less the at-most-four total omissions. Uniformly x^2/(4 cosh^2(x/2))<=1/2: cosh(x/2)>=1+x^2/8 and (x^2-8)^2>=0 imply the bound. Therefore every such mixed product has absolute value <=

    exp(-a V_U theta^2 + L^2 theta^2)
    * exp(2a theta^2 sum_(i in U) v_i w_i^2 ell_i)             (A)

where V_U=sum_(i in U)2m_i w_i^2 v_i. The same holds for the Gaussian interpolation between V and the actual conditional variance, since each variance contains at least the retained useful-bit variance. For z<=1/256 and U={unit}, the omission term L^2 can be replaced by 4a z.

Define the reweighted law indexed by t in [0,1] by multiplying the original path weight by the last exponential in (A) to power t. Its local weight rho_i=r_i exp(2ta v_i w_i^2 theta^2) on U, and r_i otherwise, satisfies

    rho_i <= (1-2v_i)/(1-c_i v_i), c_i=2a w_i^2 theta_max^2<2.

Indeed exp(y)<=1/(1-y) for 0<=y<1. The bound lies in [0,1), so the conditional geometric tail remains valid for every t. The log-normalization derivative of this finite path law is exactly

    d/dt log Z_t = 2a theta^2 sum_(i in U) v_i w_i^2 E_t ell_i.

If H_i is any uniform upper bound for E_t ell_i, then averaging (A) transfers a nonnegative error amplitude A_path to its expectation under the reweighted law with damping factor at most exp(-d s^2), provided

    a V_U/V - (L^2 + 2a sum_U v_i w_i^2 H_i)/V >= d.          (B)

In the small-z special case use the sharper omission term above. This removes the separate exponentially rare but poorly damped exceptional-path integral from the proof.

## 4. Sharper real-part comparison and exact phase integration

Write D=mu-mu_path>=0 and V_path for the actual conditional mean loss and variance. Directly from replacing two w_i bits by one 2w_i bit, and deleting q units,

    D=sum_i 2 w_i ell_i (p_i-p_(i+1)) + q p_0,
    V_path-V=sum_i 2 w_i^2 ell_i (2v_(i+1)-v_i) - q v_0.

For one centered Bernoulli bit of stride w and success probability p, v=p(1-p), the third absolute moment is v(1-2v)w^3 and the fourth moment is v(1-3v)w^4. Taylor's remainder, together with the Gaussian expansion remainder v^2 w^4 theta^4/8, gives

    |Im f| <= v(1-2v) w^3 |theta|^3/6,
    |Re f - exp(-v w^2 theta^2/2)| <= v w^4 theta^4/24.

The fourth-order bound exploits the exact cancellation of the v^2 terms. Let B_3 and B_4 bound the sums of these two moment coefficients without the denominators, using the bit-count bound in Section 2.

Compare the real part of the conditional product first to the product of its real factors, then to the product of Gaussians. For the first comparison telescope once in the imaginary part of each prefix; each real error has two imaginary factors, and each unordered pair is counted at most once. For the imaginary part itself telescope once. For the second comparison telescope through the real and Gaussian factors. Thus the product errors are bounded by the retained-product envelope (A) times (B_3 |theta|^3/6)^2/2, B_3 |theta|^3/6, and B_4 theta^4/24, respectively. Multiplying by the actual shift exp(-i D theta) introduces at most |D theta| times the imaginary-product bound, NOT an additional squared phase error. Comparing Gaussian variances costs |V_path-V| theta^2/2 by the mean-value theorem and the interpolation envelope.

Let D_0 bound ||D||_2/L and E_0 bound E|V_path-V|/L^2 under all the reweighted laws used in the low range, including t=0. Suppose V>=v_lo N L^2, B_3<=b_3 N L^3, B_4<=b_4 N L^4. Applying (B) gives

    |Re(exp(-i mu theta) phi_F(theta)) - exp(-s^2/2) E cos(Ds/sqrt(V))|
    <= exp(-d s^2) (c_2 s^2+c_4 s^4+c_6 s^6),

    c_2=E_0/(2 v_lo N),
    c_4=(D_0 b_3/6+b_4/24)/(v_lo^2 N),
    c_6=b_3^2/(72 v_lo^3 N).                                  (C)

The remaining phase is integrated exactly. For g=sqrt(pi/2),

    J_0=g E exp(-D^2/(2V)),
    J_2=g E [(1-D^2/V) exp(-D^2/(2V))].

These are the half-line Gaussian integrals of the comparison function with multipliers 1 and s^2 (differentiate the Gaussian transform twice). Put R=D_0^2/(v_lo N). Then J_0 lies between g(1-R/2) and g, and J_2>=g(1-3R/2). For x>=0, (1-x)exp(-x/2)>=1-3x/2: for x<=1 use exp(-x/2)>=1-x/2; for x>=1 use exp(-x/2)<=1. This charges the phase against the exact Gaussian rather than the weaker envelope. The integrals of (C) use I(r)=integral_0^infty s^r exp(-3s^2/8) ds, I(0)<29/20, I(r)=4(r-1)I(r-2)/3. In the small-z special case d=9/20, I(0)<4/3 and I(r)=10(r-1)I(r-2)/9.

## 5. Uniform parameter cells and all high frequencies

The companion exact-rational reproducer gives the interval formulas (no floating-point comparisons). In particular:

### Small lambda

For N>=1024 choose the largest dyadic w<=L and u=w/L in (1/2,1]. At relative level j, x=u*2^j. Split u into 128 cells of width 1/256. The levels j=-7,...,6 are explicitly bounded; the infinite lower and upper tails are included analytically, so this is not a finite scan of m or k. All reference levels j=0,...,6 exist. For j<=-8, rho<=501/1000 uniformly in all the reweightings below; the conditional geometric recurrence gives E ell<=31/10 and ||ell||_2<=5. Missing early levels only lower the bounds. Use |p(x)-p(2x)|<=x/4 (p'=-v), |2v(2x)-v(x)|<=1/2, and geometric sums of x, x^2, x^3 for this lower tail. For j>=7, x>=64 and sum x^r exp(-x)<=2*64^r*2^-64 for r<=3, since x^r exp(-x) decreases there and the subsequent dyadic ratio is <=1/2. Use ell_i<=N/x_i for this upper tail. For explicit levels use the conditional geometric bounds under the largest permitted reweighting, together with the cap. The floor factor satisfies m_i w_i/m>=1-x_i/N. The interval inequalities verify

    (19/20) N L^2 <= V <= (3/2) N L^2,
    b_3<=17/10, b_4<=5.

For the low range theta<=1/(8L), U={x<=4}, a=12/25 and (B) holds with d=3/8. For successive ranges ending at 1/(4L), 1/(2L), 1/L, use (U,a,d)=({x<=4},9/20,1/3), ({x<=2},9/20,1/5), ({x<=1},9/20,1/16). For the useful variance fraction, take the floor lower bound on j=0,...,t (t=2,2,1,0 respectively), divide by itself plus the upper tail j>t; dropping the fine useful levels only lowers that fraction. The damping checks at N=1024 hold for every larger N, because the floor lower bound increases, the absolute lag-payment bound is unchanged, and V/L^2>=19N/20.

For 1/L<=theta<=1 choose largest dyadic w<=1/theta. Then w/L<=1 and 1/2<w theta<=1. At that level either a pair of unmerged unit-at-w bits or a merged double-w bit has modulus <=exp(-(w theta)^2/8), using v(w)>=3/16, v(2w)>=8/81, sin(alpha/2)>=23alpha/48 and sin(alpha)>=5alpha/6 for 0<=alpha<=1. There are at least m_i-2 such groups after deletions, >=(7/8)m/w. It follows that the full product is bounded by exp(-7 m theta/128)<=exp(-sqrt(N)|s|/24). For 1<=theta<=pi use the event ell_0<=m/2: there are >=m-2 retained unit bits, p_0>=1/4, v_0>=3/16 and sin^2(theta/2)>= (23/48)^2. On the complement use the original shifted geometric tail. The sum is <=2 exp(-m/16). As s_max<=4 sqrt(N) L, its r-th integral is bounded by 2 exp(-N/16) (4 sqrt(N))^(r+1)/(r+1); indeed L^(r+1) exp(-NL/16) decreases for L>=1, r=0,2 and N>=1024.

### Large lambda

Here z<=3/8, N>=512. Divide z into 96 cells of width 1/256 (including arbitrarily small positive z in the first). Use levels w=1,2,4,...,64, plus tail sum w^r z^(w-1)<=2*128^r*(3/8)^127, r<=3. All these levels exist. To avoid singularities as z tends to zero, propagate moments of H_i=p_i ell_i. The floor factor is >=1-w_i z/N; v_i/z=z^(w_i-1)/(1+z^w_i)^2. The preceding-moment coefficient is p_i/(2p_(i-1)), the shift term p_i/2 (zero at i=0). For an upper bound rho=(1-2v)/(1-cv) the geometric first and L2 moments multiplied by p are respectively

    (1-2v)/((2-c)(1-p)),
    sqrt((1-2v)(2-(2+c)v))/((2-c)(1-p)).

These have nonsingular limits at p=0 and are bounded on each cell by monotone endpoint arithmetic. Use cap H_i<=N z^(w_i-1)/w_i. Bound D by 2 sum w_i ||H_i||_2+2p_0 and E by 2 sum w_i^2 E H_i+2v_0, since 0<=v_(i+1)<=v_i. Upper sums for B_3,B_4 use the exact bit count and v_i/z. The checks give N<=V<=4N, b_3<=7, b_4<=17. The same four attenuation certificates with L=1 and useful strides w<=4,4,2,1 hold for all N>=512. For theta>=1, original lag-tail splitting at ell_0=m/2 gives <=2 exp(-N/8) (v_0>=z/2, m-2>=(7/8)m). Integrate over s_max<=7 sqrt(N).

### Very small z

If z<=1/256, 20<=N<=512, use the unit level alone in (B). The omitted higher strides satisfy sum_(w>=2) w^r z^(w-1)<=T_r=2^r/256+2*4^r/256^3, r<=3. Consequently (19/10)N<=V<=(21/10)N and b_3,b_4<=21/10. For theta<=1/2 use a=12/25,c=6/25,d=9/20, and for 1/2<=theta<=1 use a=9/20,c=9/10,d=2/5. Use the sharper omission penalty 4a z; the unit lag bounds in (B) are E H_0<=(1+z)/(2-c), ||H_0||_2<=sqrt(2)(1+z)/(2-c). Use the deterministic cap for every other stride. Thus D_0<=2 sqrt(2)(1+z)/(2-6/25)+2z+2N T_0, E_0<=2(1+z)/(2-6/25)+2z+2N T_1. For theta>=1 split the original lag tail at ell_0=m/3 (instead of m/2). Its upper tail is <=exp(-2m v_0/3), and on the complement at least 4m/3-2 unit bits remain. Since v_0>=99z/100 and sin^2(1/2)> (23/48)^2, both contributions are <=exp(-3N/5), using m>=20*256. Integrate over s_max<=5 sqrt(N).

## 6. Certified integration and unbounded parameter tail

For small/large lambda regimes, let a0=sqrt(v_lo_global N)/8 with v_lo_global=19/20 or 1. The three Gaussian high-range integrals are bounded by their half-line tails starting at a0,2a0,4a0 with exponents 1/3,1/5,1/16. In the small-lambda case the exponential tail starts at 8a0 with b=sqrt(N)/24; integrate s^r exp(-bs) exactly by repeated integration by parts. The final high ranges are bounded as above. For the very-small-z regime a0=sqrt(19N/10)/2 and there is only one Gaussian high-range tail with exponent 2/5. The Gaussian reference tail begins at a0 in each case. For r=0,2,

    integral_a^infty exp(-d s^2) ds <= exp(-d a^2)/(2da),
    integral_a^infty s^2 exp(-d s^2) ds
      <= exp(-d a^2)(a/(2d)+1/(4d^2 a)).

The lattice multiplier 2V(1-cos(s/sqrt(V))) is between 0 and s^2, with discrepancy <=s^4/(12V); the Gaussian reference multiplier replacement therefore costs at most g/(4V)<13/(40V) for r=2. This holds with the phase because its absolute value is <=1.

Combine these tails with the integrals of (C) to obtain err_0,err_2. Exact outward-rounded rational interval arithmetic checks, uniformly on each continuous cell,

    l_0=(6/5)(1-R/2)-err_0>0,
    l_2=(6/5)(1-3R/2)-err_2 >= u_0/8,
    u_0=13/10+err_0.

The scalar intervals cover 1024<=N<=2^21 (small lambda), 512<=N<=2^21 (large lambda), and 20<=N<=512 (very small z), respectively. The independent checks number 11264, 9216, and 38 cells, respectively. All exponentials are enclosed by alternating rational Taylor bounds after scaling to [0,1/2], followed by outward-rounded squaring. Square roots use exact integer square roots. Rounding is outward at each place where it is used. The displayed decimal diagnostics are not the comparisons.

For N>=2^21 no finite interval in N is needed. In the low range c<=6/25, so the ratio bound in Section 3 gives 1-rho>=7v/4. Propagating the p_i-weighted geometric estimates gives E H_i<=3 and ||H_i||_2<=5: the parent moment contracts by at least 1/2, the rounding shift <=1/4, and the excess weighted first and L2 moments <=8/7 and 2, respectively. Set B=1+log N. In the small-lambda case split x<=B from x>B; sum x<=2B, sum x^2<=4B^2/3, and on the tail sum exp(-x)<=2 exp(-B), sum x exp(-x)<=4B exp(-B). In the large-lambda case use the same sums for w<=B, and for w>B bound z^(w-1)<=exp(1-w). These, the cap, and the exact mean and variance differences give D_0<=21B, E_0<=10B^2 in both regimes (including q-deletion). The scalar bounds above for V, B_3, B_4 and damping still hold. All error and phase terms then decrease for N>=2^21: the nonconstant polynomial-logarithmic factor is bounded by a multiple of (1+log N)^2/N, and the tail expressions are positive Gaussian or exponential tails or powers times decreasing exponentials on this range. Check at N=2^21 using B<67/4; the accompanying exact script verifies the same l_0>0 and l_2>=u_0/8. Thus the argument is not restricted to any finite m range.

## 7. Relative margin and coverage

For h(k)=z^k F[k]/F(z) and integral mu=k, inversion and symmetry give I_0=pi sqrt(V)h(k) and I_2=pi V^(3/2)(2h(k)-h(k-1)-h(k+1)). The previous inequalities give I_0>=l_0>0, I_0<=u_0, I_2>=l_2>=I_0/8. As all coefficients are nonnegative, AM-GM gives

    h(k-1)h(k+1) <= (1-1/(16V))^2 h(k)^2
                 <= (1-1/(10V)) h(k)^2

using V>=1 in all regimes. The tilt cancels. Hence the displayed relative margin.

To convert to an index interval, take lambda from 1024/m to log(m/20), for m>=2370817. At the endpoint z=20/m the mean is <=2m z/(1-z)<41. For lambda<=1 the first regime covers all these tilts with N>=1024; for lambda>=1, the second covers N>=512 and the third covers N<=512 because m>=512*256. At the low-lambda endpoint the deficit from c_m is sum m_i w_i tanh(1024 w_i/(2m)). The strides w_i<=m/1024 contribute at most m via tanh(t)<=t and the geometric sum. There are at most 10 higher strides, each contributing at most m. Thus mu>=c_m-11m. Since d mu/d lambda=-V<0, every integer 41<=k<=c_m-11m is an eligible saddle.

The positive-core edge derivation in #139 Section 8 gives margin >=1/(2(k+2)) if m-1>=32(k+2)^3. For k<=40 the threshold is 2370817, and k=0 is trivial. Together with reflection this gives the stated bulk result. The edge argument remains dependent on the exact binomial-moment lemmas of #105 and the paper-level coefficient-envelope argument of #139, not a new Lean theorem asserted here.

## 8. Verification boundary

The new Lean module is only the algebraic portion (bit count, change-of-measure ratio, exact fourth-moment cancellation, phase inequality, and final gap payment). The path probability law, real Fourier telescoping, integrals, continuous-cell certificates, and the source-level theorem are not yet formalized in Lean. Exact rational arithmetic was executed in Python, not in the Lean kernel. No protected files changed, no new axioms or proof placeholders. This environment lacks lean, lake, elan, gh, and direct GitHub DNS. The board and commits use connector equivalents; run the prescribed check_research.py --base origin/main in the pinned toolchain. Do not close #1 or claim a terminal result even if the scalar module builds. Next: cover the shoulder 4H to 11m using an adaptive coarse-level tilted spline certificate, then remove the finite-size threshold and formalize the complete analytic proof.
