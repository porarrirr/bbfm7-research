# Centered innovations, cubic phase, and averaged damping

This is a mathematical proof candidate, with an executed exact rational interval certificate, not a kernel-checked theorem. It extends the first cubic-phase certificate in this PR, using the innovation idea of #155 and the joint-plane and averaged-damping ideas of #159. The source target is unchanged.

## Claim and domain

Use the literal dyadic path expansion of #105 and the positive core identity of #86. Let F be P_m, (1+X)C_m, or C_m; q=0,1,2 respectively. Delete q unit factors and, for q>0, exclude j_0=0. Write w_i=2^i, m_i=floor(m/w_i), 0<=j_i<=m_i, j_i<=floor(j_(i-1)/2), l_i=m_i-j_i, t_i=lambda*w_i, p_i=1/(1+exp(t_i)), v_i=p_i(1-p_i), r_i=1-2*v_i. Write L=1/lambda, N=m*lambda, and mu,V for the full unmerged tilted mean and variance as in the first note. Assume 0<lambda<=1/32 and 84<=N<=208.

Define b_(i-1)=m_(i-1) mod 2 and the deterministic rounding center

    Rc = q*lambda*p_0 + sum_(i>=1) t_i*p_i*(1/2-b_(i-1)).
    k = mu - L*(7/2+Rc).

For integral k, the candidate bound is

    1-F[k-1]*F[k+1]/F[k]^2 >= 1/(600*V) >= 1/(600*m^2).

All quantities and interval bounds below are normalized as in cubic-phase-shoulder.md.

## 1. Center the innovations, not the lags

Given the preceding path, let e_i be the excess over the minimum permitted l_i. Then e_0=l_0, and for i>=1,

    l_i-l_(i-1)/2 = e_i + ((j_(i-1) mod 2)-b_(i-1))/2.

The conditional excess law has weights proportional to r_i^e W(e), where W is nonnegative and antitone: increasing the lag only restricts the subsequent path. This holds also under the restriction of the positive core. For an upper box cap C and upper ratio r, comparison with the truncated geometric weights r^h, 0<=h<=C, yields

    E[e_i|past] <= M_e,
    E[e_i^2|past] <= K_e E[e_i|past],
    M_e = sum h*r^h / sum r^h,
    K_e = sum h^2*r^h / sum h*r^h.

The second comparison is the same antitone covariance inequality applied to the size-biased law; a zero first moment is harmless. Both comparison means increase with r and C by the covariance inequality and support inclusion. The bounds min(C/2,r/(1-r)) and min((2C+1)/3,(1+r)/(1-r)) remain valid when the exact geometric formulas become ill-conditioned. For r<1 the finite sum formulas used are

    Z=(1-r^(C+1))/(1-r)
    S1=(r-r^(C+1)*((C+1)-C*r))/(1-r)^2
    S2=(r*(1+r)-r^(C+1)*((C+1)^2-(2*C*C+2*C-1)*r+C*C*r*r))/(1-r)^3.

The code encloses these with directed rational powers. For C=0 the excess is zero. The same conditional tail comparison gives E[p_i e_i|past]<=1/2 and E[(p_i e_i)^2|past]<=1. Consequently E[p_i l_i]<=3/2 and ||p_i l_i||_2<=5/2, using p_i/(2p_(i-1))<=1/2 and p_i/2<=1/4 in the lag recurrence. No independence of the actual lags is assumed.

Put Y_i=2*t_i*p_i*e_i. Let S be the sum of these nonnegative innovations on the included levels (absent levels contribute zero). For their box bounds M_i,K_i (the above geometric bounds multiplied by 2*t_upper*p_upper), conditional expectation gives E[Y_i Y_j]<=M_j E[Y_i] for i<j. Thus

    E[(S-5/2)^2] <= (5/2)^2 + sum_i M_i*(K_i+2*sum_(j>i) M_j-5)_+.

This is obtained by expanding the square and bounding each coefficient of E[Y_i], keeping the negative centered linear contribution. This is not an independent-geometric approximation.

The exact conditional mean deficit delta=(mu-mu_J)/L telescopes to

    delta = q*lambda*p_0 + sum_i Y_i
            + sum_(i>=1) t_i*p_i*((j_(i-1) mod 2)-b_(i-1))
            - 2*t_d*p_(d+1)*l_d,

where d=floor(log2 m). Therefore the residual after subtracting Rc and the innovation sum is bounded by (1/2)sum_(i>=1) t_i*p_i plus 2*N*p_(d+1). The omitted fine levels j<-12 satisfy sum t<=1/4096 and their innovation sum has L2 norm <=2/4096 by the conditional second moment above; their rounding budget is <=1/16384. Omitted high levels start at t>=64, and Y_i<=2*N*p_i there. Their geometric sum is <=4*208*exp(-64); rounding is also exponentially small, and the end term <=2*208*exp(-84). Together the omitted costs are less than 1/1000.

Let K3_J be the conditional third cumulant and R_J=5*K3_J/(6*V_J*L). The lower and upper ratios rlo,rhi are calculated from the deterministic group minima and maxima for variance and third cumulant. A certified L2 upper bound A for (7/2+Rc)-delta-R_J is then

    sqrt((5/2)^2+sum M_i*(K_i+2*sum_(j>i)M_j-5)_+)
      + max(1-rlo,rhi-1) + (1/2)*sum t_upper*p_upper + 1/1000.

This keeps the parity contribution centered exactly, rather than paying its absolute size as random drift.

## 2. Integrate the signed cubic phase before making a joint plane estimate

Write a=V_J/V, b=(mu_J-k)/sqrt(V), eta=K3_J/(6*V^(3/2)), z=(b-5*eta/a)/sqrt(a), h=eta/a^(3/2). After scaling s by sqrt(a), the phase is z*s+h*(5*s-s^3). From cos(x+y)>=cos(x)-y*sin(x)-y^2/2, differentiation of the Gaussian Fourier integral, and the Gaussian moments, the integrated conditional curvature is at least

    g*a^(-3/2)*[(1-z^2)*exp(-z^2/2)
                -h*z^3*(5-z^2)*exp(-z^2/2)-15*h^2],

where g=sqrt(pi/2). In particular the cross term is evaluated exactly:
the integral of s^2*(5*s-s^3)*sin(z*s)*exp(-s^2/2) equals
g*z^3*(5-z^2)*exp(-z^2/2). The squared remainder moment is 30*g.
Using |z*(5-z^2)*exp(-z^2/2)|<=25/8 (split at z^2=5 and bound the maxima of |z| and |z|^3 times exp(-z^2/2)) retains a quadratic cost in the *completed* shift.

The joint plane of #159, for a>=5/8, x>=0, is

    a^(-3/2)*(1-x/a)*exp(-x/(2*a))
       >= 1-(3/2)*(a-1)-(11/4)*x.

For a>=1 it follows from the tangent inequality and (1-y)exp(-y/2)>=1-3*y/2. For 5/8<=a<=1 put b0=sqrt(a), y=x/a. For y>=1 the left unscaled factor is >=(5/8)*(1-y); the comparison line b0^3*(5-3*b0^2)/2-(11/4)*b0^5*y is nonpositive at y=1 and has slope <=-5/8. For 0<=y<=1 use 1-3*y/2+y^2/2. The positive part of 3/2-(11/4)*b0^5 is <=(16/5)*(1-b0) by differentiating and checking b0>=79/100; its square is <=2-5*b0^3+3*b0^5=(1-b0)^2*(3*b0^3+6*b0^2+4*b0+2). Completing the square proves the comparison.

Set x=(b-5*eta/a)^2. With v_l,det,a_min,J3,D as in the first certificate, h_max=J3/(6*sqrt(n)*det^(3/2)). The resulting averaged lower bound divided by g is

    1-3*D/(2*n*v_l)
    -(11/4+(25/8)*h_max/a_min^(5/2))*A^2/(n*v_l)
    -(5/12)*J3^2/(n*det^3*a_min^(3/2)).

Take the maximum with the first note's completed-square lower bound. The interval certificate verifies a_min>=5/8. This controls the actual conditional phase without requiring the prior row to be LC or PC.

## 3. Average the damping using actual first and second lag moments

Use the included levels j=-12..6 relative to w*=largest dyadic <=L. Since L>=32 and N>=84, all levels j=-5..6 exist. Use those levels for floor lower bounds. At most two unit deletions cost <=1/2048 in normalized variance and third cumulant. Upper sums use all included levels and the same omitted-level paddings as in the first note. For first and second lag moments M,S, initialize at the earlier fine predecessor by M=5,S=64 (the universal normalized moment bounds imply these since p>9/20); use zero if nonexistent. The recurrence gives

    M_next <= (M+1)/2+M_e
    S_next <= (S+2*M+1)/4+(M+1)*M_e+M_e*K_e.

Take minima with C,C^2,3/(2*p_lower),(5/(2*p_lower))^2 as applicable. Conditioning bounds the mixed term, without assuming independence.

On a frequency window beta<=B use levels j>=-5 with B*t_upper<=2 and t_upper<=n, and define lower group constants

    g0=2*v_lower(t)*(1-(B*t_upper/2)^2/6)^2,
    g1=4*v_lower(2*t)*(1-(B*t_upper)^2/6)^2.
    D_J=(sum_i t_i^2*((m_i-l_i)*g0+l_i*g1)-2)/(2*V/L^2).

The modulus of both the exact path characteristic product and its cubic approximation is <=exp(-D_J*s^2), including q deletions. Use the floor lower bound divided by v_u to obtain d0 (all pair baseline) and dm (group minima), subtracting 1/n before division. Thus D_J>=dm and D_J>=d0-L_J for

    L_J=sum t_upper^2*(g0-g1)_+*l_i/(2*n*v_l).

Let gap=d0-dm. For positive gap, alpha=(d0-D_J)_+/gap lies in [0,1]. From the lag moments and Minkowski, obtain eps>=E alpha, eps2>=E alpha^2 with 0<=eps2<=eps<=1 by capping E L_J/gap and (||L_J||_2/gap)^2. For y>=0, the linear secant and exp(alpha*y)<=1+alpha*y+alpha^2*(exp(y)-1-y) give the two integrated upper envelopes:

    (1-eps)*exp(-d0*s^2)+eps*exp(-dm*s^2),
    (1-eps2)*exp(-d0*s^2)+eps2*exp(-dm*s^2)
       +(eps-eps2)*gap*s^2*exp(-d0*s^2).

The gap-zero case uses exp(-d0*s^2). The first note's log fourth derivative estimate and straight-line interpolation of complex exponentials now give the pointwise path error with this *averaged* damping, with coefficient B4/[16*(1-9*B^2/16)^2*v_l^2*n] times s^4. There are no omitted product factors. Take B=3/8 and integrate up to the upper endpoint B*sqrt(U*v_u). The exact truncated Gaussian moment bound uses integration by parts, starting from min(A,9/(10*sqrt(d))), and a lower exponential enclosure in the subtractive boundary term. Take the smaller of the two valid integrated envelopes.

The reference cubic modulus and lattice multiplier error use B=0 in the envelope. The latter costs at most the fourth moment integral divided by 12*n*v_l*32^2, because V>=n*v_l*L^2 and L>=32.

## 4. Tails and exact interval result

For beta from 3/8 to 4 use knots 7/16,1/2,5/8,3/4,1,3/2,2,3,4. Integrate each endpoint damping envelope from the lower s endpoint to infinity. For beta>=4, theta<=1, choose largest dyadic w<=1/theta. Then x=w*theta lies in (1/2,1], and t=lambda*w<=1/4. The variances at t and 2t are >=6/25 and >=23/100, respectively. The elementary sine lower bounds give a group modulus exponent >=x^2/5. The number of groups after floor and deletions is >=m/w-3 >= (1-3/(4*N))*m/w. Therefore the modulus is <=exp(-(1-3/(4*N))*m*theta/10), giving scaled exponential rate at least (1-3/(4*n))*sqrt(n)/(10*sqrt(v_u)), starting at 4*sqrt(n*v_l). For 1<=theta<=pi the unit-bit good-path estimate of the first note gives 2*exp(-sqrt(n)*s/80), starting at 32*sqrt(n*v_l). This covers the full inversion domain.

All 128 u intervals times 28 N intervals, 3584 continuous parameter boxes, passed the exact rational program cubic-phase-centered-average-exact.py. Execute the following with i=0,16,32,48,64,80,96,112:

    python3 research/BBFM7/notes/cubic-phase-centered-average-exact.py 84 208 128 64 i (i+16)

Here the last argument is the evaluated integer (e.g. 16 for i=0). Each of the eight batches returned PASS 448. The lowest displayed scaled curvature lower bound across batches was 0.029996921923063156, and the largest displayed scaled density upper bound was 1.4020673845793055. The actual checked rational thresholds are d'>1/100 and b'<=3. The same inversion and AM-GM as in the first note imply the claimed margin >=1/(600 V). These are exact continuous parameter budget checks, not a scan of m or k. They remain external to Lean.

## 5. Coverage and limitations

The shift 7/2+Rc is positive and less than 5: q*lambda*p_0<=1/32, and sum_i t_i*p_i<=2 (separate t<=1 from the exponentially decreasing dyadic tail t>1). At N=84,

    (c-k)/m <= sum_(j>=0) tanh(42/2^j)+5/84
             < 5+7/8+3/5+21/32+5/84 < 29/4.

Use the first five terms <=1, tanh(21/16)<7/8, tanh(21/32)<3/5, and the geometric bound on remaining arguments. These are elementary bounds. At m>=8192, both the new interval and the first note's relevant interval satisfy their lambda bounds. At N=208 the shifted position is below the old N=192 shifted position: integrating V>=m/lambda gives mu(192/m)-mu(208/m)>=m*log(208/192)>=m/13>5*m/192. The shifts are continuous in lambda (binary digits fixed for fixed m). Hence the images overlap. Combining on paper with the first note and #149/#158 gives the positive-core lower prefix through c-(29/4)*m at m>=8192, subject to the independent outer arguments being correct. This is an outer-region row threshold only, not a threshold for the whole row. The concurrent #160 reaches 6.5m with its larger stated row threshold. The central shoulder between these regions remains open, as does finite-row closure.

The source-level argument, including the actual path law, complex logarithm, conditional expectation, joint plane, and exact interval computations, is not yet Lean-formalized or independently audited. The Lean file in this PR contains only algebraic helpers. Local lean/lake/elan/gh were unavailable and direct git DNS failed. No protected source, original target, or terminal theorem was modified; no new axioms or placeholders were introduced. Keep root #1 and task #152 open. A green helper CI would not certify this candidate.
