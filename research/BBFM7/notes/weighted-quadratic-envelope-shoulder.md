# Weighted quadratic envelopes for the moderate-tilt shoulder

Status: independent mathematical proof candidate, with external integer/rational interval certificates; not a Lean-verified theorem. Root #1, claim 7283939756. Builds on the exact six-uniform extraction in #150, not on a previous-row LC/PC hypothesis.

## Result and scope

Write P_m=numB(2m), H=2^floor(log2 m), and c=sum_i floor(m/2^i)2^i. The positive core C_m is defined by P_m=zeroBlock(2m)+(1+X)^2 C_m. For F=P_m,(1+X)C_m,C_m use q=0,1,2 respectively, and center c-q/2. The certificate below covers H>=2^17, M=floor(256m/H) in {256,...,262}, and integer k with distance d=c-q/2-k in [4m,13m/2]. The claimed margin is

    1-F[k-1] F[k+1]/F[k]^2 >= 1/(2H^2).

The middle coefficient is strictly positive; all polynomials in question are nonnegative. Reflection gives the upper shoulder. This is an infinite family, not a finite scan of the original m. The coverage is restricted to 1<=m/H<263/256. No claim for the remaining mantissas.

The new ingredients are (i) a strong geometric lag tail, (ii) a probability-weighted payment of coarse-cap changes, (iii) a quadratic upper envelope for a linear curvature functional and an exact conditional second moment bound, and (iv) a weighted AM-GM conversion that needs no lower density bound. These avoid the all-path translation window in #150 and avoid Fourier approximation.

## 1. Exact path law and stronger tails

The exact dyadic path expansion (see #105 and #150) uses w_i=2^i, m_i=floor(m/w_i), j_0<=m, j_i<=floor(j_(i-1)/2), l_i=m_i-j_i, and factors

    (1+X^w_i)^(2j_i) (1+X^(2w_i))^l_i.

For q>0 restrict j_0>=1 and remove q unit factors; this gives the two positive core polynomials. Tilt X=z=y^(1/L) where N=256, L=H/N=2^s, y=num/65536 in [3/5,1), tau=-N log y<=128. Path probabilities are proportional to product_i rho_i^l_i, rho_i=(1+tanh(tau*w_i/(2H))^2)/2. Removing q units multiplies all restricted path weights by the same factor. For i<s, rho_i<=1/2+(128/(4N))^2/2<=alpha=51/100.

The allowed continuations decrease as l_i increases. Thus, conditional on the preceding lag, the excess over the smallest permitted lag has tail <=alpha^h (compare shifted sums of rho_i^l times the nonincreasing continuation count). The smallest lag is <=(l_prev+1)/2. At i=0 the smallest is zero, also under the positive-core restriction. For 1<=r<1/alpha, set G(r)=(1-alpha)/(1-alpha*r). Induction gives E[r^l_i]<=G(r)^3: the recurrence uses r^(1/2)G(r)G(sqrt(r))^3<=G(r)^3. With u=sqrt(r) this is u(1-alpha)(1-alpha*u^2)^2 <= (1-alpha*u)^3. The log derivative of the ratio in alpha is nonpositive on this domain, and at alpha=1/2 the numerator of the difference factors as (u-1)^2(8-u^3-2u^2), up to a positive constant. This proves the induction including the initial geometric bound.

Now use the conditional tail itself rather than Markov at a general r:

    Pr(l_i>=h) <= alpha^h alpha^(-1/2) E[alpha^(-l_prev/2)]
                <= alpha^h alpha^(-1/2)(1+sqrt(alpha))^3
                <= 8 alpha^h.

For i=0 the geometric tail suffices directly. Negative conditional exponents cause no problem since the bound is then at least 1. At the coarse transition the residual prefix polynomial is Q_(M,a)=P_a times product_(j=a+1)^M jump(j-1), evaluated at X^L, a=floor(j_(s-1)/2). Its center c_M is independent of a. Thus for cap deficit j=M-a,

    Pr(j>=r)<=min(1,8 alpha^(2r-1)).

These are unconditional bounds under each of the three actual tilted positive path laws.

## 2. Exact uniform masks and first-deficiency payment

Call a fine prefix good when l_i<=m_i/8 for each i<s and l_(s-1)<=64. (The reproducer also has an exploratory N=512 variant using m_i/16, not claimed here.) On a good prefix reserve six bits at each fine stride, excluding any removed unit bits. There are enough bits since m_i>=512 and l_i<=m_i/8. The reserved product is U_L^6 where U_L=sum_(0<=j<L) X^j. At first deficient stride i=s-t, t>=1, the preceding reserved product is U_(2^i)^6; set x=H/2^i=N2^t. The deficiency probability is at most 8 alpha^(32*2^t+1), since m_i>=N2^t, including the additional last lag condition. The sum over t>=1 of x^3 times this bound is <10^-8 (even with N=512); the first term is <=8*1024^3 alpha^65, successive ratios <=8 alpha^64<1/2. Total bad probability <10^-9.

For tilted probabilities h(k)=z^k F[k]/F(z), use

    b=H h(k)
    D=H^2 (h(k+1)/z-z h(k-1))/2
    E=H^3 (h(k+1)/z-2h(k)+z h(k-1))
    T_sigma=E-2 sigma D+(sigma^2+1)b.

The difference identity (1-X)^r U_J^6=(1-X^J)^r U_J^(6-r) and max coeff U_J^p<=J^(p-1) bound the tilted jet of any convolution containing U_J^6, where J=2^i. Indeed normalization and central shifts cost at most y^-7<36, since z^J>=y; the r-th difference has at most 2^r terms. Consequently |b|<=36x, |D|<=72x^2, |E|<=144x^3, and |T_sigma|<=512 x^3 for 0<=sigma<=128, x>=512. Convolution with any other normalized positive tilted distribution does not increase the sup norms. Thus the total contribution of bad paths to T_sigma is <0.001. This payment uses the first deficient stride, including i=0 (U_1=1), not an H-dependent bound on all bad paths.

## 3. Exact conditional second moment

For each good fine prefix, the remaining tilted independent bits after reserving the uniform mask have displacement Y from their zero-tilt center in H units. Their squared widths sum to

    S=2 sum_(i<s) (m_i+l_i)(w_i/H)^2
       -6 sum_(i<s)(w_i/H)^2 -q/H^2.

Using H0=2^17, floor bounds, M<=m/L<M+1, sum_(i<s) w_i/H=1/N-1/H, and sum_(i<s)(w_i/H)^2<1/(3N^2), gives

    Slo=2M/N^2*(1-N/H0)-8/(3N^2)-2/H0^2
    Shi=(9/4)(M+1)/N^2
    0<Slo<=S<=Shi.

For width v, the tilted mean displacement is -v*tanh(tau*v/2)/2 and variance <=v^2/4. With tau_lo<=tau<=tau_hi obtained from the first 48 terms of -log(y)=sum_(n>=1)(1-y)^n/n and remainder <=(1-y)^49/(49y), set

    mu_lo=tau_lo*Slo*(1-tau_hi^2/(12N^2))/4
    mu_hi=tau_hi*Shi/4.

Use u-u^3/3<=tanh u<=u for u>=0 and v<=1/N. Then -mu_hi<=EY<=-mu_lo, Var(Y)<=Shi/4. For target x in [-h/N,-l/N], choose xstar as the downward 2^-20 rounding of -(l+h)/(2N)+(mu_lo+mu_hi)/2. Set rad=(h-l)/(2N)+(mu_hi-mu_lo)/2+rounding_distance and J=Shi/4+rad^2. Every good prefix obeys

    E[(x-Y-xstar)^2 | prefix] <= J.

The program rounds J upward on a 2^-24 grid. No independence between coarse cap and fine prefix is assumed.

## 4. Exact discrete spline and derivative envelopes

Let B6(v)=sum_(j=0)^6 (-1)^j choose(6,j)(v+3-j)_+^5/120. At mask grid v=(k-3(L-1))/L, the exact coefficient identity is

    L*[X^k]U_L^6/L^6 = B6(v)-B6''(v)/(4L^2)+B6''''(v)/(30L^4).

It follows by expanding (1-X^L)^6/(1-X)^6 and the centered falling factorial t^5-5t^3+4t. This is the same identity as #150. On each coarse cell Nx=r+t, 0<=t<=1, write p_i for the normalized y-tilted Q_(M,a) probabilities, and define

    g(x)=N sum_i p_i y^(r+c_M-i) B6(Nx+c_M-i).

For centered differences of the mask keep r fixed even if a neighboring grid point crosses its cell. The actual de-tilted jets of coarse+mask are Gamma times the central jets of g_L=g-g''/(4H^2)+g''''/(30H^4), where Gamma=y^(t+3-3/L)/(U_L(z)/L)^6. Jensen and the bounded-variable log-mgf second derivative bound give

    y^(3(1-1/L)) <= (U_L(z)/L)^6
        <= y^(3(1-1/L)) exp(3(log y)^2/4),
    1>=Gamma>=gamma=y*(1-3*tau_hi^2/(4N^2))>1/2.

Define D_h as a common upper bound over the 33 coarse caps for N^(h+1)||Delta_y^h p||_infinity, Delta_y f_i=f_i-y*f_(i-1), using zero extension. The derivative identity for cardinal B-splines moves the h derivatives to this difference; the integer translates of B_(6-h) sum to 1, almost everywhere for h=5. Therefore within the neighboring grid window |g^(h)|<=y^-5 D_h. In particular the fourth derivative is Lipschitz. With h0=1/H0, Taylor's theorem and the exact grid correction bound the errors before Gamma by

    E0=y^-5(D2*h0^2/4 + D4*h0^4/30)
    E1=y^-5(5*D3*h0^2/12 + D5*h0^4/30)
    E2=y^-5(D4*h0^2/3 + D5*h0^3/15).

The combined T error err=E2+2 sigma E1+(sigma^2+1)E0. Unlike #150, D4 and D5 are bounded directly by the coarse finite certificate. A global bound for the actual discrete T (not just a local spline estimate) is G=y^-7(D2+2 sigma D1+(sigma^2+1)D0): apply (1-X)^r U_L^6=(1-X^L)^r U_L^(6-r) and note that each residue class mod L of U_L^(6-r) has coefficient sum L^(5-r). This permits paying even a coarse cap with poor curvature by its true probability.

## 5. Quadratic envelope and weighted payment

For each band and cap j=M-a<=12, construct an upper envelope

    g''(x)-2 sigma g'(x)+(sigma^2+1)g(x) <= U_j+A(x-xstar)^2

on every real cell, where sigma in [0,128] is rational (denominator 1000) and A is a nonnegative integer. To obtain U_j, take the maximum of the six Bernstein-control upper bounds in each cell, subtract A times the minimum squared distance of that cell to xstar, and then take the maximum over cells. Outside the active coefficient index interval the certificate bounds the controls explicitly using the small probability threshold plus its rounding error. Hence this is a real-cell enclosure, not a point scan.

Gamma times the left side is <=V_j+A(x-xstar)^2 with V_j=max(U_j,gamma U_j). For every good fine prefix with cap j<=12, convolution with its residual fine distribution yields T_sigma<=V_j+A J+err. For j>=13 use G. With B=max(V_0,V_1,V_2), the full path average consequently satisfies

    T_sigma <= B
       + sum_(j=3)^12 min(1,8 alpha^(2j-1))*max(0,V_j-B)
       + min(1,8 alpha^25)*max(0,G-B)
       + A J + err + |B|*10^-9 + .001.

The last two terms account for the missing baseline mass and the bad paths. This is the key weighted estimate: it does not require the same strong curvature margin for every coarse cap or every translated position. The certificate checks this upper bound with outward integer rounding, and requires it to be <-0.1 for every accepted band.

## 6. Direct Turan payment

T_sigma<0 implies b>0 since if b=0 the other two coefficients of the linear functional are positive (sigma/H<1) and neighbor probabilities are nonnegative. For u=F[k-1]/F[k] and v=F[k+1]/F[k], divide by b and rearrange:

    (1+sigma/H)u+(1-sigma/H)v < 2-(sigma^2+1)/H^2.

Weighted AM-GM gives

    (1-sigma^2/H^2)uv < (1-(sigma^2+1)/(2H^2))^2.

For sigma<=128 and H>=2^17, (sigma^2+1)^2<=2H^2. Subtract to obtain 1-uv>=1/(2H^2). This conversion avoids dividing by a certified lower density bound, and avoids the loss from separately bounding a squared derivative. An elementary Lean helper is supplied separately; it is not a formalization of the preceding analytic certificate.

## 7. Computation and limitations

The executable reproducer uses only exact integer/rational arithmetic for each accepted inequality, with floating-point proposals for y, sigma and A (and an optional rejection test for extreme y). The exact output for N=256 and M=256..262 covers 91 intervals from l=4M through h=ceil(13(M+1)/2); these include every required d/H for the corresponding mantissa. 105 tests were made, 14 larger intervals were bisected; 6,365,736 control comparisons including attempts. Minimum certified negative-T slack 4.016839. See the separate reproducer and rounding explanation. The tested range is the seven coarse rows, not all 256 possible coarse rows. No claims are made about exploratory variants that did not pass.

For the actual source, conditional on the correctness of the other pending mathematical candidates, the intervals connect the central candidates (#134/#136/#150, also #140) to the outer candidate #160 through 6.5m for this low-mantissa family (use m>=2^22 as a common conservative threshold). This is a paper-level overlap only; #150's Research verification failed and #160's analytic result is not kernel-verified. It is not a proof of BBFM.RevisedConjecture7 on main. Other mantissas, finite coverage, formalization, and independent mathematical review remain essential. No protected or existing source file changed. Local Lean/Lake/gh absent; GitHub connector used for the branch, claim, commits and draft PR. Pinned Research verification required before integration.
