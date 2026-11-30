# Explicit elementary middle-region bounds for the actual source

Status: mathematical proof proposal, **not yet Lean-verified**. No terminal theorem is claimed. Dependencies: verified #105 (3c5554934's actual marked-pair kernels, growth, smoothing PC and even-block contraction; use its PR head 3c5554930c84434e416e120d9f04f24dc0f4d6c6), main source recurrence, #119's weighted deletion idea and #122's posterior covariance identity. The preceding #119 Lean candidate did not pass CI. Concurrent #126 and #131 give broader existential asymptotic Fourier regions; the distinct result here is an elementary, explicit quantitative region, not a claim to improve their existential scope.

## Statements

Write P_m=numB(2m), F_j=sourceBlock(m,j), A=sum_{j<m}F_j=jump(m-1)P_(m-1), B=F_m, n=2m, h=floor(m/2), Q=P_h, and Q_a=sum_{r<=a}sourceBlock(h,r). All coefficients below are indexed by brackets. Assume the **existing** smaller-source induction hypothesis PC(2i-1,numB(i)) for 6<=i<=m.

If k>=2^18, k^2>=4096m and 20(k+2)<=m, then strictly

    2(A[k-1]B[k]-B[k-1]A[k])(B[k+1]A[k]-A[k+1]B[k])
      < A[k]^2 (B[k]^2-B[k-1]B[k+1]).

If instead 32(k+2)<=m, then for S=P_m, the literal corrected first residual R_m, or the positive double quotient (P_m-F_0)/(1+X)^2, put (a,b,c)=(S[k-1],S[k],S[k+1]). We prove

    0<a<=b, c>0,
    1-ac/b^2 >= 9/(16(k+1)),
    c/b <= 35m/(16(k+1)).

In particular strict PC(p) for p>=4m-1, including PC(4m+2) of R_m, the inverse-Bernoulli target needed by the verified geometric transfer. This bypasses variation on that region; it does NOT prove the literal negative-variation condition. The positive double quotient is NOT identified with the signed corrected second residual.

The explicit endpoints are asymptotically m/20 and m/32, versus the earlier elementary m/5,000,000 and m/2^60 bounds respectively. The lower threshold is substantial: these are not practical finite-row certificates. #126/#131 already propose existential results outside a central O(m) strip. The central-scale regime and explicit finite cutoff for that broader region remain open.

## 1. Actual weighted deletion and mass

Use Z=(1+X)^2, Y=1+X^2 and the exact two-level expansion from #105:

    F_(m-d)=Z^(m-d) Y^d Q_floor((m-d)/2)(X^2).

For t=k-1,k,k+1, the stated hypotheses imply t>=2^18-1, m<=k^2, and D=1+floor(log2 m)<=t/1024. Indeed if b=floor(log2 k)>=18 then D<=2b+2 and 1024(2b+2)<=2^b-1 by induction. Throughout this section it suffices that t>=2^18-1, t<=m/16 and D<=t/1024.

Let L=floor(16m/t)<=m/2. For each 1<=ell<=L and binary partition lambda of m, with multiplicity lambda_p at each dyadic size p, take c=ceil(ell/p). If lambda_p>=c, delete c parts p and add the canonical binary digits of cp-ell<p. This maps to a partition mu of m-ell, injectively for fixed p. Give this edge weight p lambda_p/m. Row weight is at least 1-D ell/m>=63/64. Incoming weight at each target is at most sum_p p(mu_p+c)/m <= (m-ell+D ell+sum_p p)/m <=193/64, since sum of dyadic sizes <=m is <2m.

The literal summand for a partition nu of j is

    H_nu=(1+X)^(2j) prod_p (1+X^(2p))^(floor(m/p)-nu_p),

and summing over partitions of j gives F_j, by the source definition (the outer number of ones is 2(m-j)). Along each deletion edge, the common nonnegative factor V contains (1+X)^(2(m-ell)); H_lambda=V(1+X)^(2ell) prod_added_p (1+X^(2p)), whereas H_mu=V(1+X^(2p))^c. By the binomial coefficient ratio and convolution with nonnegative coefficients,

    V[t-u] <= rho^u V[t],
    rho=t/(2(m-ell)-t+1) <= rho0=13t/(25m) <=13/400.

The added dyadic sizes are distinct. Their product evaluated at rho is <=1/(1-rho^2)<=257/256, by the finite binary geometric product. Thus H_lambda[t]<=(257/256)(1+rho0)^(2ell) H_mu[t]. Summing with the row/column weights gives

    F_(m-ell)[t] >= (8/25) tau^ell B[t], tau=(1+rho0)^(-2),

since (63/193)(256/257)>8/25. The inequality also holds for ell=0. Bernoulli's inequality gives tau^(L+1)<=1/(1+2rho0(L+1))<1/16 and 1-tau<=2rho0. Hence sum_(ell=0..L) tau^ell >= (375/416)m/t.

Let J=ceil(m/2), T_s=sum_(j=J..m) F_j/(1+X)^s for s=0,1,2 (all exact positive polynomial divisions). Then

    T_0[t] >= (15/52)(m/t) B[t],
    A[t] >= [(15/52)-(8/25)t/m](m/t) B[t] >= (4/15)(m/t) B[t].

For t<=m/32, each summand of T_s[t] is between 15/16 and 1 times the corresponding coefficient of F_j: the ratio of binomial kernels is at least (123/127)^2>=15/16, using 2j>=m>=128, z<=t, and s<=2. Consequently

    T_s[t] >= (225/832)(m/t) B[t] >= (4/15)(m/t) B[t].

These mass estimates are unconditional, not consequences of assuming source PC.

## 2. The actual tilted posterior

Define the top probability p_e=Q[e] choose(n,t-2e)/B[t], z=t-2e, mu=E_B e. Coefficients are positive on the relevant support. Verified growth of Q under the existing smaller-source hypothesis gives

    (e+1) p_(e+1) <= lambda p_e, lambda=(3/5)t^2/m,

because (2m+t/2)t^2/(2m-t+1)^2 <= (3/5)t^2/m for t<=m/16. Reindexing yields E_B(e)_a<=lambda^a for each falling factorial order a, including mu<=lambda.

Use L(z)=z/(n-z+1), R(z)=(n-z)/(z+1), U=E_B L, V=E_B R, W=E_B LR. U is the actual backward ratio, V is at most the forward ratio (new parity-boundary mass). The verified PC(n-1,B) implies S=n-U-V-(n-2)UV>=0, UV<=1. The exact identity (n+2)LR=n-L-R yields

    (n+2)(UV-W)=4UV-S<=4.

For independent z,y,
(L(z)-L(y))(R(y)-R(z))=(n+1)^2(z-y)^2/((n-z+1)(n-y+1)(z+1)(y+1)) >= (z-y)^2/(t+1)^2.
Taking half the expectation proves

    Var_B(e)<= (t+1)^2/(n+2), Var_B(z)<=4(t+1)^2/(n+2).

This is the #122 identity applied to the actual smaller-source PC.

For the actual A and T_s posterior of e, let g(e) be its density relative to p_e. Use Q_a[e]<=Q[e] and the exact telescoper

    2X sum_(d=0..m) Z^(m-d)Y^d=Z^(m+1)-Y^(m+1).

At z<=t<=m/20 the ratio of this sum's coefficient to choose(n,z) is <=(m+1)(n+1)/((z+1)(n+1-z)) <=(33/32)m/(z+1) for m>=1024. Removing s unit factors only decreases each mask coefficient. The mass estimates in section 1 give

    0<=g(e)<=495t/(128(z+1))<=4t,
    g(e)<=9/2 if e<=t/16.

Set a=floor(t/128). Markov's inequality with falling factorials shows P_B(e>t/16)<=(4/5)^a for t<=m/20: on the tail, (e)_a >= (7t/128)^a. Likewise P_B(e>t/32)<=(4/5)^a for t<=m/32, using (3t/128)^a. At t>=2^18-1,

    (4t+1)(4/5)^a <= t^(-8).

Indeed (4/5)^4<1/2; with b=floor(t/512)>=511 it suffices that 5(512(b+1))^9<=2^b. Base 5*512^18<2^511 and successive factor (1+1/512)^9<=1/(1-9/512)<2 prove it. Thus

    Var_B(g)=E_B g^2-1 <= 9/2-1+16t^(-6) <=(15/8)^2.

When t^2>=4096m, the same density bound gives for A or T_s

    E_actual(e-mu)^2
       <= (9/2)Var_B(e)+4t(t/2)^2 P_B(e>t/16)
       <= (9/2)(t+1)^2/(2m+2)+1 <= (37/16)t^2/m.

The density concerns the literal weighted source, not arbitrarily rescaled blocks.

## 3. Literal mixed slope through m/20

Let alpha_t=A[t-1]/A[t], beta_t=B[t-1]/B[t]. At fixed lower e the true A slice has mask G=Y K, with K a nonnegative sum of the verified marked kernels of degree n-2. The kernel_ratio_sandwich of #105 gives

    (z-2)/(n-z+2) <= G[z-1]/G[z] <= (z+1)/(n-1-z).

This follows by applying the sandwich to K[z-1]/K[z] and K[z-3]/K[z-2] and taking their weighted mean; use the multiplied inequalities and zero padding at boundaries. Both bounds differ from f(z)=z/(n-z+1) by at most 2/m for 0<=z<=t<=m/20. Hence |alpha_t-E_A f|<=2/m and beta_t=E_B f.

Now |E_A f-E_B f|=|Cov_B(g,f)|<=sqrt(Var_B(g)Var_B(f)). Since |f'|<=17/(32m) and sqrt(Var_B(z))<=(10/7)t/sqrt(m), we obtain at t=k,k+1, using t>=64 sqrt(m),

    |alpha_t-beta_t|
      <=2/m+(17/32)(10/7)(15/8)t/m^(3/2)
      <=(47/32)t/m^(3/2).

PC(n-1,B) gives beta_(k+1)-beta_k >= (1-beta_k)(1-beta_(k+1))/(2m-1) >= 15/(32m), because beta<=1/39. The verified geometric_upper gives alpha_(k+1)>=(k+1)/(2m+2(k+1))>=(15/32)(k+1)/m.

The target determinant, after division by its positive factors, is exactly

    2(alpha_k-beta_k)(alpha_(k+1)-beta_(k+1))
      < alpha_(k+1)(beta_(k+1)-beta_k).

The left side is <= (2209/10240)(k+1)/m^2, using k/m<=1/20, whereas the right is >=(225/1024)(k+1)/m^2. The strict rational gap pays the entire cross-slice difference.

## 4. Joint posterior for T_s and strict curvature

Now t<=m/32. Let N=2m-s and d=m-j. The joint weights for T_s[t] are exactly

    Q_floor((m-d)/2)[e] choose(d,r) choose(N-2d,t-2(e+r)),

normalized by T_s[t], with l=e+r. Here r counts fully selected marked pairs, not an independent artificial variable.

Verified even-block contraction plus coefficientwise monotonicity gives F_j[t]<=q F_(j+2)[t] for j>=6,j+2<=m, q=(m+t)/(m+2t), for either parity (use monotonicity before or after the even step). Translating j by 2a gives P_F(d>=2a)<=q^a for the high-block distribution j>=J; for d>=2a+1 the same bound holds. Consequently E_F d^2<=sum_(a>=0)(8a+4)q^a=4(1+q)/(1-q)^2<=8/(1-q)^2. The T_s weights are within 15/16 of the F weights, so

    E_T d^2 <= (16/15)*8*(1+2t/m)^2 m^2/t^2 <=10m^2/t^2,
    E_T d <=(13/4)m/t.

Conditional on d,e, successive r weights obey r w_r <= (6/5)d t^2/m^2 w_(r-1), since N-2d-t+1>=123m/128. Hence factorial moments with this parameter. As d<=m/2, the conditional parameter is <=(3/5)t^2/m. In particular

    E_T r^2 <= (36/25) E_T d^2 t^4/m^4 + (6/5) E_T d t^2/m^2
             <= 87/640 <1/6.

The same factorial tail bound as in section 2 gives P_T(r>t/32)<=(4/5)^a. Together with the actual e density, P_T(l>t/16)<=(4t+1)(4/5)^a<=t^(-8).

At t=k the centered-square inequality (x+y)^2<=(33/32)x^2+33y^2 gives

    E_T(l-mu)^2 <=(33/32)E_T(e-mu)^2+33 E_T r^2
                <=(625/256)k^2/m

using k^2>=4096m.

Write z'=k-2l, N_d=N-2d, u=z'/(N_d-z'+1), v=(N_d-z')/(z'+1). The exact adjacent ratios of T_s are E u and E v/(1-nu), where nu is the mass of the new l=(k+1)/2 at t=k+1 if k is odd (zero otherwise). By the tail bound, nu<=(k+1)^(-8)<=1/(4096(k+1)). Also uv<=k/(k+1) pointwise.

Define a0=k/(N-k+1), b0=(N-k)/(k+1), U=u/a0, V=v/b0, and U*,V* their values at d=0,l=mu. Then

    U=(1-2l/k)(N-k+1)/(N-2d-k+2l+1),
    V=(N-2d-k+2l)(k+1)/((N-k)(k+1-2l)).

On the whole support 0<=U<=3, 0<=V<=2(k+1), V*<=2. By first changing d at fixed l, then l at d=0,

    |U-U*| <= (17/8)(d/m+|l-mu|/k)

on all support. For the d change use N_d-k+1>=123m/128; for l use derivative bound 2(N+1)/(N-k+1)<=17/8 in normalized variables. On l<=k/16,

    |V-V*| <= (5/4)d/m+(5/2)|l-mu|/k.

For d the bound follows from (16/7)/(N-k)<=5/(4m). For l the difference is
2(N+1)(k+1)|l-mu|/((N-k)(k+1-2l)(k+1-2mu)); use mu<=3k/160, N-k>=125m/64, N+1<=257m/128, and 2(257/250)(8/7)(80/77)<5/2.

Since Cov(U,V)=E[(U-EU)(V-V*)], Cauchy-Schwarz on the good event, Var(U)<=E(U-U*)^2 and the triangle inequality for L^2 give good-event absolute contribution at most

    [(17/8)(13/256+25/16)] [(5/4)(13/256)+(5/2)(25/16)] /m
       = 28540365/(2097152m) <109/(8m).

Here the lag L^2 bound is (13/4)/k and k>=64 sqrt(m). Bad-event contribution is <=6(k+1)k^(-8). Hence |Cov(U,V)|<=3/(7(k+1)), since k+2<=m/32 and 109/256<3/7. As a0 b0<=1 and uv<=k/(k+1),

    E u E v <=1-4/(7(k+1)),
    1-T_s[k-1]T_s[k+1]/T_s[k]^2 >=(4/7-1/4096)/(k+1).

For the forward ratio, on the good event V-1<=(5/2)l/k (vary l at d=0; for l>=0 the d effect only decreases V). The bad event costs <=2(k+1)k^(-8). As E l<=mu+25k/(16sqrt(m)), we have E V<=1+3k/(2m)+125/(32sqrt(m))+2(k+1)k^(-8)<=17/16. The backward ratio is <=128k/(123m)<1/2.

## 5. Omitted blocks and literal signed inverse

Take S_0=P_m, S_1=R_m, S_2=(P_m-F_0)/(1+X)^2. For t<c_m=center(2m) the literal corrected R_m[t] equals the formal quotient coefficient P_m/(1+X) at t. The exceptional formal inverse F_0/(1+X) contributes in absolute value at most sum_(i<=t)F_0[i]<=(t+1)F_6[t] by coefficientwise monotonicity and the unimodality of F_6 to the common center (uniform products of nonnegative unimodal sequences followed by the binomial dyadic smoothing).

Let L'=floor((m-J+1)/2)>=m/5. Translating each 6<=j<J by 2L' puts it in [J,m], so its sum is at most q^L' sum_high F; also F_6[t] <=q^L' sum_high F. The omitted blocks j<=5 are bounded by F_6. Thus, for all three s,

    |S_s[t]-T_s[t]| <=(t+7)q^L' sum_high F <=2(t+7)q^L' T_s[t].

Since x=1-q>=t/(2m), q<=1/(1+x), and L'-4>=m/6, the binomial theorem gives q^L'<=120(12/t)^5. For t=k-1,k,k+1, t>=k/2, t+7<=2k, the relative error is at most

    epsilon=2^32/k^4 <=1/(4096(k+1)).

The coefficients stay positive. The ratios change by a factor at most (1+epsilon)/(1-epsilon)<=257/256; the ratio product changes by at most 1+5epsilon (for epsilon<=1/128, expand and multiply by (1-epsilon)^2). Hence

    1-S_s[k-1]S_s[k+1]/S_s[k]^2
       >=(4/7-6/4096)/(k+1)>=9/(16(k+1)).
    S_s[k+1]/S_s[k]
       <= (2m/(k+1))(17/16)(257/256)^2 <=35m/(16(k+1)).

The second factor 257/256 pays 1/(1-nu). The backward ratio remains <1. For p>=4m-1 the normalized PC slack is therefore at least

    (4m-1)*9/(16(k+1))-35m/(16(k+1))
       =(m-9)/(16(k+1))>0.

This proves the stated local strict PC, directly paying signed inverse error with positive curvature slack. It avoids assuming negVariation or the desired mixed condition.

## Verification and boundaries

The source-level argument above is not yet formalized. The companion Lean file gives scalar and finite-sum candidates without placeholders; they require CI. Local Lean/Lake/elan/gh are unavailable and direct GitHub DNS fails, so no local kernel audit was possible. The exact rational diagnostics in the companion note sample only much smaller parameters; they cannot validate the actual huge-domain theorem. The per-block deletion lower bound fails in many of these outside-hypothesis cases, explicitly recorded rather than suppressed.

Remaining: formalize the weighted partition map, density, joint moments and literal quotient identities; review every dependency against #105. For the larger asymptotic frontier, examine #126 and #131's uniform Fourier estimates and the bounded m*lambda central shoulders. The present elementary estimates do not handle that central regime, nor establish a complete finite cutoff or the terminal BBFM7 statement. Root #1 remains open.
