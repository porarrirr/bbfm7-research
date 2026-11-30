# Exact binomial curvature envelope for the actual dyadic path law

Refs #1, #86, #105, #126, #158, #160, #162. Status: independent mathematical proof candidate, not a Lean-verified theorem. Concurrent #160/#162 report a paper-level all-row partition and a completed external finite bridge. The purpose of this independent argument is to replace a substantial part of the outer Fourier/continuous-box machinery by an elementary exact curvature estimate. It is not an additional unique all-row closure.

## 1. Proposed unconditional result

Put P_m = numB(2m), C_m = core m as in #86, and F_{m,d} = P_m, (1+X)C_m, C_m for d=0,1,2 respectively. For 0<z<1 define p_i=z^(2^i)/(1+z^(2^i)), p=p_0, q=1-p, N=m z, and

    mu = sum_i 2 floor(m/2^i) 2^i p_i.
    k = mu - 3/2 + (1-d)p.

Whenever k is an integer, the following are proposed strict relative Turan bounds for the literal F=F_{m,d}:

* 0<z<=1/16, N>=64: 1 - F[k-1]F[k+1]/F[k]^2 >= 1/(1000 N).
* 0<z<=1/8, N>=256: 1 - F[k-1]F[k+1]/F[k]^2 >= 1/(3000 N).

In both statements F[k]>0. The hypotheses imply m>=1024 and m>=2048 respectively; no previous-row log-concavity or power-concavity assumption is used. For each m, the saddle map is continuous and strictly increasing (mu contains 2m p and the shift subtracts at most p). Therefore these are whole intervals of integer indices, not tests of finitely many original rows. They do not include every intermediate tilt, nor the small-N region.

## 2. Exact path law and conditional lag moments

Use the two-level sourceBlock_twoLevel decomposition of #105 and the iterated positive path law of #126/#160. With w_i=2^i, m_i=floor(m/w_i), 0<=j_0<=m, 0<=j_(i+1)<=floor(j_i/2), let l_i=m_i-j_i. The literal path polynomial is

    prod_i (1+X^(w_i))^(2(m_i-l_i)) (1+X^(2w_i))^l_i.

The j_0=0 term is the unique zero-block term. For d=1,2 restrict to j_0>=1 and remove d unit Bernoulli factors from every remaining path; the positive-core identity of #86 identifies the result with F_{m,d}. All sums are finite (zero capacities beyond the last level). Under tilt z the path weights are proportional to prod_i r_i^l_i, where r_i=1-2p_i(1-p_i); removing d unit factors multiplies all retained weights by the same constant. Given a path the tilted coefficient distribution is exactly a sum of independent Bernoulli bits of strides w_i and 2w_i.

Given the previous lags, the completion weight as a function of l_i is nonincreasing: increasing l_i only restricts the next cap. Thus for the excess e_i above the least possible lag,

    Pr(e_i>=h+1 | previous) <= r_i Pr(e_i>=h | previous).

This follows by shifting the sum over its finite admissible interval; it also holds with the core root cap. In particular l_0=e_0 and l_i <= (l_(i-1)+1)/2+e_i for i>=1. The second-moment bound E(e_i^2 | previous)<=r_i(1+r_i)/(1-r_i)^2 follows by summing (2h-1) times the tails. For p_i<=1/9 we have r_i(1+r_i)<=2(1-p_i)^2: the difference is 2p_i[1-2p_i(1+(1-p_i)^2)]>=0. Consequently ||p_i e_i||_2<=1/sqrt(2)<71/100.

Minkowski's inequality and the displayed lag recursion give

    ||p_i l_i||_2 <= A,
    A=3/4 for z<=1/16,
    A=4/5 for z<=1/8.

Indeed p_i/p_(i-1)<=(1+z) z^(w_(i-1)) <=17/256 or 9/64 respectively, and p_i/2<=1/514 or 1/130 for i>=1. These bounds close the indicated induction by the first scalar checks below.

The conditional path mean (before removal of d bits) is mu-D, where

    D=sum_i 2 w_i l_i(p_i-p_(i+1)) >= 0.

A useful sharper estimate for the top lag requires its tail ratio, not just its second moment. Write T_h=Pr(l_0>=h); then T_(h+s)<=r_0^s T_h. Summing gives E[l_0(l_0-1)]<=2r_0 E[l_0]/(1-r_0). Since a=2(p_0-p_1)<=1-r_0, we have a E[l_0^2]<=2 E[l_0], and hence

    ||a l_0-1||_2 <= 1.

There is no independence assumption on the lags. For w_i>=2 the corresponding summand of D has L2 norm bounded by min(2A w_i, 2m z^(w_i)), using both the lag L2 bound and l_i<=m_i. For the first regime this gives

    ||D-1||_2 <= 4 + 2 sum_{w=4,8,...} min((3/4) w, N z^(w-1)).

For 64<=N<=256 bound the tail by N/2000, so the quotient by sqrt(N) is <=1/2+16/2000. For N>=256 apply min(x,y)<=sqrt(xy); the resulting tail divided by sqrt(N) is <= sum sqrt(3 w z^(w-1)) <= 11/200, by a geometric bound with first term <=271/5000 and ratio <=3/500. Thus E[(D-1)^2]<=(13/50)N.

For the second regime the constant 4 becomes 21/5 and the sum uses A=4/5. When 256<=N<=1024 the tail is <=N/255. The function (21/5)/sqrt(N)+sqrt(N)/255 is decreasing on that interval, and at 256 it is <=21/80+16/255. When N>=1024 the square-root tail is bounded by (163/1000)sqrt(N), using first term <=159/1000 and ratio <=23/1000. These give E[(D-1)^2]<=(11/100)N.

## 3. Reserving an actual biased binomial block

In the first regime let L=floor(m/8); in the second let L=floor(m/16). The good event is l_0<=L. On every good path, after removing the d unit bits there are at least n=2(m-L)-d independent unit Bernoullis; select exactly n. The remaining independent bits sum to R, conditional on the path. The good component is the exact convolution of Bin(n,p) with the conditional R distribution.

Bad probability epsilon<=r_0^(L+1) is at most exp(-64N/289) in the first regime, exp(-8N/81) in the second. This follows from 1-x<=exp(-x) and mpq>= (256/289)N or (64/81)N respectively. In particular epsilon<=1/(2000 N^(3/2)) or 1/(6000 N^(3/2)). For these inequalities use monotonicity of N^(3/2)exp(-aN) above the respective cutoffs and the positive Taylor lower bounds exp(14)>2000*64*8 and exp(25)>6000*256*16.

Let xi=(n+1)p-1/2 and s=k-R-xi. Since the conditional mean of the whole path after removal is mu-D-dp and k=mu-3/2+(1-d)p, direct subtraction gives E(s | path)=D-1. Therefore

    E[1_good s^2] = E[1_good Var(R | path)] + E[1_good (D-1)^2].

The top-stride residual variance is <=2Lpq. For the higher strides w>=2 there are at most 2m_i+l_(i-1) bits of stride w, including the last doubled stride (where m_i=0). Their expected total variance on good paths is bounded by

    2 N sum_{w=2,4,...} w z^(w-1)
      + A(1+z) sum_{w=2,4,...} w^2 z^(w/2).

Here E l_(i-1)<=A/p_(i-1), and p_i/p_(i-1)<=(1+z)z^(w/2). In the first regime the two terms are <=.253N and .26<=.005N. In the second regime they are <=.516N and .7<=.003N. These follow by isolating the first two terms and geometric bounding the remaining dyadic tails (ratios bounded by 2 z^4 and 4 z^4 respectively). Hence the full good quadratic payments are

    first:  E[1_good s^2] <= mpq/4 + (259/500)N,
    second: E[1_good s^2] <= mpq/8 + (629/1000)N.

## 4. Exact binomial curvature envelope (no Gaussian replacement)

Write b_n(j)=Pr(Bin(n,p)=j), extended by zero to all integer j. Put K=n+2, V=Kpq, xi=(n+1)p-1/2 and R0^2=V+(p-1/2)^2. Direct binomial coefficient cancellation gives, including j=-1 and j=n+1,

    2 b_n(j)-b_n(j-1)-b_n(j+1)
     = b_K(j+1) / ((n+1)(n+2)(pq)^2)
         * [R0^2-(j-xi)^2].

Indeed, with t=j+1, the numerator after multiplying by the denominator and dividing by b_K(t) on 0<=t<=K is
2pq t(K-t)-q^2 t(t-1)-p^2(K-t)(K-t-1)
=V+(p-1/2)^2-(t-Kp-1/2+p)^2. Outside that range the difference is zero.

For p<=1/9, V>=96 we now prove that b_K(j+1) is at least half its maximum on |j-xi|<=R0. Let a=floor((K+1)p) be a mode (from the exact consecutive ratio), f=(K+1)p-a in [0,1), t=j+1. In the interval in question |t-Kp-1/2+p|<=R0. If t>a, write delta=t-(K+1)p. The log loss from the mode is at most

    sum_{u=a+1}^t (u-(K+1)p)/((K-u+1)p)
      <= (R0+1)^2/(2(V-p R0)).

The first inequality is log(1+x)<=x applied to the inverse consecutive ratio. For the second, the sum of numerators is (delta^2+delta+f-f^2)/2 <=(delta+1/2)^2/2, and delta+1/2<=R0+1. If t<a, use delta=(K+1)p-t, and the inverse lower-side ratios give log loss <=

    sum_{u=t+1}^a ((K+1)p-u)/(u q)
      <= R0^2/(2(V-R0)).

The numerator sum is (delta^2-delta+f-f^2)/2 <= (delta-1/2)^2/2 and delta-1/2<=R0. These denominators are positive. The interval is inside the support: the endpoints j=-1,n+1 have strictly negative centered second difference, and xi is between them, so the quadratic positive region cannot reach outside. Since R0<=c sqrt(V), c=1+1/768, and sqrt(V)>=9, the upper and lower log-loss bounds are at most

    (c+1/9)^2/(2(1-c/81)) < 2/3,
    c^2/(2(1-c/9)) < 2/3.

As log(2)>2/3 (for example from the positive atanh series at 1/3), the ratio to the mode is greater than 1/2.

Let B=max_t b_K(t), G=B/((n+1)(n+2)(pq)^2). In the quadratic-positive region, use b_K>=B/2, and in the negative region use b_K<=B. This establishes the single global signed envelope

    2 b_n(j)-b_n(j-1)-b_n(j+1)
       >= G [R0^2/2 - (j-xi)^2]       (*)

for every integer j, also outside the support. This is the main replacement for the analytic inversion machinery.

## 5. Transport and strict relative curvature

Write H_j=z^j F[j]/F(z). Convolving (*) with the actual conditional residual distribution, and then averaging paths, gives

    Delta := 2H_k-H_(k-1)-H_(k+1)
       >= G [ (1-epsilon)R0^2/2 - E(1_good s^2) ] - epsilon.

For the bad component the centered second difference of a probability array is >=-1. All expressions are actual positive distributions, so no signed inverse-Bernoulli step is used.

In both regimes V>=96 and V<=(201/100)N, by the lower bounds on n+2>=2(m-L) and on mpq; also R0^2/2<=(101/100)N. In the first regime the surplus in square brackets is >=(7/200)N, using R0^2/2>=(7/8)mpq and the first quadratic payment. In the second it is >=(3/250)N, using R0^2/2>=(15/16)mpq and the second quadratic payment. The exact constant checks below include epsilon.

By Chebyshev, at least 3/4 of the Bin(K,p) mass lies within 2 sqrt(V) of its mean, so B>= (3/4)/(4 sqrt(V)+1)>=1/(6 sqrt(V)). Hence G>=1/(6 V^(5/2))>=1/(35 N^(5/2)). This pays the entire bad event:
 
    first:  Delta >= (7/400) N G,
    second: Delta >= (3/500) N G.

In fact H_k<=B/q^2+epsilon<2B: convolution with the retained binomial block cannot exceed max_j b_n(j), and b_K(j)>=q^2 b_n(j) from adjoining two Bernoulli bits. The bad epsilon<=B/2 follows from B>=1/(9 sqrt(N)) and the displayed exponential bounds. Strict positivity of Delta implies H_k>0. AM-GM gives

    1-H_(k-1)H_(k+1)/H_k^2 >= Delta/(2 H_k).

The exponential tilt cancels in this ratio. Divide the above Delta bound by 4B, use (n+1)(n+2)(pq)^2<=V^2 and V<=2.01N. The first margin is >=1/(1000N), the second >=1/(3000N). These are actual relative margins, not mere positivity at isolated finite rows.

## 6. Independent reproducibility

The following Python uses exact integer/rational arithmetic. It tests all scalar constant comparisons (not the infinite proof by itself), and independently checks the exact binomial identity and envelope on many integer triples. Run with python3. Observed output:

    scalar bounds PASS
    binomial identity: 22214 exact triples PASS; quadratic envelope: 21818 exact triples PASS
    relative margin payment PASS

```python
from fractions import Fraction as F
from math import factorial
assert F(1,2)<F(71,100)**2
assert F(71,100)+F(17,256)*F(3,8)+F(1,514)<F(3,4)
assert F(71,100)+F(9,64)*F(2,5)+F(1,130)<F(4,5)
assert 2*F(1,16**3)/(1-F(1,16**4))<F(1,2000)
assert F(271,5000)**2>=F(12,16**3)
assert F(3,500)**2>=F(2,16**4)
assert F(271,5000)/(1-F(3,500))<F(11,200)
assert (F(1,2)+F(16,2000))**2<F(13,50)
assert (F(1,4)+F(11,200))**2<F(13,50)
assert 2*(F(2,16)+F(4,16**3)/(1-F(2,16**4)))<F(253,1000)
assert F(51,64)*(F(4,16)+F(16,16**2)+F(64,16**4)/(1-F(4,16**4)))<F(26,100)
assert F(26,100)/64<F(5,1000)
assert 2*F(1,8**3)/(1-F(1,8**4))<F(1,255)
assert 1024<F(21,5)*255
assert (F(21,80)+F(16,255))**2<F(11,100)
assert F(159,1000)**2>=F(64,5*8**3)
assert F(23,1000)**2>=F(2,8**4)
assert F(159,1000)/(1-F(23,1000))<F(163,1000)
assert (F(21,160)+F(163,1000))**2<F(11,100)
assert 2*(F(2,8)+F(4,8**3)/(1-F(2,8**4)))<F(516,1000)
assert F(9,10)*(F(4,8)+F(16,8**2)+F(64,8**4)/(1-F(4,8**4)))<F(7,10)
assert F(7,10)/256<F(3,1000)
c=1+F(1,768)
assert F(7,4)*F(256,289)*64>=96
assert F(15,8)*F(64,81)*256>=96
assert (c+F(1,9))**2/(2*(1-c/81))<F(2,3)
assert c*c/(2*(1-c/9))<F(2,3)
assert 36*F(201,100)**5<35**2
assert F(64,289)*64>14
assert sum(F(14**j,factorial(j)) for j in range(50))>2000*64*8
assert F(64,289)*64>F(3,2)
assert F(8,81)*256>25
assert sum(F(25**j,factorial(j)) for j in range(50))>6000*256*16
assert F(8,81)*256>F(3,2)
assert F(5,8)*F(256,289)-F(259,500)-F(101,100*2000*64*8)>F(7,200)
assert F(13,16)*F(64,81)-F(629,1000)-F(101,100*6000*256*16)>F(3,250)
assert F(3,250)/35>F(1,3000)
print('scalar bounds PASS')

def raw_bin(n,a,b):
    u=[(b-a)**n]
    for j in range(n):
        v,r=divmod(u[-1]*(n-j)*a,(j+1)*(b-a))
        assert not r
        u.append(v)
    return u

def check(n,a,b):
    u=raw_bin(n,a,b); v=raw_bin(n+2,a,b); vmax=max(v)
    den=(n+1)*(n+2)*a*a*(b-a)**2
    r4=4*(n+2)*a*(b-a)+(2*a-b)**2
    xi2=2*(n+1)*a-b
    env=(F(a,b)<=F(1,9) and F((n+2)*a*(b-a),b*b)>=96)
    get=lambda j:u[j] if 0<=j<=n else 0
    for j in range(-1,n+2):
        d=2*get(j)-get(j-1)-get(j+1)
        s2=(2*b*j-xi2)**2
        assert 4*d*den==v[j+1]*(r4-s2),(n,a,b,j)
        if env:
            assert 8*d*den>=vmax*(r4-2*s2),(n,a,b,j)
            if s2<=r4: assert 2*v[j+1]>=vmax,(n,a,b,j)
    return n+3,(n+3 if env else 0)
cases=[(n,a,b) for n in range(1,12) for a,b in [(1,2),(1,3),(2,3),(1,17)]]
cases += [(1800,1,17),(3000,1,25),(6000,1,49),(4000,1,9),(5000,2,19),(2000,1,17)]
I=E=0
for n,a,b in cases:
    i,e=check(n,a,b);I+=i;E+=e
print(f'binomial identity: {I} exact triples PASS; quadratic envelope: {E} exact triples PASS')
assert F(201,100)<F(3,2)**2
assert F(81,64)+F(1,2)<2
assert F(7,400)/(4*F(201,100)**2)>F(1,1000)
assert F(3,500)/(4*F(201,100)**2)>F(1,3000)
assert F(3,500)/35>F(1,6000)
print('relative margin payment PASS')
```

## 7. Limitations and verification

The initial exact six-uniform jet approach was superseded by concurrent #162. This different non-Fourier argument uses only the top biased binomial block and its actual conditional residual, and removes the continuous-box inversion in the stated high-tilt regions. It is complementary to the all-row candidate in #160, not a new all-row proof. At z close to 1/4 the crude upper variance contribution of the higher strides alone exceeds the available top-block curvature payment. Extending this method across that region would require reserving more than the top stride or a different signed envelope. Small effective N and the remaining moderate-tilt regions are not resolved by this note.

The exact arithmetic checks do not verify the infinite path transport in Lean. The source path expansion, conditional lag moment bounds, binomial envelope, convolution payment and final source-level theorem still require kernel formalization. Local pinned Lean/Lake/gh are unavailable; direct git DNS failed. Used connector equivalents for board, branch and commit. No existing/protected files changed; no Lean proof placeholder, added axiom, or target modification. No terminal theorem, local pinned check or axiom audit claimed. Keep #1 open. The complete external finite bridge now reported in #160 still requires its own kernel soundness proof (#166).
