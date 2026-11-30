# Conditional cubic-phase integration for the remaining shoulder

Root #1, task #152. Dependencies at paper level: #86, #105, #139, #142, #143, #147, #149. Base 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. Mathematical partial-proof candidate with executed exact rational interval checks. Not a Lean-verified source theorem or terminal proof/refutation. No earlier-row LC/PC, mixed-slope, or reverse-variation premise.

## 1. Proposed result

Write P_m=numB(2m), C_m=core m in the positive decomposition P_m=zeroBlock(2m)+(1+X)^2 C_m. Let F be P_m, (1+X)C_m or C_m (q=0,1,2). Put z=exp(-lambda), L=1/lambda, N=m lambda, w_i=2^i, m_i=floor(m/w_i), t_i=w_i/L, p(t)=1/(1+exp(t)), v(t)=p(t)(1-p(t)). Let mu and V be the mean and variance of the full reference path:
    
    mu=sum_i 2m_i w_i p(t_i), V=sum_i 2m_i w_i^2 v(t_i).

For 0<lambda<=1/8, 192<=N<=384, and integer k=mu-5L, the argument below gives

    F[k]>0,
    1-F[k-1]F[k+1]/F[k]^2 >= 1/(120V) >= 1/(120m^2).

Unlike #149, retain the conditional third cumulant in the exponent before doing the curvature integral. Completing the *integrated* cubic phase square automatically changes the effective shift by 5 K3/(6 V_path L); no triangle inequality between the linear and cubic phases is needed. A log-Taylor estimate then leaves only a fourth-order approximation error. This is a distinct analytic mechanism, not a change to the finite source-row scan.

## 2. Literal path law and interval moment bounds

Use the verified two-level expansion of #105 and the positive core identity of #86. The actual paths have 0<=j_i<=m_i, j_(i+1)<=floor(j_i/2), l_i=m_i-j_i, and factors
    product_i (1+X^w_i)^(2m_i-2l_i)(1+X^(2w_i))^l_i.
For q=1,2 exclude j_0=0 and delete q unit factors. Under z-tilting the path weights are proportional to product_i r_i^l_i, r_i=1-2v(t_i). As in #149, nested completion sets give conditional excess tails Pr(e_i>=h|past)<=r_i^h and l_i<=(l_(i-1)+1)/2+e_i. Thus E[p_i l_i]<=3/2 and ||p_i l_i||_2<=5/2, by the geometric moments and Minkowski. In particular these are bounds on the literal family, without assuming independent true lags.

Write mu_J,V_J,K3_J for the conditional mean, variance and third cumulant of the tilted path after deletions. Then
    delta_J=(mu-mu_J)/L=q lambda p(lambda)+sum_i a(t_i) l_i,
    a(t)=2t(p(t)-p(2t)) >=0,
    V_J/L^2=V/L^2+sum_i t_i^2(4v(2t_i)-2v(t_i)) l_i-q lambda^2 v(lambda).
K3_J is the sum over its individual bits of w^3 v(t)(1-2p(t)), all nonnegative. B4_J is the sum of w^4 v(t).

Let w* be the largest dyadic <=L, u=w*/L in (1/2,1]. At 192<=N<=384 and lambda<=1/8 all levels j=-3..6 with t=u 2^j exist. In each closed parameter box u in [a,b], N in [n,U], use outward interval bounds on all t_j for j=-12..6. The script computes
    v_l <= V/(NL^2) <= v_u,
    det <= V_J/(NL^2) <= vmax,
    a_min=det/v_u (rounded down) <= V_J/V,
    J3min <= K3_J/(NL^3) <= J3,
    B4_J/(NL^4) <= B4,
    E[V_J/V] <= 1+D/(v_l n).
For lower bounds sum j=-3..6, use floor factors 1-t_upper/n, and subtract the two-unit deletion allowances 1/(128n) for variance and third cumulant. For upper bounds each level has at most N/t groups, with either two bits at stride t or one at 2t. The variance group extrema are min/max(2v(t),4v(2t)); the third-cumulant group extrema are min/max(2v(t)(1-2p(t)),8v(2t)(1-2p(2t))). The fourth budget uses max(2v(t),16v(2t)). For D bound the positive part of the variance discrepancy by
    sum_j t_j^2 max(0,4v(2t_j)-2v(t_j)) min(3/(2p(t_j)), N/t_j).
Missing low t (j<-12) have sum <=1/4096 and sum t^2<=1/(3*4096^2). The reference variance upper padding is 1/8192, the actual variance padding 1/4096, the third/fourth paddings 10^-6, and the D padding 10^-5; these dominate the omitted low terms using v<=1/4, p>=1/3. For j>6, the first t>=64; for r<=3, t^r exp(-t) decreases and successive dyadic terms have ratio <=2^r exp(-64). The high tails fit in the displayed paddings (extra 10^-8 in the two variance upper bounds), using e>8/3. For D's high tail use the deterministic cap N/t, giving <=4N sum t exp(-2t). These justify extending interval upper sums to every actual path and level.

## 3. Coupled deficit majorizer, now including integrated skewness

Use #149's independent capped-geometric dominator, not independence of the actual lags. For each j=-12..h, h in {1,2,3,4}, couple the true excess using its conditional inverse CDF and a fresh independent uniform to G_j=min(Geo(r_j_upper),floor(U/t_j_lower)). If the cap is >=4096 use the full geometric, which also dominates. Iterate l_j<=(l_prev+1)/2+G_j. For higher levels j>h use the deterministic cap U/t_lower. Let Z be the resulting bound, including a constant 1 per selected lag, the deletion allowance 1/8 and high-tail allowance 10^-8. The coefficient of G_i is sum_(j=i..h) 2^(-(j-i)) a_j_upper. The omitted low-level and initial-predecessor costs give a nonnegative R with
    0<=delta_J<=Z+R, ||R||_2<1/40.
Indeed ||l_i||_2<=8 when t_i<=1/4096, a(t)<=t^2/2 and a(t)<=t. The omitted low sum costs <=4/(3*4096^2); the predecessor costs <=8*17/8192. The omitted high sum is <=4*384 exp(-64). Thus the same coupling proof as #149 works on this smaller range, and E Z, Var Z have exact independent truncated-geometric moment bounds:
    E G=r(1-r^K)/(1-r),
    E G^2=r[(1+r)-((2K+1)-(2K-1)r)r^K]/(1-r)^2.
The full geometric has mean r/(1-r), variance r/(1-r)^2.

Define r_J=5K3_J/(6V_J L), and let rlo=(5/6)J3min/vmax rounded down, rhi=(5/6)J3/det rounded up. Write A0=5-rlo, B0=5-rhi. The certificate checks A0>=B0>=0. Pointwise
    |5-delta_J-r_J| <= max(A0,Z-B0)+R.
For 0<=f<1, the identity
    (1-f^2)(y^2-A0^2)+(fy-A0)^2=(y-f A0)^2
implies
    max(A0,Z-B0)^2 <= A0^2+(Z-B0-f A0)^2/(1-f^2).
Thus with any f=i/16, i=0..15, the L2 norm of the effective shift is at most
    sqrt(A0^2+(Var Z+(E Z-B0-f A0)^2)/(1-f^2))+1/40.
Take the best of the four cutoffs and sixteen f's. The outward moment boxes pay the squared distance to E Z by the maximum at the two mean endpoints. Denote the resulting upper norm by A. This improves on bounding the skewness by an additional independent triangle-inequality term.

## 4. Retain the conditional cubic phase; exact integrated completion of squares

Put s=theta sqrt(V), alpha_J=V_J/V, b_J=(mu_J-k)/sqrt(V), eta_J=K3_J/(6 V^(3/2)). Use the cubic approximation to each centered conditional characteristic function, including its true phase:
    G(s)=E exp(-alpha_J s^2/2 + i(b_J s-eta_J s^3)).
The cosine inequality cos x>=1-x^2/2 and the Gaussian moments
    integral_0^infinity s^(2r) exp(-alpha s^2/2) ds
      = g (2r-1)!! alpha^(-r-1/2), g=sqrt(pi/2),
give a lower bound for its integrated curvature
    integral s^2 Re G(s) ds >= g E[
      alpha_J^(-3/2)
      -(3/2) alpha_J^(-5/2)(b_J-5 eta_J/alpha_J)^2
      -15 eta_J^2 alpha_J^(-9/2)].
Indeed the uncompleted squared phase contributes 3 b^2 alpha^-5/2 -30 b eta alpha^-7/2 +105 eta^2 alpha^-9/2, with 3(alpha b-5eta)^2+30eta^2 as numerator. The residual loss is 15, not 105/2. Also b_J-5 eta_J/alpha_J=(5-delta_J-r_J)/sqrt(V/L^2), since k=mu-5L. The last term equals (5/12)(K3_J^2/V_J^3)alpha_J^(-3/2).
Convex Jensen for alpha^(-3/2) and the exact shift bound therefore give the lower budget
    g [(1+D/(v_l n))^(-3/2)
       -(3/2) A^2/(n v_l a_min^(5/2))
       -(5/12) J3^2/(n det^3 a_min^(3/2))].              (G3)
This integrates the actual skewness correlation before making any uniform estimates.

## 5. Fourth log derivative bound without any good-event omissions

For one Bernoulli bit of tilt p=p(t), let H(y)=log(1-p+p exp(iy))-ipy, using the continuous log along the real segment. Since p<1/2 there is no zero. Set Q_y=p exp(iy)/(1-p+p exp(iy)), v=p(1-p), D_y=|1-p+p exp(iy)|^2. Direct differentiation gives
    H''''(y)=Q_y(1-Q_y)(1-6Q_y(1-Q_y)),
    |Q_y(1-Q_y)|=v/D_y.
Moreover multiplying the last factor by D_y gives absolute numerator |(1-p)^2 exp(-iy)+p^2 exp(iy)-4v|<=1+2v<=3/2. Thus |H''''(y)|<=(3/2)v/D_y^2.
If |theta| L<=B=1/3 and y=w theta, then
    D_y=1-4v sin^2(y/2)>=1-v y^2>=1-(9/16)B^2
because t^2 v(t)<=t^2 exp(-t)<=4/e^2<9/16. This holds also for a doubled bit at its own stride and tilt. Taylor with integral remainder yields
    |H(y)+v y^2/2+i v(1-2p)y^3/6|
      <= v |y|^4/[16(1-9B^2/16)^2].
Sum the log error over all bits, including every high stride. There is no need to omit one or two factors in a product telescope.

For beta=|theta| L<=B', using only levels j>=-3 with B't_upper<=2, the group modulus exponent is bounded below by beta^2 t^2 times
    min(2v(t)(1-(B't/2)^2/6)^2,4v(2t)(1-(B't)^2/6)^2)/2.
This is sin x>=x(1-x^2/6) for 0<=x<=2. Floor factors and endpoints give damp(rs,n,B') in the script. Two unit deletions cost <=beta^2, since t^2 v(t)<1 per bit. The resulting exp(-d' s^2) holds on every path. At B=1/3 take d=min(damp/v_u,a_min/2), so both the actual log exponent and its cubic approximation have real parts <=-d s^2. Integrate the complex exponential along the line segment between the two log exponents. The centered characteristic function psi therefore satisfies
    |psi(s)-G(s)| <= exp(-d s^2) E4 s^4,
    E4=B4/[16(1-9 B^2/16)^2 v_l^2 n].                  (ERR3)
After multiplying by s^2 and integrating the error is <= E4 I_d(6), I_d(r)=integral_0^infinity s^r exp(-d s^2) ds. This removes the sixth-degree approximation-error term of the Gaussian-mixture proof. The remaining cubic term in (G3) is integrated with the *actual conditional* variance instead of the weaker all-path damping.

## 6. Complete Fourier tail and discrete multiplier

For B<=beta<=1/u split at fixed knots i/12, i=5..24, stopping at the endpoint bound 1/a. For a subinterval [l,h] use damp(rs,n,h)/v_u and integrate its Gaussian envelope from l sqrt(n v_l) to infinity. This overcounts but covers the complete intermediate region.

For 1/w*<=|theta|<=1 choose the least dyadic w with w|theta|>=1. Then w<=w*, x=w|theta| in [1,2]. The group exponent is at least x times
    min(4v(u)*25/144, 2v(2u)*81/200).
The first follows from sin(x/2)>=5x/12. For the second, concavity of sin on [1,2] and sin(1)>=5/6, sin(2)>=9/10 give sin(x)>=5/6+(x-1)/15. Its squared lower line divided by x decreases on [1,2], with endpoint value 81/200. (The sine bounds follow from the alternating Taylor polynomial.) The number of surviving groups is >=m/w-3 >=(1-3/n)m/w, including the two deletions and floor. Use the interval lower variances at u=b, and m|theta|>=sqrt(n)*s/sqrt(v_u). Thus the exponential tail rate is the positive rate in the script, starting at sqrt(n v_l)/b. This is a stronger actual dyadic group tail than a fixed global crude constant.

For 1<=|theta|<=pi, the #149 unit-bit argument yields 2exp(-sqrt(n)*s/80) starting at 8sqrt(n v_l): on l_0<=m/2 there are >=m-2 unit bits, v(lambda)>=3/16, sin^2(theta/2)>=1/5, so modulus <=exp(-m/16). The complement probability <=exp(-m/8) follows from r_0<=5/8. Since theta<=pi<4 and v_u<25/16 the stated rate follows.

With h_j=z^j F[j]/F(z), lattice inversion gives b'=pi sqrt(V) h_k and d'=pi V^(3/2)(2h_k-h_(k-1)-h_(k+1)) as the integrals of Re psi and 2V(1-cos(s/sqrt(V))) Re psi over [0,pi sqrt(V)]. The latter multiplier is between 0 and s^2, with difference <=s^4/(12V). In the low region compare to (G3) using ERR3 and this multiplier error, paid by I_(a_min/2)(4)/(12 n v_l). Also subtract the Gaussian-modulus tail from s0=B sqrt(n v_l), and the complete actual tails above. For b' use I_d(0) plus the actual tails with weight 1. This gives exactly the lower and upper budgets checked by the rational script.

## 7. Executed certificate and result

The companion exact Python reproducer checks 128 closed u-cells and 21 closed N-cells, 2,688 boxes. The N grid starts at 192, with step floor(N/64) below 224 and floor(N/16) thereafter, ending at 384. All pass/fail comparisons are rational with outward rounding denominator 10^24. Exponentials use Taylor enclosure on [0,1] and squaring (x>=128 has exp(-x)<10^-24); square roots use integer isqrt. Gaussian integrals use sqrt(pi)/2<9/10 and recurrence, tails use the tangent exponent. The g lower 6/5 is applied for positive bracket, upper 9/7 for negative bracket. Every box passes d'>1/20 and b'<=3. Minimum displayed lower bound 0.060414177..., maximum upper bound 1.620367047 (display-only).

Since actual h is nonnegative, positive d' implies h_k>0 and t=(2h_k-h_(k-1)-h_(k+1))/h_k lies in [1/(60V),2]. AM-GM gives relative Turan margin >=t-t^2/4>=t/2>=1/(120V). Exponential untilting cancels from the normalized Turan ratio. As V<=m^2 (v<=1/4, m_i<=m/w_i, sum w_i<2m), the claimed margin follows.

## 8. Exact overlap, limitations and verification

The shifted reference location k(lambda)=mu(lambda)-5/lambda is continuous, and our interval meets #149 at N=384 with exactly the same shift. For m>=2^19 both domains have lambda<=1/8 over the needed range. At N=192 the deficit is
    c-k <= m sum_(j>=0) tanh(96/2^j)+5m/192
        <= m(7+2/3+3/4+5/192) < (17/2)m.
Use tanh<=1 for j=0..6, tanh(3/4)<2/3 for j=7 (e^(3/2)<5), and tanh x<=x for the remaining geometric tail. By continuity, #147/#142/#143/#149 plus this result cover the lower prefix through c-(17/2)m at m>=2^19, at paper level only. These other analytic arguments remain unverified; in particular no claim is made about an independently verified full prefix. For the core, the appropriate actual center is c-1 and reflection follows from the exact path symmetry.

Concurrent #150, #153 and #154 give complementary exact-convolution or actual-centered bounds. This candidate reaches further inward than the #149/#153/#154 thresholds but still leaves a substantial shoulder between the central bands (e.g. max(4m,11H/2) at their stated row thresholds) and 17m/2. The finite rows and all source-level analytic Lean formalization remain open. This is not a terminal theorem. The added Lean module contains only elementary identities/payment candidates, not the full analytic argument. Local lean/lake/elan/gh were absent and direct git DNS failed; board and branch operations used connector equivalents. Initial exploratory numerical diagnostics preceded registration on #152, exact checks followed it. No protected/existing source was changed. Pinned verification command python3 scripts/check_research.py --base origin/main was not runnable locally; CI and kernel/axiom audit plus independent mathematical review are necessary. Keep #1 and #152 open.

## Executable certificate source

The audit admits Markdown notes only, so the exact certificate script formerly named `cubic-phase-shoulder-exact.py` is preserved verbatim here.

```python
from fractions import Fraction as F
from math import isqrt, factorial, comb
from functools import lru_cache
import sys,time
Q=10**24

def lo(x):
    x=F(x);return F(x.numerator*Q//x.denominator,Q)
def hi(x):return -lo(-x)
def sqrtlo(x):
    x=F(x);return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def sqrthi(x):return sqrtlo(x)+F(1,Q)
@lru_cache(maxsize=80000)
def ex(x):
    x=F(x);assert x>=0
    # For a tiny tail, a coarser safe upper enclosure suffices.
    if x>=128:return F(0),F(1,Q)
    k=0
    while x>1:x/=2;k+=1
    s=term=F(1)
    for j in range(1,25):term*=x/j;s+=term
    rem=term*x/25/(1-x/26)
    a,b=lo(1/(s+rem)),hi(1/s)
    for _ in range(k):a,b=lo(a*a),hi(b*b)
    return a,b

def powbox(r,k):
    a=b=F(1);l=h=r
    while k:
        if k&1:a,b=lo(a*l),hi(b*h)
        k//=2
        if k:l,h=lo(l*l),hi(h*h)
    return a,b

@lru_cache(maxsize=80000)
def geom(r,K):
    assert 0<=r<1 and K>=0
    if K>=4096:return lo(r/(1-r)),hi(r/(1-r)),hi(r/(1-r)**2)
    l,h=powbox(r,K)
    ml=lo(r*(1-h)/(1-r));mh=hi(r*(1-l)/(1-r))
    e2=hi(r*((1+r)-((2*K+1)-(2*K-1)*r)*l)/(1-r)**2)
    return ml,mh,hi(max(0,e2-ml*ml))

def I(d,r):
    assert d>0 and r%2==0
    b=hi(F(9,10)/sqrtlo(d)) # sqrt(pi)/2<9/10
    for j in range(1,r//2+1):b=hi(b*(2*j-1)/(2*d))
    return b

def tailgauss(d,a,r):
    assert d>0 and a>0
    return hi(ex(d*a*a)[1]*sum(F(comb(r,j)*factorial(j))*a**(r-j)/(2*d*a)**(j+1) for j in range(r+1)))
def tailexp(d,a,r):
    assert d>0 and a>0
    return hi(ex(d*a)[1]*sum(F(comb(r,j)*factorial(j))*a**(r-j)/d**(j+1) for j in range(r+1)))

@lru_cache(maxsize=256)
def rows(a,b):
    ans=[]
    for j in range(-12,7):
        tl,tu=a*F(2)**j,b*F(2)**j
        yl,yh=ex(tu)[0],ex(tl)[1]
        pl,ph=lo(yl/(1+yl)),min(F(1,2),hi(yh/(1+yh)))
        p2l,p2h=lo(yl*yl/(1+yl*yl)),min(F(1,2),hi(yh*yh/(1+yh*yh)))
        vl,vh=lo(pl*(1-pl)),min(F(1,4),hi(ph*(1-ph)))
        v2l,v2h=lo(p2l*(1-p2l)),min(F(1,4),hi(p2h*(1-p2h)))
        ac=min(tu,hi(2*tu*min(ph-p2l,yh*(1-yl)/((1+yl)*(1+yl*yl)),tu/4)))
        assert ac>=0
        r=hi(1-2*vl)
        j3u=hi(tu**2*max(2*vh*(1-2*pl),8*v2h*(1-2*p2l)))
        j3l=lo(tl**2*min(2*vl*(1-2*ph),8*v2l*(1-2*p2h)))
        b4=hi(tu**3*max(2*vh,16*v2h))
        vd=hi(tu**2*max(0,4*v2h-2*vl))
        ans.append(dict(j=j,tl=tl,tu=tu,pl=pl,ph=ph,vl=vl,vh=vh,v2l=v2l,v2h=v2h,ac=ac,r=r,j3u=j3u,j3l=j3l,b4=b4,vd=vd))
    return ans

def damp(rs,N,B):
    ans=F(0)
    for r in rs:
        j,t,u,v,v2=r['j'],r['tl'],r['tu'],r['vl'],r['v2l']
        if j < -3 or B*u>2:continue
        g=min(2*v*(1-(B*u/2)**2/6)**2,4*v2*(1-(B*u)**2/6)**2)
        ans+=lo(t*g*(1-u/N)/2)
    return ans-F(1,N) # deletion of <=2 bits, no further omissions

def dominator(rs,U,cut,AA,BB):
    K=F(1,8)+F(1,10**8)
    selected=[r for r in rs if r['j']<=cut]
    for r in rs:
        if r['j']>cut:K+=hi(r['ac']*U/r['tl'])
    K+=sum(r['ac'] for r in selected)
    ml=mh=K;var=F(0)
    for i,r in enumerate(selected):
        c=sum(s['ac']*F(1,2)**j for j,s in enumerate(selected[i:]))
        a,b,v=geom(r['r'],int(U/r['tl']))
        ml+=lo(c*a);mh+=hi(c*b);var+=hi(c*c*v)
    assert AA>=BB>=0
    # For x>=0, max(A,(x-B))^2 <= A^2 + C*(x-cent)^2.
    # cent=B+f*A, d=(1-f)*A and C=A^2/[d*(2*A-d)]=1/(1-f^2).
    ms=AA*AA+var+max((ml-BB)**2,(mh-BB)**2)
    for i in range(1,16):
        f=F(i,16);c=BB+f*AA
        ms=min(ms,AA*AA+(var+max((ml-c)**2,(mh-c)**2))/(1-f*f))
    return sqrthi(ms)+F(1,40)

def verify(a,b,n,U,B=F(1,3)):
    rs=rows(a,b)
    vs=[r for r in rs if r['j']>=-3]
    vl=sum(lo(2*r['tl']*r['vl']*(1-r['tu']/n)) for r in vs)
    vu=sum(hi(2*r['tu']*r['vh']) for r in rs)+F(1,8192)+F(1,10**8)
    assert vl>1 and vu<F(25,16)
    det=sum(lo(r['tl']*min(2*r['vl'],4*r['v2l'])*(1-r['tu']/n)) for r in vs)-F(1,128*n)
    vmax=sum(hi(r['tu']*max(2*r['vh'],4*r['v2h'])) for r in rs)+F(1,4096)+F(1,10**8)
    amin=lo(det/vu)
    d=min(lo(damp(rs,n,B)/vu),amin/2)
    assert amin>0 and d>0
    J3=sum(r['j3u'] for r in rs)+F(1,10**6)
    J3min=max(F(0),sum(lo(r['j3l']*(1-r['tu']/n)) for r in vs)-F(1,128*n))
    B4=sum(r['b4'] for r in rs)+F(1,10**6)
    rlo=lo(F(5,6)*J3min/vmax);rhi=hi(F(5,6)*J3/det)
    shift=5;AA=shift-rlo;BB=shift-rhi
    assert AA>=BB>=0
    A=min(dominator(rs,U,cut,AA,BB) for cut in range(1,5))
    D=F(1,10**5)
    for r in rs:
        if r['vd']:
            cap=U/r['tl']
            if r['pl']>0:cap=min(cap,F(3,2)/r['pl'])
            D+=hi(r['vd']*cap)
    av=1+D/(vl*n)
    base=1/(av*sqrthi(av))-F(3,2)*A*A/(n*vl*amin**2*sqrtlo(amin))-F(5,12)*J3**2/(n*det**3*amin*sqrtlo(amin))
    # Even if base is negative, use upper bound on g for a valid diagnostic.
    gaussian=(F(6,5) if base>=0 else F(9,7))*base
    e4=hi(B4/(16*(1-F(9,16)*B*B)**2*vl*vl*n))
    error=e4*I(d,6)
    s1=sqrtlo(n*vl);s0=s1*B
    # beta <= 1/u, split at universal fixed knots.
    grid=[B]+[F(i,12) for i in range(5,25) if F(i,12)>B]
    tails=[F(0),F(0)]
    for l,h in zip(grid[:-1],grid[1:]):
        if l>=1/a:break
        h=min(h,1/a)
        db=lo(damp(rs,n,h)/vu);assert db>0
        for ix,r in enumerate((0,2)):tails[ix]+=tailgauss(db,s1*l,r)
    # At theta>=1/w*, use closest dyadic stride w<=w*, 1<=w*theta<=2.
    w0=next(r for r in rs if r['j']==0)
    rate=lo(min(4*w0['vl']*F(25,144),2*w0['v2l']*F(81,200))*(1-F(3,n))/sqrthi(vu)*sqrtlo(n))
    assert rate>0
    for ix,r in enumerate((0,2)):
        tails[ix]+=tailexp(rate,s1/b,r)+2*tailexp(sqrtlo(n)/80,8*s1,r)
    reference=tailgauss(amin/2,s0,2)+I(amin/2,4)/(12*n*vl)
    lower=lo(gaussian-error-tails[1]-reference)
    upper=hi(I(d,0)+tails[0])
    return lower,upper,A,amin,d,vl,vu,gaussian,error,tails[1],reference,rlo,rhi

def run(start=224,end=384,ucells=128,ncells=64,ilo=0,ihi=None):
    ns=[];cur=start
    while cur<end:
        step=max(1,cur//ncells) if cur<224 else cur//16;nxt=min(end,cur+step);ns.append((cur,nxt));cur=nxt
    print('N boxes',len(ns),'u boxes',ucells,'ranges',start,end,ilo,ihi,flush=True)
    worst=None;maxupper=0;maxA=0;t0=time.time();count=0
    for i in range(ilo,ucells if ihi is None else ihi):
        a=F(ucells+i,2*ucells);b=F(ucells+i+1,2*ucells)
        for n,U in ns:
            z=verify(a,b,n,U)
            if worst is None or z[0]<worst[0][0]:worst=(z,i,n,U)
            maxupper=max(maxupper,z[1]);maxA=max(maxA,z[2])
            if z[0]<=F(1,20) or z[1]>3:
                print('FAIL',i,n,U,[float(x) for x in z],flush=True);return False
            count+=1
        if i%8==0:print('progress',i,'min',float(worst[0][0]),'upper',float(maxupper),'sec',round(time.time()-t0,1),flush=True)
    print('PASS',count,'worst',worst[1:],list(map(float,worst[0])),'upper',float(maxupper),'maxA',float(maxA),'sec',time.time()-t0,flush=True)
    return True
if __name__=='__main__':sys.exit(not run(*map(int,sys.argv[1:])))
```
