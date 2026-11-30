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

## Executable certificate source

The audit admits Markdown notes only, so the exact certificate script formerly named `cubic-phase-centered-average-exact.py` is preserved verbatim here.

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
        if j < -5 or B*u>2 or u>N:continue
        g=min(2*v*(1-(B*u/2)**2/6)**2,4*v2*(1-(B*u)**2/6)**2)
        ans+=lo(t*g*(1-u/N)/2)
    return ans-F(1,N) # deletion of <=2 bits, no further omissions

@lru_cache(maxsize=80000)
def geomtrunc(r,C):
    if C==0:return F(0),F(0)
    m,k=F(C,2),F(2*C+1,3)
    if r<1:
        m=min(m,r/(1-r));k=min(k,(1+r)/(1-r))
        if C<=2048 and r>0:
            l,h=powbox(r,C+1);g=1-r
            zlo=(1-h)/g
            c=C+1-C*r
            s1lo=(r-h*c)/g**2;s1hi=(r-l*c)/g**2
            coeff=(C+1)**2-(2*C*C+2*C-1)*r+C*C*r*r
            s2hi=(r*(1+r)-l*coeff)/g**3
            assert coeff>=0 and s1hi>=0 and s2hi>=0
            if zlo>0:m=min(m,s1hi/zlo)
            if s1lo>0:k=min(k,s2hi/s1lo)
    return hi(m),hi(k)

def innovation(rs,U,rlo,rhi,h=F(7,2)):
    ms=[];ks=[]
    for r in rs:
        C=int(U/r['tl']);m,k=geomtrunc(r['r'],C);coef=2*r['tu']*r['ph']
        ms.append(hi(coef*m));ks.append(hi(coef*k))
    h0=h-1;A2=h0*h0;tail=F(0)
    for m,k in reversed(list(zip(ms,ks))):
        A2+=hi(max(F(0),k+2*tail-2*h0)*m);tail+=m
    rounding=sum(hi(r['tu']*r['ph']/2) for r in rs)+F(1,1000)
    return sqrthi(A2)+max(1-rlo,rhi-1)+rounding,rounding

def lagmoments(rs,U):
    M,S=F(5),F(64);out=[]
    for r in rs:
        C=int(U/r['tl']);m,k=geomtrunc(r['r'],C);e2=hi(m*k)
        s=min(F(C*C),hi((S+2*M+1)/4+(M+1)*m+e2))
        m=min(F(C),hi((M+1)/2+m))
        if r['pl']>0:
            m=min(m,hi(F(3,2)/r['pl']));s=min(s,hi((F(5,2)/r['pl'])**2))
        M,S=m,s;out.append((M,sqrthi(S)))
    return out

def envelopes(rs,ms,n,vl,vu,B):
    d0=dm=ml=sl=F(0)
    for r,(M,S) in zip(rs,ms):
        j,t,u,v,v2=r['j'],r['tl'],r['tu'],r['vl'],r['v2l']
        if j < -5 or B*u>2 or u>n:continue
        g0=lo(2*v*(1-(B*u/2)**2/6)**2);g1=lo(4*v2*(1-(B*u)**2/6)**2)
        c=t*(1-u/n)/2
        d0+=lo(c*g0);dm+=lo(c*min(g0,g1))
        loss=hi(u*u*max(F(0),g0-g1)/(2*n*vl));ml+=hi(loss*M);sl+=hi(loss*S)
    d0=lo((d0-F(1,n))/vu);dm=lo((dm-F(1,n))/vu)
    assert d0>=dm>0
    gap=d0-dm
    if gap==0:return dm,d0,F(0),F(0)
    eps=min(F(1),hi(ml/gap));eps2=min(eps,hi((sl/gap)**2))
    return dm,d0,eps,eps2

def Itr(d,r,A=None):
    if A is None:return I(d,r)
    b=min(A,hi(F(9,10)/sqrtlo(d)))
    exl=ex(d*A*A)[0]
    for j in range(1,r//2+1):b=hi(max(F(0),((2*j-1)*b-A**(2*j-1)*exl)/(2*d)))
    return b

def aveint(env,r,A=None,tail=None):
    dm,d0,e,e2=env;gap=d0-dm
    fun=lambda d,k: Itr(d,k,A) if tail is None else tailgauss(d,tail,k)
    v0=fun(d0,r);v1=fun(dm,r)
    return hi(min((1-e)*v0+e*v1,(1-e2)*v0+e2*v1+(e-e2)*gap*fun(d0,r+2)))

def verify(a,b,n,U,B=F(3,8)):
    rs=rows(a,b)
    vs=[r for r in rs if r['j']>=-5 and r['tu']<=n]
    vl=sum(lo(2*r['tl']*r['vl']*(1-r['tu']/n)) for r in vs)
    vu=sum(hi(2*r['tu']*r['vh']) for r in rs)+F(1,8192)+F(1,10**8)
    assert vl>1 and vu<F(25,16)
    det=sum(lo(r['tl']*min(2*r['vl'],4*r['v2l'])*(1-r['tu']/n)) for r in vs)-F(1,2048*n)
    vmax=sum(hi(r['tu']*max(2*r['vh'],4*r['v2h'])) for r in rs)+F(1,4096)+F(1,10**8)
    amin=lo(det/vu)
    d=min(lo(damp(rs,n,B)/vu),amin/2)
    assert amin>0 and d>0
    J3=sum(r['j3u'] for r in rs)+F(1,10**6)
    J3min=max(F(0),sum(lo(r['j3l']*(1-r['tu']/n)) for r in vs)-F(1,2048*n))
    B4=sum(r['b4'] for r in rs)+F(1,10**6)
    rlo=lo(F(5,6)*J3min/vmax);rhi=hi(F(5,6)*J3/det)
    A,R=innovation(rs,U,rlo,rhi)
    assert amin>=F(5,8)
    D=F(1,10**5)
    for r in rs:
        if r['vd']:
            cap=U/r['tl']
            if r['pl']>0:cap=min(cap,F(3,2)/r['pl'])
            D+=hi(r['vd']*cap)
    # Recenter the cubic phase at the integrated optimal shift.
    hmax=hi(J3/(6*sqrtlo(n)*det*sqrtlo(det)))
    plane=1-3*D/(2*vl*n)-(F(11,4)+F(25,8)*hmax/(amin**2*sqrtlo(amin)))*A*A/(n*vl)-F(5,12)*J3**2/(n*det**3*amin*sqrtlo(amin))
    av=1+D/(vl*n)
    base=max(plane,1/(av*sqrthi(av))-F(3,2)*A*A/(n*vl*amin**2*sqrtlo(amin))-F(5,12)*J3**2/(n*det**3*amin*sqrtlo(amin)))
    # Even if base is negative, use upper bound on g for a valid diagnostic.
    gaussian=(F(6,5) if base>=0 else F(9,7))*base
    e4=hi(B4/(16*(1-F(9,16)*B*B)**2*vl*vl*n))
    ms=lagmoments(rs,U)
    env=envelopes(rs,ms,n,vl,vu,B)
    error=e4*aveint(env,6,A=B*sqrthi(U*vu))
    s1=sqrtlo(n*vl);s0=s1*B
    grid=[B]+[x for x in [F(7,16),F(1,2),F(5,8),F(3,4),F(1),F(3,2),F(2),F(3),F(4)] if x>B]
    tails=[F(0),F(0)]
    for l,h in zip(grid[:-1],grid[1:]):
        env2=envelopes(rs,ms,n,vl,vu,h)
        for ix,r in enumerate((0,2)):tails[ix]+=aveint(env2,r,tail=s1*l)
    rate=lo((1-F(3,4*n))*sqrtlo(n)/(10*sqrthi(vu)))
    assert rate>0
    for ix,r in enumerate((0,2)):
        tails[ix]+=tailexp(rate,4*s1,r)+2*tailexp(sqrtlo(n)/80,32*s1,r)
    env0=envelopes(rs,ms,n,vl,vu,F(0))
    reference=aveint(env0,2,tail=s0)+aveint(env0,4)/(12*n*vl*32**2)
    lower=lo(gaussian-error-tails[1]-reference)
    upper=hi(aveint(env,0,A=B*sqrthi(U*vu))+tails[0])
    return lower,upper,A,amin,d,vl,vu,gaussian,error,tails[1],reference,rlo,rhi,R

def run(start=224,end=384,ucells=128,ncells=64,ilo=0,ihi=None):
    ns=[];cur=start
    while cur<end:
        step=1 if cur<96 else (cur//32 if cur<128 else cur//8);nxt=min(end,cur+step);ns.append((cur,nxt));cur=nxt
    print('N boxes',len(ns),'u boxes',ucells,'ranges',start,end,ilo,ihi,flush=True)
    worst=None;maxupper=0;maxA=0;t0=time.time();count=0
    for i in range(ilo,ucells if ihi is None else ihi):
        a=F(ucells+i,2*ucells);b=F(ucells+i+1,2*ucells)
        for n,U in ns:
            z=verify(a,b,n,U)
            if worst is None or z[0]<worst[0][0]:worst=(z,i,n,U)
            maxupper=max(maxupper,z[1]);maxA=max(maxA,z[2]);count+=1
            if z[0]<=F(1,100) or z[1]>3:
                print('FAIL',i,n,U,[float(x) for x in z],flush=True);return False
        if i%8==0:print('progress',i,'min',float(worst[0][0]),'upper',float(maxupper),'sec',round(time.time()-t0,1),flush=True)
    print('PASS',count,'worst',worst[1:],list(map(float,worst[0])),'upper',float(maxupper),'maxA',float(maxA),'sec',time.time()-t0,flush=True)
    return True
if __name__=='__main__':sys.exit(not run(*map(int,sys.argv[1:])))
```
