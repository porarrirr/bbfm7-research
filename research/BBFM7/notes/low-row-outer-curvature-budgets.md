# Original-source reduced-row outer Fourier budgets

Root #1, task #228, refs #158, #149, #297, #329, #344, #348. Claim 7300418548.
This is a mathematical partial proof candidate and exact rational external diagnostic, not a kernel-certified actual-source curvature theorem. Only q=0, P_m=numB(2m), is asserted here.

## Large tilt

Use the actual tilted dyadic path law and reference Gaussian error formula of the pinned #158 note (head b843bbcbe2e06a4174219fa5d4f4655d3fb0aa77). Domain 2048<=m<=8192, z in (0,1/3], 49<=N=mz<=2731, integral k=mu(z)-1. This contains every large-tilt parameter needed by #348 for 2048<=m<8192.

The original-source root deletion count is zero; thus the old root-centered displacement budget starts at D=1 and the variance deletion charge at DV=0. All other previous absolute-error and retained damping estimates are valid with M=2048 as floor lower bound. First use #158's original cutoff choices and its error tests. Then for failures (not counterexamples) use the following improved displacement and acceptance.

The actual nonnegative deficit X is sum A_i l_i, where A_i=2 w_i(p_i-p_{i+1}), w_i=2^i, l_i are the true lags, and p_i=z^{w_i}/(1+z^{w_i}). Conditional excess e_i is dominated by independent capped geometric variables G_i via the inverse-CDF coupling of #149. Use ratio r_i=1-2v_i (upper endpoint allowed), caps floor(U/w_i) for m<=U. Independence is of the dominators only. The actual floor recursion gives
l_i <= 1-2^{-i}+sum_{j<=i}2^{-(i-j)}G_j.
For the prefix through cut h, replace A_i by their interval uppers and use deterministic l_i<=floor(U/w_i) above the cut. The resulting single fixed nonnegative affine random variable Z dominates X pathwise. Omitted scales w>=64 contribute at most 2U sum z^w, covered by the previous 10^-12 padding (U<=8192). The exact cap moments are E G=r(1-r^K)/(1-r) and E G^2=r[(1+r)-((2K+1)-(2K-1)r)r^K]/(1-r)^2 for r<1, otherwise G=K. In particular the lower bound used in subtracting the squared mean is a bound for this same capped distribution, not the uncapped geometric. Use independence only to evaluate Var Z. For 0<=X<=Z, (X-1)^2 <= (Z-1)^2+1; hence D <= min(old budget, sqrt(VarUpper+max((EZlo-1)^2,(EZhi-1)^2)+1)).
Here D denotes a chosen upper bound on the L2 norm, so the minimum of two certified uppers is valid.

Since only source log-concavity is required, no lower density estimate or normalized relative margin is needed: signed curvature integral >0 implies 2h(k)>h(k-1)+h(k+1)>=0, and AM-GM gives strict log-concavity. The tilt cancels from the Turan inequality. Thus it suffices that the r=2 absolute error of #158 be <6/5<sqrt(pi/2), the exact reference Gaussian curvature. Keep the lattice correction and outer tails from #158; allow additional rational cutoff choices. No inference from finite m sampling: the cells bound the real parameters uniformly, with m integer only for the floor estimates.

Executed exact Fraction diagnostics: initial 1406 passes / 305 failures of 1711 cells; all 305 retries accepted at depth zero, no failed leaves or missing cells. Old upper curvature error 1149805459708644489783329/1000000000000000000000000; retry maximum 190884417230279018233/160000000000000000000 (both strictly below 6/5). This is sufficient under the inherited analytic lemmas; it is not kernel replay.

## Moderate tilt

Domain 2048<=m<=8192, z in [1/3,8/9], integral k=mu(z)-4/(1-z). Use actual conditional path variance V_J and displacement mu_J-k, and write a=V_J/V, b=(mu_J-k)/sqrt(V). Retain #158's exact floor group variance lower a_min and expectation upper Ea<=av=1+D/(v_l*m), now with no root deletion. Use the same capped independent domination of X as above, with nonnegative shift S=4/(1-z), exact predecessor constant 1-2^{-i}, and (X-S)^2 <= (Z-S)^2+S^2. All caps are exact finite integers; upper tail omitted at w>=512 uses the original pad.

Use signed Bernoulli cubic cost v|1-2p|/6 and fourth max(v(1-3v),3v^2)/24 as in #329; interval upper products use appropriate lower p or v and upper v. In deterministic angular reserve, at most two omitted factors remove at most two groups per level and no deletion is needed for q=0; tail reserve uses no omission. Preserve all lattice and outer-arc costs of #158.

For curvature improve the Gaussian mixture estimate by rescaling the #344 joint inequality. With g(a,b)=(1-b^2/a)exp(-b^2/(2a))/(a sqrt(a)), and c=min(1,a_min/(16/25))>0, we have g(a,b)=c^(-3/2)g(a/c,b/sqrt(c)). The new normalized signed Gaussian lower budget is
c^(-3/2)(5/2-(3/2)av/c-(13/5)A^2/(v_l*m*c)).
It is valid because a/c>=16/25, uses only first variance and second phase moments (which may be dependent), and remains a valid signed bound before requiring positive net curvature. In code choose it when positive and maximize with #158's old Jensen Gaussian lower bound. Multiplying a positive base by the lower bound 6/5 for sqrt(pi/2) is legitimate. The exact shifted Gaussian integral and all source substitutions remain kernel proof obligations, not axioms.

Executed rational diagnostics: 128 initial boxes, 121 pass with improved budget; 7 fail and are subdivided in the row/tilt coordinates. All 28 terminal subboxes pass (49 nodes including internal failures). No failed leaves. Total 149 accepted leaf boxes; minimum lower signed curvature 5399317258669214334603/1000000000000000000000000 (>0), and initial minimum 903425060357522893357/50000000000000000000000. Only strict log-concavity is claimed mathematically, not #158's stronger quantitative relative margin.

## Relation to coverage

#348's exact low-row parameter chain uses edge k<=99 (#297), large tilt mz>=49, moderate tilt, shift five N>=384 if m>3200 (#149's stated domain already covers those rows), shift four N>=128 (#344 and matching adjacent cells), and central witnesses (#345). These new cells remove the formerly uncovered low-row large/moderate parameter budgets at the mathematical/external-certificate level. They do not certify #297's edge, #149/#344 actual analytic instantiations, #345's coarse witnesses, or the finite base in Lean. Direct q=0 avoids the separate positive-core count absorption for this route. No terminal proof or threshold reduction in verified Lean is claimed.

Local Lean/Lake/gh absent, direct git DNS failed. Required check_research.py not run locally. Exact-head CI and independent mathematical review needed. No protected source changes. Keep #1 and #228 open.

## Reproduction

Run the following single Python file. Every acceptance uses Fraction arithmetic or integer operations; output may be slower without cached moment functions. The base formulas are the pinned #158 reproducer specialized as described above.
```python
from fractions import Fraction as Q
from math import isqrt, factorial, comb, ceil
from functools import lru_cache
import sys

S=10**24
M=2048
pad=Q(1,10**12)
def down(x):
    x=Q(x);return Q(x.numerator*S//x.denominator,S)
def up(x):return -down(-x)
def sqlo(x):
    x=Q(x);return Q(isqrt(x.numerator*S*S//x.denominator),S)
def squp(x):return sqlo(x)+Q(1,S)
@lru_cache(maxsize=100000)
def ex(x):
    x=Q(x);assert x>=0
    if x>=64:return up(Q(10,27)**min(100,int(x)))
    k=0
    while x>1:x/=2;k+=1
    v=t=Q(1)
    for i in range(1,25):t=t*x/i;v+=t
    v=up(1/v)
    for _ in range(k):v=up(v*v)
    return v
def I(d,r):
    assert d>0
    v=squp(Q(22,7)/(4*d))
    for j in range(2,r+1,2):v=up(v*(j-1)/(2*d))
    return v
def TG(d,a,r):
    assert d>0 and a>0
    return up(ex(d*a*a)*sum(comb(r,j)*factorial(j)*a**(r-j)/
                            (2*d*a)**(j+1) for j in range(r+1)))

def highbounds(n,u,zl,zh):
    rows=[]
    for w in [1,2,4,8,16,32]:
        x=zl**w;y=zh**w
        pl=down(x/(1+x));ph=up(y/(1+y))
        ql=down(x*x/(1+x*x));qh=up(y*y/(1+y*y))
        vl=down(pl*(1-pl));vh=up(ph*(1-ph))
        v2l=down(ql*(1-ql));v2h=up(qh*(1-qh))
        Vlo=down(zl**(w-1)/(1+y)**2);Vhi=up(zh**(w-1)/(1+x)**2)
        Wlo=down(zl**(2*w-1)/(1+y*y)**2);Whi=up(zh**(2*w-1)/(1+x*x)**2)
        rows.append((w,pl,ph,ql,qh,vl,vh,v2l,v2h,Vlo,Vhi,Wlo,Whi))
    vlo=down(sum(2*r[0]*r[9]*(1-Q(r[0],M)) for r in rows))
    vhi=up(sum(2*r[0]*r[10] for r in rows)+Q(1,10**12))
    D=Q(1);DV=Q(0);B3=B4=Q(0)
    L1=Q(1,2);L2=Q(7,8)
    for i,(w,pl,ph,ql,qh,vl,vh,v2l,v2h,Vlo,Vhi,Wlo,Whi) in enumerate(rows):
        if i:
            x=zh**(w//2);rho=up(x*(1+x)/(2*(1+x*x)))
            cap=up(u*zh**(w-1)/w)
            L1=min(up(Q(1,2)+ph/2+rho*L1),cap)
            L2=min(up(Q(7,8)+ph/2+rho*L2),cap)
            rat=down(zl**w*(1+zl**w)/(1+zl**(2*w)))
            D+=up(2*w*(1-rat)*L2)
        rrlo=down(zl**w*(1+zl**w)/(1+zh**(2*w))**2)
        rrhi=up(zh**w*(1+zh**w)/(1+zl**(2*w))**2)
        DV+=up(w*w*max(abs(2*(1-pl)-4*rrlo),abs(2*(1-ph)-4*rrhi))*L1)
        B3+=up(w*w*max(2*Vhi*(1-2*vl),8*Whi*(1-2*v2l)))
        B4+=up(w**3*max(2*Vhi,16*Whi))
    pad=Q(1,10**12)
    return vlo,vhi,D+pad,DV+pad,B3+pad,B4+pad,rows

def highcheck(b,n,u,zhi,f,a):
    vlo,vhi,D,DV,B3,B4,rows=b
    v0=rows[0][9]
    good=2*(1-f-Q(2,M))*v0*(1-a*a/24)**2
    for w,_,_,_,_,_,_,_,_,Vlo,_,Wlo,_ in rows[1:]:
        if w*a<=2:
            good+=w*max(0,1-Q(3*w,M))*min(
                2*Vlo*(1-(w*a/2)**2/6)**2,4*Wlo*(1-(w*a)**2/6)**2)
    d=down(good/(2*vhi))
    dh=down(Q(1,5)*2*(1-f-Q(1,M))*v0/vhi)
    d1=down(Q(1,5)*(1-Q(2,M))*v0/vhi)
    d2=down(Q(1,5)*(Q(1,2)-Q(2,M))*v0/vhi)
    e1=ex(2*f*n/(1+zhi)**2);e2=ex(n/(1+zhi)**2)
    e3=ex(Q(3,2)*n/(1+zhi)**2)
    sm=Q(22,7)*squp(vhi*u);s0=a*sqlo(vlo*n)
    c2=up((D*D+DV)/(2*vlo*n))
    c4=up((D*B3/6+B4/24)/(vlo*vlo*n))
    c6=up(B3*B3/(72*vlo**3*n))
    ret=[]
    for r in [0,2]:
        err=(c2*I(d,r+2)+c4*I(d,r+4)+c6*I(d,r+6)+
             e1*(I(d1,r)+2)+e2*I(d2,r)+e3*sm**(r+1)/(r+1)+
             TG(dh,s0,r)+TG(Q(1,2),s0,r)+(0 if r==0 else Q(1,2)/(vlo*n)))
        ret.append(up(err))
    return ret


# Same exact formulas as in the local diagnostic. Only acceptance matters;
# float is not used for any comparison.
def high(end):
    assert 2*64**3*Q(1,3)**63*max(16,4*65538)<pad
    fs=[Q(1,6),Q(1,8),Q(1,5),Q(1,12),Q(1,4),Q(1,3)]
    aas=[Q(1),Q(3,4),Q(5,4),Q(3,2)]
    L=49;cnt=0;max0=max2=Q(0);failed=[]
    while L<end:
        U=min(end,L+max(1,L//16));Z=min(Q(1,3),Q(U,M));nc=max(1,ceil(128*Z))
        for j in range(nc):
            zl=Z*j/nc;zh=Z*(j+1)/nc;n=max(L,zl*M)
            b=highbounds(n,U,zl,zh)
            for f,a in ((f,a) for f in fs for a in aas):
                e=highcheck(b,n,U,zh,f,a)
                if e[0]<Q(21,100) and e[1]<Q(23,20):break
            else:
                failed.append((L,U,zl,zh,e));continue
            max0=max(max0,e[0]);max2=max(max2,e[1]);cnt+=1
        L=U
    print('HIGH initial',cnt,'failed',len(failed),'max',max0,max2,flush=True)
    return failed

@lru_cache(maxsize=100000)
def geom(r,K):
    if r==1:return Q(K),Q(K),Q(0)
    lo=hi=Q(1);l=h=r;k=K
    while k:
        if k&1:lo,hi=down(lo*l),min(Q(1),up(hi*h))
        k//=2
        if k:l,h=down(l*l),min(Q(1),up(h*h))
    ml=max(Q(0),down(r*(1-hi)/(1-r)))
    mh=min(Q(K),up(r*(1-lo)/(1-r)))
    e2=min(Q(K*K),up(r*((1+r)-((2*K+1)-(2*K-1)*r)*lo)/(1-r)**2))
    return ml,mh,up(max(Q(0),e2-ml*ml))

def improve(b,n,u,zl,zh):
    vlo,vhi,D,DV,B3,B4,rows=b
    U=min(8192,int(u/zl)) if zl else 8192
    if U<2048:return b
    ac=[];rs=[];caps=[]
    for w,pl,ph,ql,qh,vl,*_ in rows:
        x=zl**w;y=zh**w
        ac.append(up(2*w*min(ph-ql,y*(1-x)/((1+x)*(1+x*x)))))
        rs.append(min(Q(1),up(1-2*vl)));caps.append(U//w)
    for cut in range(len(ac)):
        base=up(pad+sum(ac[i]*(1-Q(1,2**i)) for i in range(cut+1))+
                sum(ac[i]*caps[i] for i in range(cut+1,len(ac))))
        ml=mh=base;var=Q(0)
        for j in range(cut+1):
            c=sum(ac[i]/2**(i-j) for i in range(j,cut+1))
            lo,hi,v=geom(rs[j],caps[j])
            ml+=down(c*lo);mh+=up(c*hi);var+=up(c*c*v)
        D=min(D,squp(var+max((ml-1)**2,(mh-1)**2)+1))
    return vlo,vhi,D,DV,B3,B4,rows

def best(b,n,u,zh):
    fs=[Q(1,16),Q(1,12),Q(1,10),Q(1,8),Q(1,6),Q(1,5),Q(1,4),Q(1,3),Q(1,24),Q(1,32)]
    aas=[Q(1,2),Q(5,8),Q(3,4),Q(3,8),Q(7,8),Q(1),Q(5,4),Q(3,2),Q(1,4)]
    v=Q(10**10)
    for f in fs:
        for t in aas:
            e=highcheck(b,n,u,zh,f,t)[1];v=min(v,e)
            if e<Q(6,5):return e
    return v

def high_retry():
    old=high(2731)
    pending=[(Q(n),Q(u),zl,zh,0) for n,u,zl,zh,_ in old]
    good=0;bad=[];maxe=Q(0);nodes=0
    while pending:
        L,U,zl,zh,d=pending.pop();nodes+=1
        n=max(L,zl*2048);u=min(U,zh*8192)
        if n>u:continue
        b=improve(highbounds(n,u,zl,zh),n,u,zl,zh)
        e=best(b,n,u,zh)
        if e<Q(6,5):good+=1;maxe=max(maxe,e);continue
        if d>=4:bad.append((L,U,zl,zh,e));continue
        if d%2==0:
            z=(zl+zh)/2;pending.extend([(L,U,zl,z,d+1),(L,U,z,zh,d+1)])
        else:
            t=(L+U)/2;pending.extend([(L,t,zl,zh,d+1),(t,U,zl,zh,d+1)])
    print('HIGH retry',good,'bad',len(bad),'nodes',nodes,'max',maxe)
    assert not bad
@lru_cache(maxsize=4096)
def rows(zl,zu):
    out=[]
    for w in [1,2,4,8,16,32,64,128,256]:
        x=zl**w;y=zu**w
        pl=down(x/(1+x));pu=up(y/(1+y))
        p2l=down(x*x/(1+x*x));p2u=up(y*y/(1+y*y))
        vl=down(pl*(1-pl));vu=min(Q(1,4),up(pu*(1-pu)))
        v2l=down(p2l*(1-p2l));v2u=min(Q(1,4),up(p2u*(1-p2u)))
        ac=up(2*w*min(pu-p2l,y*(1-x)/((1+x)*(1+x*x))))
        out.append((w,pl,pu,p2l,p2u,vl,vu,v2l,v2u,ac,min(Q(1),up(1-2*vl))))
    return out

def modbounds(m,u,zl,zu):
    rs=rows(zl,zu)
    pad=Q(1,10**12)
    vl=down(sum(2*w*v*(1-Q(w,m)) for w,_,_,_,_,v,_,_,_,_,_ in rs))
    vu=up(sum(2*w*v for w,_,_,_,_,_,v,_,_,_,_ in rs)+pad)
    amin=down((sum(w*min(2*v,4*v2)*(1-Q(w,m))
                    for w,_,_,_,_,v,_,v2,_,_,_ in rs))/vu)
    D=B3=B4=pad
    for w,pl,pu,p2l,p2u,v1,v2,v3,v4,ac,r in rs:
        cap=Q(u,w) if pl==0 else min(Q(3,2)/pl,Q(u,w))
        D+=up(w*w*max(0,4*v4-2*v1)*cap)
        B3+=up(w*w*max(2*v2*(1-2*pl),8*v4*(1-2*p2l)))
        B4+=up(w**3*max(2*max(v2*(1-3*v1),3*v2*v2),16*max(v4*(1-3*v3),3*v4*v4)))
    sl=4/(1-zl);su=4/(1-zu)
    As=[]
    for cut in range(len(rs)):
        base=up(pad+sum(r[-2]*Q(u,r[0]) for r in rs[cut+1:])+
                sum(r[-2]*(1-Q(1,2**i)) for i,r in enumerate(rs[:cut+1])))
        ml=mh=base;var=Q(0)
        for j,r in enumerate(rs[:cut+1]):
            c=sum(t[-2]/2**k for k,t in enumerate(rs[j:cut+1]))
            a,b,v=geom(r[-1],u//r[0])
            ml+=down(c*a);mh+=up(c*b);var+=up(c*c*v)
        As.append(squp(var+max((ml-sl)**2,(ml-su)**2,(mh-sl)**2,(mh-su)**2)+su*su))
    A=min(As)
    assert vl>0 and amin>0
    return rs,vl,vu,amin,D,B3,B4,A

def modcheck(b,m,u,a):
    rs,vl,vu,amin,D,B3,B4,A=b
    def damp(t,omit):
        return down(sum(w*max(0,1-Q((1+omit)*w,m))*min(
            2*v*(1-(t*w/2)**2/6)**2,4*v2*(1-(t*w)**2/6)**2)/2
            for w,_,_,_,_,v,_,v2,_,_,_ in rs if t*w<=2)/vu)
    d=damp(a,2)
    if d<=0:return Q(-1),Q(100)
    av=1+D/(vl*m)
    base=1/(av*squp(av))-Q(3,2)*A*A/(vl*m*amin*amin*sqlo(amin))
    c=min(Q(1),amin/Q(16,25))
    jb=Q(5,2)-Q(3,2)*av/c-Q(13,5)*A*A/(vl*m*c)
    if jb>0:base=max(base,jb/(c*squp(c)))
    if base<=0:return Q(-1),Q(100)
    gauss=Q(6,5)*base
    err4=up((A*B3/6+B4/24)/(vl*vl*m))
    err6=up(B3*B3/(72*vl**3*m))
    err=err4*I(d,6)+err6*I(d,8)
    tail=[Q(0),Q(0)];x=a
    while x<1:
        y=min(2*x,Q(1));dhi=damp(y,0)
        assert dhi>0
        for j,r in enumerate([0,2]):tail[j]+=TG(dhi,x*sqlo(vl*m),r)
        x=y
    v0=rs[0][5];p=ex(2*(m-2)*v0*Q(23,48)**2)+ex(m*v0)
    for j,r in enumerate([0,2]):
        tail[j]+=up(p*(Q(22,7)*squp(vu*u))**(r+1)/(r+1))
    ref=TG(amin/2,a*sqlo(vl*m),2)+I(amin/2,4)/(12*vl*m)
    return down(gauss-err-tail[1]-ref),up(I(d,0)+tail[0])


def mod_scan(Mstart=2048,Mend=8192,nc=64):
    assert max(16*2*512**3,4*2**20*2*512)*Q(8,9)**512<pad
    m=Mstart;cnt=0;worst=Q(10);maxb=Q(0);fails=[]
    aa=[Q(1,8),Q(1,16),Q(1,32),Q(1,64),Q(1,4),Q(1,2),Q(3,16),Q(3,32),Q(3,64)]
    while m<Mend:
        u=min(Mend,2*m)
        for j in range(nc):
            zl=Q(1,3)+Q(5*j,9*nc);zu=Q(1,3)+Q(5*(j+1),9*nc)
            b=modbounds(m,u,zl,zu);best=Q(-100)
            for t in aa:
                L,U=modcheck(b,m,u,t);best=max(best,L)
                if L>0:break
            else:
                fails.append((m,u,j,zl,zu,best,b[3],b[-1]));continue
            cnt+=1;worst=min(worst,L);maxb=max(maxb,U)
        m=u
    print('MOD initial',cnt,'failed',len(fails),'min/max',worst,maxb,flush=True)
    return fails

def mod_retry():
    old=mod_scan()
    pending=[(m,u,zl,zu,0) for m,u,j,zl,zu,_,_,_ in old]
    good=0;bad=[];worst=Q(10);nodes=0
    while pending:
        m,u,zl,zu,d=pending.pop();nodes+=1
        b=modbounds(m,u,zl,zu);best=Q(-100)
        for t in [Q(1,8),Q(1,16),Q(1,32),Q(1,64),Q(1,4),Q(1,2),Q(3,16),Q(3,32),Q(3,64),Q(5,64),Q(7,64)]:
            L,U=modcheck(b,m,u,t);best=max(best,L)
            if L>0:break
        if best>0:good+=1;worst=min(worst,best);continue
        if d>=8:bad.append((m,u,zl,zu,best));continue
        if d%2==0:
            z=(zl+zu)/2;pending.extend([(m,u,zl,z,d+1),(m,u,z,zu,d+1)])
        else:
            t=(m+u)//2;pending.extend([(m,t,zl,zu,d+1),(t,u,zl,zu,d+1)])
    print('MOD retry',good,'bad',len(bad),'nodes',nodes,'min',worst)
    assert not bad

if __name__=='__main__':
    high_retry()
    mod_retry()

```
