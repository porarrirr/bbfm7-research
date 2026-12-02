# Independent literal scalar cross-check of the #440 endpoint

Refs #1, #314, #410, #422, #440, #502–#504. Claim 7309535388.
Pinned #440 head: `9e9c4b95944b9e704f60911b3e71adef6b901b3e`.
This is diagnostic evidence, **not a Lean proof**. No change to an existing
evaluator, theorem, assumption, or protected path. The parser/build repairs
are already being pursued in #502–#504, and are not duplicated here.

## Executed result

An independent Python Fraction implementation of the literal
BBFM7DirectedScalarReplay definitions (not the older patched Python
reproducer) was run in four processes, checking all 128 cells in each
band, including the unbounded band. All 512 guards and strict
`9/500 < margin` tests passed. Exact minimum margins agree with #422
in all four bands.

| Band | Minimizing cell index | Exact minimum |
|---|---:|---:|
| 128..144 | 76 | 233401866795123669/12500000000000000000 |
| 144..208 | 101 | 1994983054695413637/25000000000000000000 |
| 208..400 | 19 | 31492285729400700379/100000000000000000000 |
| 400..infinity | 53 | 18865112774557166381/100000000000000000000 |

The worst cell has pivot interval [204/256,205/256]. Its ledger is

- G = 63428697012967586429 / 10^20
- err = 9701074145653354063 / (2 * 10^19)
- t2 = 10230942469477866163 / 10^20
- ref = 2825168880861960599 / 10^20

The exact global reserve above the acceptance threshold is
8401866795123669/12500000000000000000, strictly positive.
The minimum damping over the low/middle arcs was also independently
computed as 2943363515174805029/20000000000000000000.

These results cover the **scalar boxes**, not the continuous actual-source
transport. In particular they do not discharge the kernel acceptance
theorem, the interval soundness or the actual signed Fourier curvature.
There was no usable local lean, lake, elan, or gh binary and direct
git DNS resolution failed. Do not close #314 or treat this as an
unconditional theorem.

## Reproducer

The following implementation is the exact arithmetic diagnostic used
for the cross-check. It is not imported by Lean. Save the Python block
to a temporary file and run it with Python 3.

~~~python
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
from dataclasses import dataclass
from concurrent.futures import ProcessPoolExecutor
from time import monotonic
Q=10**20

def down(x):
    return F(x*Q//1,Q)
def up(x):
    return -down(-x)
@lru_cache(maxsize=250000)
def expBox(x):
    x=F(x)
    if x<0 or x>2**32: return F(0),F(1)
    a,b=x.numerator,x.denominator
    d=b*2**32
    l=Q*(d-a)//d; h=(Q*d+d+a-1)//(d+a)
    for _ in range(32): l=l*l//Q; h=(h*h+Q-1)//Q
    return F(l,Q),F(h,Q)
@lru_cache(maxsize=250000)
def sqrtDown(x):
    x=F(x)
    return F(isqrt(max(0,x.numerator)*Q*Q//x.denominator),Q)
def sqrtUp(x): return sqrtDown(x)+F(1,Q)
@lru_cache(maxsize=100000)
def powBox(r,k):
    l=h=F(1); bl=bh=r
    for _ in range(max(1,k.bit_length())):
        if k==0: break
        if k%2: l,h=down(l*bl),up(h*bh)
        k//=2; bl,bh=down(bl*bl),up(bh*bh)
    return l,h
@lru_cache(maxsize=100000)
def geom(r,K):
    l,h=powBox(r,K)
    ml=max(F(0),down(r*(1-h)/(1-r))); mh=up(r*(1-l)/(1-r))
    e2=up(r*((1+r)-((2*K+1)-(2*K-1)*r)*l)/(1-r)**2)
    return ml,mh,up(max(F(0),e2-ml*ml))
@lru_cache(maxsize=200000)
def gaussianI(d,r):
    b=up(1/(2*d)) if r%2 else up(F(887,1000)/sqrtDown(d))
    for k in range(r//2): b=up(b*(2*k+1+r%2)/(2*d))
    return b
@lru_cache(maxsize=250000)
def tail(d,a,r):
    if a==0: return gaussianI(d,r)
    e=expBox(d*a*a)[1]
    b=up(e/(2*d)) if r%2 else up(min(gaussianI(d,0),e/(2*d*a)))
    for k in range(r//2):
        n=2*k+1+r%2
        b=up((a**n*e+n*b)/(2*d))
    return b
@lru_cache(maxsize=250000)
def secant(d,a,b,r):
    if a==b: return F(0)
    v=(b**(r+1)-a**(r+1))/(r+1)
    v2=(b**(r+3)-a**(r+3))/(r+3)
    w=(v2-a*a*v)/(b*b-a*a)
    return up(expBox(d*a*a)[1]*(v-w)+expBox(d*b*b)[1]*w)

def arc(d,a,b,r): return secant(d,a,(a+b)/2,r)+secant(d,(a+b)/2,b,r)
@lru_cache(maxsize=250000)
def moment(d,a,b,r): return tail(d,a,r) if b is None else arc(d,a,b,r)
def tailExp2(d,a): return up(expBox(d*a)[1]*(a*a/d+2*a/d**2+2/d**3))
@dataclass(frozen=True)
class Row:
    j:int; tl:F; tu:F; pl:F; vl:F; vh:F; v2l:F; v2h:F; ac:F; rho:F; b3:F; b4:F; vd:F
@lru_cache(maxsize=5000)
def row(a,b,j):
    w=F(2**j,4096); tl=a*w; tu=b*w
    yl=expBox(tu)[0]; yh=expBox(tl)[1]
    pl=down(yl/(1+yl)); ph=up(yh/(1+yh))
    p2l=down(yl*yl/(1+yl*yl)); p2h=up(yh*yh/(1+yh*yh))
    vl=down(pl*(1-pl)); v2l=down(p2l*(1-p2l))
    vh=min(F(1,4),up(min(F(1,2),ph)*(1-min(F(1,2),ph))))
    v2h=min(F(1,4),up(min(F(1,2),p2h)*(1-min(F(1,2),p2h))))
    ac=max(F(0),up(2*tu*min(ph-p2l,yh*(1-yl)/((1+yl)*(1+yl*yl)),tu/4)))
    rho=up(1-2*vl)
    c3=min(vh*(1-2*pl),vh*(1-2*vh)); c32=min(v2h*(1-2*p2l),v2h*(1-2*v2h))
    c=max(vl,min(vh,F(1,6))); c2=max(v2l,min(v2h,F(1,6)))
    c4=min(vh,max(c*(1-3*c),3*vh*vh)); c42=min(v2h,max(c2*(1-3*c2),3*v2h*v2h))
    return Row(j,tl,tu,pl,vl,vh,v2l,v2h,ac,rho,up(tu**2*max(2*c3,8*c32)),up(tu**3*max(2*c4,16*c42)),up(tu**2*max(0,4*v2h-2*vl)))
def sinc(x): return 1-x*x/6+x**4/120-x**6/5040
@dataclass(frozen=True)
class Group:
    row:Row; o:F; g:F
@lru_cache(maxsize=30000)
def groups(rs,B):
    return tuple(Group(r,down(2*r.vl),down(4*r.v2l)) if B is None else Group(r,down(2*r.vl*sinc(B*r.tu/2)**2),down(4*r.v2l*sinc(B*r.tu)**2)) for r in rs if r.j>=9 and (B is None or B*r.tu<=2))
@lru_cache(maxsize=30000)
def damp(gs,N,omit,vu): return down((sum(down(x.row.tl*min(x.o,x.g)*(1-x.row.tu/N)/2) for x in gs)-9*F(omit)/(32*N))/vu)
def Cbound(r): return min(F(7,4),F(7,8)+F(45,32)*expBox(r.tl/2)[1]+F(1,2)*expBox(r.tl)[1])
def reward(gs,N,a,b,d,r,vu,power):
    J=moment(d,a,b,r); ans=J
    for x in gs:
        diff=max(0,x.o-x.g); m0=N/x.row.tu-1
        f=F(1) if x.row.pl==0 else min(F(1),up(F(3,2)/(x.row.pl*m0)))
        c=down(power*x.row.tl*diff*(1-x.row.tu/N)/(2*vu))
        if diff>0 and c>0 and f<1: ans=min(ans,up(f*J+(1-f)*moment(d+c,a,b,r)))
    return ans

def coarseNorm(r,N,first):
    C=min(Cbound(r),F(3,2)) if first else Cbound(r)
    ans=min(up(2*r.tu*C/sqrtDown(N)),up(3*sqrtUp(r.tu*expBox(r.tl)[1])))
    if r.pl>0: ans=min(ans,up(r.ac*C/(r.pl*sqrtDown(N))),up(r.ac*sqrtUp(C/(r.pl*r.tl))))
    return ans

def dominator(rs,N,cut,S,U):
    sel=[r for r in rs if r.j<=cut+12]; rest=[r for r in rs if r.j>cut+12]
    c0=sum(r.ac for r in sel)
    if U is not None: c0+=F(1,10**8)+sum(up(r.ac*U/r.tl) for r in rest)
    ml=mh=c0; var=F(0)
    for r in sel:
        c=sum(s.ac/F(2**(s.j-r.j)) for s in sel if r.j<=s.j)
        rho=r.rho
        if U is None: a,b,v=rho/(1-rho),rho/(1-rho),rho/(1-rho)**2
        else: a,b,v=geom(rho,int(U//r.tl))
        ml+=down(c*a); mh+=up(c*b); var+=up(c*c*v)
    e2=up(var+mh*mh); d2=up(var+max((ml-2*S)**2,(mh-2*S)**2))
    cross=up(var+max((ml-S)**2,(mh-S)**2)-S*S)
    A2=up(S*S+(cross+sqrtUp(e2*d2))/2)
    Ap=sqrtUp(var+max((ml-S)**2,(mh-S)**2))
    if U is not None: return sqrtUp(A2)+F(1,40),max(0,(mh-S+Ap)/2)+F(1,40),Ap+F(1,40)
    fine=F(4,3*4096**2)+8*sum(r.ac/F(2**(r.j+1)) for r in sel)
    high=F(1,10**8)+sum(coarseNorm(r,N,False) for r in rest)
    high1=F(1,10**8)+sum(coarseNorm(r,N,True) for r in rest)
    rt=sqrtDown(N)
    return up((sqrtUp(A2)+fine)/rt+high),up((max(0,(mh-S+Ap)/2)+fine)/rt+high1),up((Ap+fine)/rt+high)

def ledger(a,b,N,U):
    rs=tuple(row(a,b,j) for j in range(19))
    vl=sum(down(2*r.tl*r.vl*(1-r.tu/N)) for r in rs if r.j>=9)
    vu=sum(up(2*r.tu*r.vh) for r in rs)+F(1,8192)+F(1,10**8)
    g0=groups(rs,None)
    amin=down(2*damp(g0,N,0,vu)) if U is None else down(sum(down(x.row.tl*min(x.o,x.g)*(1-x.row.tu/N)) for x in g0)/vu)
    B3=sum(r.b3 for r in rs)+F(1,10**6); B4=sum(r.b4 for r in rs)+F(1,10**6)
    D=F(1,10**5)/N if U is None else F(1,10**5)
    for r in rs:
        cap=1/r.tl if U is None else U/r.tl
        if r.pl>0: cap=min(cap,F(3,2)/(r.pl*N) if U is None else F(3,2)/r.pl)
        D+=up(r.vd*cap)
    ds=[dominator(rs,N,i,4,U) for i in range(1,5)]
    A,An,Ap=map(min,zip(*ds)); normN=1 if U is None else N
    base=1-F(3,2)*D/(vl*normN)-F(13,5)*A*A/(vl*normN); G=down(F(1253,1000)*base)
    B=F(9,32); smin=sqrtDown(N*vl); smax=None if U is None else sqrtUp(U*vu); s0=B*smin
    e6=e8=ep=F(0); low_ds=[]; mid_ds=[]
    for i in range(9):
        al=B*i/8; bu=min(B,B*(i+1)/8); gs=groups(rs,bu); d=damp(gs,N,2,vu); low_ds.append(d)
        aa=al*smin; bb=bu*smin if i<8 else (None if smax is None else B*smax)
        cc=moment(d,aa,bb,6); w6=reward(gs,N,aa,bb,d,6,vu,1); w8=reward(gs,N,aa,bb,d,8,vu,1); w26=reward(gs,N,aa,bb,d,6,vu,2)
        e6+=w6; e8+=w8; ep+=up(min(An*cc,Ap*sqrtUp(cc*w26)))
    gb=groups(rs,B); d=damp(gb,N,2,vu); bb=None if smax is None else B*smax
    e6=min(e6,reward(gb,N,F(0),bb,d,6,vu,1)); e8=min(e8,reward(gb,N,F(0),bb,d,8,vu,1)); ep=min(ep,up(An*moment(d,F(0),bb,6)))
    err=up(B4*e6/(24*vl*vl*N)+B3*B3*e8/(72*vl**3*N)+B3*ep/(6*vl*vl*(sqrtDown(N) if U is None else N)))
    slabs=[B]+[F(i,16) for i in range(33) if F(i,16)>B]; t2=F(0)
    for al,bu in zip(slabs,slabs[1:]+[F(2)]):
        gs=groups(rs,bu); dd=damp(gs,N,0,vu); mid_ds.append(dd)
        aa=al*smin; bb=bu*smin if al<2 else (None if smax is None else 2*smax)
        t2+=reward(gs,N,aa,bb,dd,2,vu,1)
    t2+=tailExp2(sqrtDown(N)/25,2*smin)+2*tailExp2(sqrtDown(N)/80,8*smin)
    ref=up(reward(g0,N,s0,None,amin/2,2,vu,1)+reward(g0,N,F(0),None,amin/2,4,vu,1)/(768*N*vl))
    guard=1<vl and vu<F(25,16) and F(16,25)<=amin and 0<base and 0<d and all(x>0 for x in low_ds) and all(damp(groups(rs,F(5,16) if s==B else min(F(2),s+F(1,16))),N,0,vu)>0 for s in slabs)
    return {'margin':down(G-err-t2-ref) if guard else F(-100),'guard':guard,'G':G,'err':err,'t2':t2,'ref':ref,'amin':amin,'damp_min':min([d]+low_ds+mid_ds)}

BANDS=((128,144),(144,208),(208,400),(400,None))
def bandrun(b):
    N,U=BANDS[b]; N=F(N); U=None if U is None else F(U)
    start=monotonic(); results=[]
    for i in range(128):
        a,z=F(128+i,256),F(129+i,256)
        x=ledger(a,z,N,U); results.append(x)
    i=min(range(128),key=lambda i:results[i]['margin']); m=results[i]['margin']
    return b,i,m,sum(x['guard'] and x['margin']>F(9,500) for x in results),results[i],min(x['damp_min'] for x in results),monotonic()-start

if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=4) as p:
        for x in p.map(bandrun,range(4)): print(x,flush=True)
~~~

## Next action

Inspect the exact-head Research CI logs of #502–#504 once completed.
Use the original scalar evaluator unchanged, unless a verified sound
alternative is needed for kernel resource constraints. In particular,
verify `all_cells_accepted`, the actual interval/moment transport,
`hlow_margin_small_tilt`, and `actual_small_tilt_log_concavity`.
The verified #410 endpoint handles N>=100000; no additional work
on that range is needed. Keep #314 open.
