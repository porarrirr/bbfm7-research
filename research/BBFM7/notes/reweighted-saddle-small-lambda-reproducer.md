# Exact rational reproducer: small-lambda saddle cells

Companion to reweighted-saddle-core-margin.md. Save the code below as bbfm_reweighted_saddle_exact.py. Python standard library only. All decisions are exact rational comparisons; displayed decimals only describe already checked inequalities. Executed output: 11264 cells, min l0 0.9424945155935631, min l2-u0/8 0.0540292445550559, min l2/u0 0.1642958380114447; large-N l0 1.1609675064893885, l2-u0/8 0.9173162217307064.

~~~python
from fractions import Fraction as Q
from math import isqrt, factorial, comb
from functools import lru_cache
import time
S = 10**36
R = 10**12

def up(x, scale=R):
    x=Q(x);return Q(-(-x.numerator*scale//x.denominator),scale)
def dn(x, scale=R):
    x=Q(x);return Q(x.numerator*scale//x.denominator,scale)
def sqrtup(x,scale=R):
    x=Q(x);a=isqrt(x.numerator*scale*scale//x.denominator)
    return Q(a if a*a*x.denominator==x.numerator*scale*scale else a+1,scale)
def sqrtdn(x,scale=R):
    x=Q(x);return Q(isqrt(x.numerator*scale*scale//x.denominator),scale)
@lru_cache(None)
def expneg(x):
    x=Q(x); assert x>=0
    if x>128: return Q(0),Q(1,S)
    y=x;t=0
    while y>Q(1,2):y/=2;t+=1
    f=Q(1);a=f
    for j in range(1,33):
        f*= -y/j;a+=f
    b=a+f*(-y/33)
    a=up(a,S);b=dn(b,S)
    for j in range(t):a=up(a*a,S);b=dn(b*b,S)
    return b,a
@lru_cache(None)
def p_bounds(x):
    l,u=expneg(x);return dn(l/(1+l),S),up(u/(1+u),S)
@lru_cache(None)
def v_bounds(x):
    l,u=p_bounds(x);return dn(l*(1-l),S),up(u*(1-u),S)

def geom(x,y,c):
    vl=v_bounds(y)[0]
    r=(1-2*vl)/(1-c*vl)
    if r>=1:return None,None
    assert r>=0
    return up(r/(1-r)),sqrtup(r*(1+r)/(1-r)**2)

assert Q(501,1000)/(1-Q(501,1000))+Q(1,2)+Q(31,20)<=Q(31,10)
assert sqrtup(Q(501,1000)*(1+Q(501,1000)))/(1-Q(501,1000))+Q(1,2)+Q(5,2)<5
vl=v_bounds(Q(1,256))[0]
assert (1-2*vl)/(1-Q(9,10)*Q(1,256)**2*vl)<Q(501,1000)
T=lambda r: Q(2*64**r,2**64)

@lru_cache(None)
def cell(i):
    lo,hi=Q(i,256),Q(i+1,256)
    fine=hi/256
    vfine=fine; b3fine=Q(2,3)*fine**2; b4fine=Q(4,7)*fine**3
    dfine=Q(10,3)*fine**2; efine=Q(62,15)*fine**2
    rows=[]
    for j in range(-7,7):
        x=lo*(Q(2)**j);y=hi*(Q(2)**j)
        vl=v_bounds(y)[0];vh=v_bounds(x)[1]
        pdelta=up(max(Q(0),p_bounds(x)[1]-p_bounds(2*y)[0]))
        vdelta=up(max(abs(2*v_bounds(2*x)[1]-vl),abs(2*v_bounds(2*y)[0]-vh)))
        c=Q(3,200)*min(y,4)**2 if j<=2 else Q(0)
        em,dm=geom(x,y,c)
        rows.append((j,x,y,vl,vh,pdelta,vdelta,em,dm))
    vupper=vfine+sum(2*y*vh for j,x,y,vl,vh,*_ in rows)+2*T(1)
    b3=b3fine+sum(2*y*y*vh*(1-2*vl) for j,x,y,vl,vh,*_ in rows)+2*T(2)
    b4=b4fine+sum(2*y**3*vh for j,x,y,vl,vh,*_ in rows)+2*T(3)
    assert vupper<=Q(3,2)
    assert b3<Q(17,10) and b4<5
    for t,a,denom,d in [(2,Q(12,25),8,Q(3,8)),(2,Q(9,20),4,Q(1,3)),(1,Q(9,20),2,Q(1,5)),(0,Q(9,20),1,Q(1,16))]:
        umin=sum(2*x*vl*(1-y/1024) for j,x,y,vl,vh,*_ in rows if 0<=j<=t)
        tail=sum(2*y*vh for j,x,y,vl,vh,*_ in rows if j>t)+2*T(1)
        ratio=umin/(umin+tail)
        e=Q(31,10);dmg=Q(31,30)*fine*fine
        for j,x,y,vl,vh,*_ in rows:
            if j>t:break
            em,_=geom(x,y,2*a*(y/denom)**2);assert em is not None
            e=e/2+Q(1,2)+em
            dmg+=y*y*vh*e
        pen=1+2*a*dmg
        assert a*ratio-pen/(Q(19,20)*1024)>=d
    return rows,up(b3),up(b4),dfine,efine

@lru_cache(None)
def tails(N):
    vn=Q(19,20)*N
    def gt(d,a,r):
        assert a>0
        z=expneg(d*a*a)[1]
        if r==0:return z/(2*d*a)
        return z*(a/(2*d)+1/(4*d*d*a))
    a0=sqrtdn(vn)/8
    aa=[a0,a0*2,a0*4]
    b=sqrtdn(N)/24;a=a0*8
    def et(r):
        return expneg(b*a)[1]*sum(Q(comb(r,j)*factorial(j))*a**(r-j)/b**(j+1) for j in range(r+1))
    def ht(r):
        return 2*expneg(Q(N,16))[1]*(4*sqrtup(N))**(r+1)/(r+1)
    o=[]
    for r in (0,2):
        z=sum(gt(d,a,r) for d,a in zip([Q(1,3),Q(1,5),Q(1,16)],aa))
        z+=et(r)+ht(r)+gt(Q(1,2),a0,r)
        if r==2:z+=Q(13,40)/vn
        o.append(up(z))
    return o

def I(r):
    a=Q(29,20)
    for j in range(2,r+1,2):a*=Q(4*(j-1),3)
    return a

def check(i,nl,nh):
    rows,b3,b4,dfine,efine=cell(i)
    D=1+dfine+2*nh*T(0);E=Q(1,2)+efine+6*nh*T(1)
    e=Q(31,10);d=Q(5);vlo=Q(0)
    for j,x,y,vl,vh,pdelta,vdelta,em,dm in rows:
        cap=nh/x
        e=cap if em is None else min(cap,e/2+Q(1,2)+em)
        d=cap if dm is None else min(cap,d/2+Q(1,2)+dm)
        D+=2*y*pdelta*d;E+=2*y*y*vdelta*e
        if j>=0:vlo+=2*x*vl*(1-y/nl)
    D=up(D);E=up(E);vlo=dn(vlo)
    assert vlo>=Q(19,20)
    rD=D*D/(vlo*nl)
    c2=E/(2*vlo*nl)
    c4=(D*b3/6+b4/24)/(vlo**2*nl)
    c6=b3*b3/(72*vlo**3*nl)
    t0,t2=tails(nl)
    err0=c2*I(2)+c4*I(4)+c6*I(6)+t0
    err2=c2*I(4)+c4*I(6)+c6*I(8)+t2
    assert 1-Q(3,2)*rD>=0
    l0=Q(6,5)*(1-rD/2)-err0
    l2=Q(6,5)*(1-Q(3,2)*rD)-err2
    u0=Q(13,10)+err0
    assert l0>0 and l2>=u0/8
    return l0,l2-u0/8,(l2/u0),D,E,vlo,err0,err2

if __name__=='__main__':
    st=time.time();min0=(Q(10),None);min2=(Q(10),None);minratio=(Q(10),None);n=0
    for b in range(10,21):
        for k in range(8):
            nl=2**b*(8+k)//8;nh=nl+2**b//8
            for i in range(128,256):
                out=check(i,nl,nh);n+=1
                if out[0]<min0[0]:min0=out[0],(i,nl,nh,out)
                if out[1]<min2[0]:min2=out[1],(i,nl,nh,out)
                if out[2]<minratio[0]:minratio=out[2],(i,nl,nh,out)
        print('band',b,'done',n,'elapsed',round(time.time()-st,2),flush=True)
    print('cells',n,'min0',float(min0[0]),min0[1][:3],'min2',float(min2[0]),min2[1][:3],'minratio',float(minratio[0]),minratio[1][:3])
    N=2**21; B=Q(67,4); D=21*B; E=10*B*B; v=Q(19,20); b3=Q(17,10); b4=Q(5)
    rD=D*D/(v*N); c2=E/(2*v*N); c4=(D*b3/6+b4/24)/(v*v*N); c6=b3*b3/(72*v**3*N)
    t0,t2=tails(N);err0=c2*I(2)+c4*I(4)+c6*I(6)+t0;err2=c2*I(4)+c4*I(6)+c6*I(8)+t2
    l0=Q(6,5)*(1-rD/2)-err0;l2=Q(6,5)*(1-Q(3,2)*rD)-err2;u0=Q(13,10)+err0
    assert l0>0 and l2>=u0/8
    print('large N',float(l0),float(l2-u0/8),float(l2/u0))
~~~
