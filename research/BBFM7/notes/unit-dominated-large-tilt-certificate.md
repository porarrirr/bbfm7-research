# Exact rational interval certificate

Companion to `unit-dominated-large-tilt-and-sharp-edge.md`. Extract and run the Python block with Python 3. All comparisons determining PASS are exact rational or integer comparisons; floats are used only to display the maximum errors. This does not constitute Lean kernel verification of the analytical argument.

```python
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
Q=10**15

def up(x):return F(-(-x.numerator*Q//x.denominator),Q)
def down(x):return -up(-x)
def expneg(x):return F(10,27)**min(100,int(x))
@lru_cache(None)
def I(d,r):
    p=F(22,7)/d/4
    b=F(isqrt(p.numerator*Q*Q//p.denominator)+1,Q)
    for j in range(1,r//2+1):b=up(b*F(2*j-1,2)/d)
    return b

def tail(d,x,r):
    sl=isqrt(x.numerator//x.denominator);su=sl+1
    assert sl>0
    b=1/(2*d*sl)
    if r==2:b=su/(2*d)+b/(2*d)
    return expneg(d*x)*b

def calc(zl,zh,n,U,beta):
    vL=F(0);vU=F(0);A=2*zh/(1+zh);D=2*zh/(1+zh)**2
    B=F(0);C=F(0);M=R=F(0)
    for w in (1,2,4,8):
        al,ah=zl**w,zh**w
        pl,ph=al/(1+al),ah/(1+ah)
        vh=ph*(1-ph)
        bl,bh=zl**(w-1)/(1+ah)**2,zh**(w-1)/(1+al)**2
        vL+=down(2*w*bl-2*w*w*vh/n)
        vU+=up(2*w*bh)
        B+=up(w*w*max(2*zh**(w-1)/(1+al),8*zh**(2*w-1)/(1+al*al)))
        C+=up(w**3*max(2*zh**(w-1)/(1+al),16*zh**(2*w-1)/(1+al*al)))
        cap=U*zh**(w-1)/(w*(1+al))
        if w==1:M=min(F(1,2),cap);R=min(F(71,100),cap)
        else:
            t=zh**(w//2);rho=t*(1+t)/(2*(1+t*t))
            M=min(up(rho*M+ph/2+F(1,2)),cap)
            R=min(up(rho*R+ph/2+F(71,100)),cap)
        rat=al*(1+al)/(1+al*al)
        vratio=al*(1+al)/(1+ah*ah)**2
        A+=up(2*w*(1-rat)*R)
        D+=up(2*w*w*(1-pl-2*vratio)*M)
    vU+=F(1,10**5);A+=F(1,10**5);D+=F(1,10**5);B+=F(1,10**5);C+=F(1,10**5)
    useful=(2*(1-beta)/(1+zh)**2-4*zh/(1+zh)**2/n)/vU
    assert vL>=1 and useful>0
    d=F(int(F(529,1152)*useful*1000),1000)
    dh=F(int(2*F(7,22)**2*useful*1000),1000)
    assert 0<d<=F(1,2) and 0<dh<=F(1,2)
    c2=up((A*A+D)/(2*vL*n));c4=up((A*B+C)/(6*vL**2*n));c6=up(B*B/(72*vL**3*n))
    bad=expneg(2*beta*n/(1+zh)**2)
    verybad=expneg(n/(1+zh)**2)
    moderate=(1/(1+zh)**2-2*zh/(1+zh)**2/n)/vU
    db=F(int(2*F(7,22)**2*moderate*1000),1000)
    assert 0<db<=F(1,2)
    smax=F(22,7)*(isqrt((vU*U).numerator//(vU*U).denominator)+1)
    out=[]
    for r in (0,2):
        low=c2*I(d,r+2)+c4*I(d,r+4)+c6*I(d,r+6)
        high=tail(dh,vL*n,r)+tail(F(1,2),vL*n,r)
        err=low+high+2*bad*I(db,r)+verybad*(smax**(r+1)/(r+1)+I(F(1,2),r))
        if r==2:err+=I(F(1,2),4)/(12*vL*n)
        out.append(err)
    return out

def run():
    # Both regimes: choose beta before the interval computation, not from actual m,k.
    E0,E2=F(1,5),F(111,100)
    ns=[];n=160
    while n<65536:
        U=min(65536,(n*9+7)//8);ns.append((n,U));n=U
    for mode in (0,1):
        mx=[F(0),F(0)];cnt=0;loc=None
        zcells=[(F(i,1024),F(i+1,1024)) for i in range(128)] if mode==0 else [(F(0),F(1,1024))]
        ncells=ns if mode==0 else [(i,i+1) for i in range(20,160)]
        for zl,zh in zcells:
            for n,U in ncells:
                beta=F(1,16) if mode==0 else F(1,6 if n<28 else 8 if n<40 else 10 if n<64 else 12 if n<80 else 16)
                e=calc(zl,zh,n,U,beta)
                assert e[0]<E0 and e[1]<E2, (mode,zl,n,list(map(float,e)))
                if e[1]>mx[1]:loc=(str(zl),n)
                mx=[max(x,y) for x,y in zip(mx,e)];cnt+=1
        print(mode,cnt,list(map(float,mx)),loc,flush=True)
    print('PASS',flush=True)
if __name__=='__main__':run()
```

Observed output:

```
0 6528 [0.18114557889406116, 1.032236206228619] ('127/1024', 160)
1 140 [0.18586683234478404, 1.0992848207844543] ('0', 20)
PASS
```

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
