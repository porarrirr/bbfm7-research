# Exact integer/rational central-scale spline reproducer

Extract the fenced Python code into a temporary file and run it with Python 3. The optional GMP backend accelerates integer arithmetic; the fallback is ordinary Python integers. Research diagnostics only, not a Lean certificate.

```python
"""Exact finite certificate accompanying central-scale-spline-certificate.md.

Run with Python 3. Optional libgmp accelerates *exact* integer multiplication;
the fallback is the identical Python integer multiplication. No floating point
enters a pass/fail decision. This is research evidence, not a Lean certificate.
"""
from math import comb, factorial
from fractions import Fraction as F
import ctypes as C
import ctypes.util
import time

N = 128
S = 10**30
DEN = 120*S
SCALE = 10**5
Cnorm = [F(61,100), F(7,10), F(28,25), F(27,10), F(38,5), F(33)]

def scalar_certificate():
    T = 256
    H = 2**14
    D = F(1,128)
    grid = 10**12
    acc = [0]*7
    for i in range(T*64):
        a = F(i,64)
        b = F(i+1,64)
        E = min([F(1)] + [Cnorm[r-1]*(F(6,5)/a)**r
                 for r in range(1,7)]) if i else F(1)
        for r in range(7):
            v = E*b**r/64
            acc[r] += -(-v.numerator*grid//v.denominator)
    I = [F(2), F(2), F(31,10), F(83,10), F(37), F(445), F(25000)]
    assert all(F(a,grid)<=b for a,b in zip(acc,I))
    E32 = 1/sum((F(32)**j/factorial(j) for j in range(120)),F(0))
    assert 1000*F(10,19)**65 < F(1,10**15)
    assert 256*F(128**5,2**128) < F(1,10**12)
    assert F(129,128)**5 < 2
    errors=[]
    for r in range(3):
        tail=100*E32*sum(F(comb(r,j)*T**(r-j)*factorial(j)*8**(j+1))
                         for j in range(r+1))
        alias=F(3*2112*46,384**(6-r))
        ref_tail=E32**4*sum(F(comb(r,j)*T**(r-j)*factorial(j))
                            for j in range(r+1))
        low=(F(4,5)*D**2+F(1,2*H)+F(1,4*H**2))*I[r+2]
        low+=D**3*I[r+4]/12+F(2,10**15)*F(T**(r+1),r+1)
        mult=I[r+2]/(6*H**2) if r else 0
        err=(low+mult+tail+alias+ref_tail)/3+F(1,10**12)
        assert err+F(1,10**15)<[F(1,10000),F(1,4000),F(1,750)][r]
        errors.append(float(err))
    print("Riemann upper sums",[float(F(a,grid)) for a in acc])
    print("Fourier error upper bounds",errors,flush=True)

# Exact GMP acceleration, when available.
try:
    g=C.CDLL(ctypes.util.find_library("gmp"))
    class Z(C.Structure):
        _fields_=[("alloc",C.c_int),("size",C.c_int),("ptr",C.c_void_p)]
    init=g.__gmpz_init
    init.argtypes=[C.POINTER(Z)]
    clear=g.__gmpz_clear
    clear.argtypes=[C.POINTER(Z)]
    imp=g.__gmpz_import
    imp.argtypes=[C.POINTER(Z),C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p]
    exp=g.__gmpz_export
    exp.argtypes=[C.c_void_p,C.POINTER(C.c_size_t),C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.POINTER(Z)]
    exp.restype=C.c_void_p
    gm=g.__gmpz_mul
    gm.argtypes=[C.POINTER(Z),C.POINTER(Z),C.POINTER(Z)]
    def mul(a,b):
        aa=a.to_bytes((a.bit_length()+7)//8,"little")
        bb=b.to_bytes((b.bit_length()+7)//8,"little")
        x,y,z=Z(),Z(),Z()
        init(C.byref(x))
        init(C.byref(y))
        init(C.byref(z))
        try:
            imp(C.byref(x),len(aa),-1,1,0,0,aa)
            imp(C.byref(y),len(bb),-1,1,0,0,bb)
            gm(C.byref(z),C.byref(x),C.byref(y))
            out=C.create_string_buffer(len(aa)+len(bb))
            n=C.c_size_t()
            exp(out,C.byref(n),-1,1,0,0,C.byref(z))
            return int.from_bytes(out.raw[:n.value],"little")
        finally:
            clear(C.byref(x))
            clear(C.byref(y))
            clear(C.byref(z))
except Exception:
    def mul(a,b):
        return a*b

def pack(a,w,step=1):
    return int.from_bytes(b"".join(x.to_bytes(w,"little")+b"\0"*(step-1)*w
                                   for x in a),"little")

def unpack(a,w,n):
    b=a.to_bytes(w*n,"little")
    return [int.from_bytes(b[i:i+w],"little") for i in range(0,len(b),w)]

def jump(a,L,bits):
    for j in range(L.bit_length()-1):
        a+=a<<(2*bits*(1<<j))
    return a

def spline_certificate():
    P=[[1]]
    mass=[1]
    for m in range(1,2*N):
        L=2*(m&-m)
        h=m//2
        t=L*mass[-1]+(1<<(2*m))*mass[h]
        w=(t.bit_length()+7)//8
        bits=8*w
        a=jump(pack(P[-1],w),L,bits)
        b=mul(pack([comb(2*m,j) for j in range(2*m+1)],w),pack(P[h],w,2))
        d=2*m+2*(len(P[h])-1)+1
        p=unpack(a+b,w,d)
        assert sum(p)==t
        P.append(p)
        mass.append(t)

    # Degree-five Bernstein control coefficients for B6(t+d), d=-3,...,2.
    W=[]
    for d in range(-3,3):
        a=[sum((-1)**j*comb(6,j)*(d+3-j)**(5-i)*(d+4-j)**i
               for j in range(d+4)) for i in range(6)]
        b=[(i*(a[i]-a[i-1]) if i else 0)+
           ((5-i)*(a[i+1]-a[i]) if i<5 else 0) for i in range(6)]
        c3=[20*(a[j+2]-2*a[j+1]+a[j]) for j in range(4)]
        c=[sum(comb(3,j)*comb(2,i-j)*c3[j] for j in range(4)
               if 0<=i-j<=2)//comb(5,i) for i in range(6)]
        assert all(sum(comb(3,j)*comb(2,i-j)*c3[j] for j in range(4)
                       if 0<=i-j<=2)%comb(5,i)==0 for i in range(6))
        W.append([a,b,c])
    W=[[[W[5-j][r][i]*N**(r+1) for j in range(6)] for r in range(3)]
       for i in range(6)]
    assert max(sum(abs(w) for w in v) for a in W for v in a)*10**15 < DEN
    errs=[DEN//10000,DEN//4000,DEN//750]
    counts=[0,0,0]
    smallest=None
    maxW=0
    maxscore=0
    start=time.time()
    for m in range(N,2*N):
        D=len(P[m])
        center=D//2+m
        end=3*N
        size=end
        M=mass[m]*(1<<(2*m))
        w=(M.bit_length()+7)//8
        bits=8*w
        binpack=pack([comb(2*m,j) for j in range(2*m+1)],w)
        lower=[10**12]*size
        upper=[-10**12]*size
        cur=[10**18]*size
        second=[0]*size
        for lag in range(33):
            a=m-lag
            p=pack(P[a],w)
            for i in range(a+1,m+1):
                p=jump(p,2*(i&-i),bits)
            v=unpack(p,w,D)
            sv=sum(v)
            assert sv>0
            dv=v
            for r,Cn in enumerate(Cnorm,1):
                dv=[dv[0]]+[b-a for a,b in zip(dv,dv[1:])]+[-dv[-1]]
                lhs=N**r*sum(abs(x) for x in dv)*Cn.denominator
                assert lhs<=sv*Cn.numerator,(m,lag,r)
                counts[0]+=1
            q=unpack(mul(p,binpack),w,D+2*m)
            sq=sv*(1<<(2*m))
            assert sum(q)==sq
            q=[x*S//sq for x in q[center-2:center+end+3]]
            for ii in range(size):
                vals=q[ii:ii+6]
                for co in W:
                    b,d,s=[sum(x*y for x,y in zip(vals,ww)) for ww in co]
                    blo,bhi=b-errs[0],b+errs[0]
                    dlo,dhi=-d-errs[1],-d+errs[1]
                    shi=s+errs[2]
                    assert blo>0,(m,lag,ii,blo,dlo)
                    l=SCALE*dlo//(bhi if dlo>=0 else blo)
                    u=-(-SCALE*dhi//(blo if dhi>=0 else bhi))
                    z=-(-SCALE*shi//(blo if shi>=0 else bhi))
                    ww=-(-SCALE*(abs(s)+errs[2])//blo)
                    lower[ii]=min(lower[ii],l)
                    upper[ii]=max(upper[ii],u)
                    cur[ii]=min(cur[ii],(0 if l<=0<=u else min(l*l,u*u))-z*SCALE)
                    second[ii]=max(second[ii],ww)
                    counts[1]+=1
        for ii in range(size):
            margin=4*cur[ii]-9*(upper[ii]-lower[ii])**2
            assert 100*margin>=4*SCALE*SCALE,(m,ii)
            assert max(abs(lower[ii]),abs(upper[ii]))<=4*SCALE
            assert second[ii]<=16*SCALE
            if smallest is None or margin<smallest[0]:
                smallest=(margin,m,ii,lower[ii],upper[ii],cur[ii])
            maxW=max(maxW,second[ii])
            maxscore=max(maxscore,upper[ii])
            counts[2]+=1
        if m%16==0:
            print("progress",m,counts,smallest,flush=True)
    print("RESULT",counts,smallest,maxscore,maxW,"seconds",time.time()-start)
    assert counts==[25344,9732096,49152]
    assert smallest==(962103791,128,0,-101,248,240800000)
    assert maxscore==398195 and maxW==1227114

if __name__=="__main__":
    scalar_certificate()
    spline_certificate()

```

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
