# Exact diagnostics for discrete unit-binomial posterior

Run the following two Python scripts separately. The first checks scalar rational comparisons; the second uses libgmp for integer multiplication only. Coefficient truncation is exact (all polynomial factors have nonnegative degree); the packing width dominates the number of paths `(M+1)^M.bit_length()` times the number of subsets of at most K of at most 4M bits, so no digit carries contaminate degrees <=K. The checked k interval lies between the means at z=32/m and z=1/128. Since N>=127k/256 for any such saddle, `127*k*gap>=8*b^2` implies the proposed `gap/b^2>=1/(32N)`. This is finite diagnostic evidence, not a source-level Lean proof.

```python
from fractions import Fraction as Q
from math import factorial
z=Q(1,128)
assert (z*(1+z))/2*Q(7,8)+z*z/2+Q(7,8)<Q(9,10)
assert 2*z**3/(1-z**4)<Q(1,10**6)
assert 8*z/(1-2*z*z)<Q(1,15)
assert 32*z/(1-8*z*z)<Q(13,50)
assert Q(64,129)*Q(4,3)-Q(13,50)>=Q(2,5)
assert 1/(2*(1+z)**2)>=Q(2,5)
assert Q(113,64)+Q(256,10**6)<=Q(177,100)
for N in (32,256):
    assert (Q(177,100)+Q(N,64))**2 <= Q(N,6)
assert Q(113,64)+Q(18,5)+Q(2**16,10**6)<Q(11,2)
assert Q(11,2)**2 <= Q(256,6)
assert Q(256,127)+Q(1,32)<Q(33,16)
assert (Q(3,2)-Q(2,4096))/(1+z)>=Q(37,25)
assert Q(9,50)**2*32>=1
assert Q(37,25)-Q(9,50)==Q(13,10)
assert Q(109,50)*z<=Q(1,50)
assert 1/(2*Q(13,10)*Q(49,50))<Q(2,5)
assert 1/(12*Q(13,10)*32)+1/(12*Q(49,50)*4096)<Q(1,100)
assert 2*Q(22,7)*Q(109,50)<Q(15,4)**2
x=Q(41,100)
assert 1+x+x*x/(2*(1-x/3))<Q(8,5)
assert Q(37,25)-Q(1,32)>=Q(7,5)
assert z+Q(1,4096)<Q(1,50)
assert 1/(1-Q(1,12*4096))<=Q(1001,1000)
assert Q(1001,1000)**2<Q(7,20)**2*6*Q(7,5)*Q(49,50)
exp128=Q(27,10)**12 * sum((Q(4,5)**i/factorial(i) for i in range(4)),Q(0))
assert 2/exp128<=Q(1,60)
assert 16*32*Q(23,4)/exp128 <= Q(1,100)
assert Q(23,4)**2>=32
assert 1-Q(7,30)-Q(1,60)==Q(3,4)
assert 8*Q(7,20)*Q(7,30)==Q(49,75)
assert Q(49,75)<=Q(13,16)**2
assert Q(37,25)-z*Q(256,127)>=Q(7,5)
assert (1-z)*Q(192,129)>=Q(7,5)
assert Q(13,16)+z*Q(9,50)<=Q(33,40)
assert Q(13,16)+Q(9,50)<=1
assert 2+(Q(33,40)+1)*Q(5,7)*Q(9,50)<=Q(9,4)
assert Q(16,33)-Q(33,40)*Q(25,49)>=Q(3,50)
assert Q(3,50)-Q(9,4)/100-Q(1,10000*32)>=Q(1,32)
assert Q(16,33)-(Q(1089,3136)+Q(25,49))/2-Q(9,4)/100-Q(1,10000*32)>=Q(1,32)
m=1+32*66**3
assert m>=128*2**16 and m>=8*2**16 and m>=8*4096
assert 64/(1-Q(32,m))<65
print('All exact scalar checks passed. N=32 tail payment:', float(16*32*Q(23,4)/exp128))
print('Finite bridge threshold m =',m,'vs old',1+32*(2**18+2)**3)
```

```python
import ctypes as C, ctypes.util
from math import comb
M=8192; K=130
W=((K+1)*(4*M).bit_length()+(M.bit_length()+1)*(M+1).bit_length()+23)//8
bits=8*W; mod=(1<<(bits*(K+1)))-1
lib=C.CDLL(ctypes.util.find_library('gmp'))
class Z(C.Structure):
    _fields_=[('alloc',C.c_int),('size',C.c_int),('ptr',C.c_void_p)]
init=lib.__gmpz_init; init.argtypes=[C.POINTER(Z)]
clear=lib.__gmpz_clear; clear.argtypes=[C.POINTER(Z)]
imp=lib.__gmpz_import; imp.argtypes=[C.POINTER(Z),C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p]
exp=lib.__gmpz_export; exp.argtypes=[C.c_void_p,C.POINTER(C.c_size_t),C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.POINTER(Z)];exp.restype=C.c_void_p
mul=lib.__gmpz_mul;mul.argtypes=[C.POINTER(Z),C.POINTER(Z),C.POINTER(Z)]
x,y,z=Z(),Z(),Z()
for a in (x,y,z): init(C.byref(a))
def prod(a,b):
    aa=a.to_bytes((a.bit_length()+7)//8,'little'); bb=b.to_bytes((b.bit_length()+7)//8,'little')
    imp(C.byref(x),len(aa),-1,1,0,0,aa); imp(C.byref(y),len(bb),-1,1,0,0,bb)
    mul(C.byref(z),C.byref(x),C.byref(y))
    out=C.create_string_buffer(len(aa)+len(bb));n=C.c_size_t()
    exp(out,C.byref(n),-1,1,0,0,C.byref(z))
    return int.from_bytes(out.raw[:min(n.value,W*(K+1))],'little')
def pack(a): return int.from_bytes(b''.join(v.to_bytes(W,'little') for v in a),'little')
def unp(a):
    b=a.to_bytes(W*(K+1),'little');return [int.from_bytes(b[i:i+W],'little') for i in range(0,len(b),W)]
def binpack(n):
    l=[1]
    for k in range(1,min(n,K)+1): l.append(l[-1]*(n-k+1)//k)
    return pack(l)
def trow(m):
    a=1; w=1
    while w<=m:
        b=[0]*(min(m//w,K//(2*w))*2*w+1)
        for j in range(min(m//w,K//(2*w))+1):b[2*w*j]=comb(m//w,j)
        a=prod(a,pack(b));w*=2
    return unp(a)
cache={0:1}; prev=1; cnt=0
for m in range(1,M+1):
    L=2*(m&-m); a=prev;sh=2
    while sh//2<L:
        a=(a+(a<<(sh*bits)))&mod;sh*=2
        if sh//2>=L:break
    b=prod(binpack(2*m),cache[m//2]);p=(a+b)&mod
    if m<=M//2:
        raw=p.to_bytes(W*(K+1),'little');cache[m]=int.from_bytes(b''.join(raw[i:i+W]+b'\0'*W for i in range(0,W*(K//2+1),W))[:W*(K+1)],'little')
    if m%2: cache.pop(m//2,None)
    if m in (4608,6144,8192):
        P=unp(p); T=trow(m); f=[a-b for a,b in zip(P,T)]; fs=[P]
        for _ in range(2):
            r=[]; prevq=0
            for t in f:prevq=t-prevq;r.append(prevq)
            fs.append(r);f=r
        for row in fs:
            for k in range(65,2*m//129+1):
                a,b,c=row[k-1:k+2]
                assert min(a,b,c)>0
                assert 127*k*(b*b-a*c)>=8*b*b,(m,k)
                cnt+=1
        print(m,cnt,flush=True)
    prev=p
print('Actual integer source and quotient margin checks:',cnt,flush=True)
for a in (x,y,z):clear(C.byref(a))
```

Executed output: all scalar comparisons passed; tail payment upper bound 0.008894025984443454; new finite bridge 9199873 versus 576473946543620353. Exact recurrence cumulative comparison counts: (4608,21), (6144,114), (8192,303); all assertions passed. No floating-point arithmetic was used in assertions.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
