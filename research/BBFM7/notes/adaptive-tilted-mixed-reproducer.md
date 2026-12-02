# Exact adaptive 11H/2 mixed-slope reproducer

Companion to [adaptive-tilted-mixed-eleven-halves.md](adaptive-tilted-mixed-eleven-halves.md). Copy the first and second blocks into `adapt_scalar.py` and `adapt_exact.py` in a writable temporary directory. Run the scalar budget first, then the exact certificate in 16 contiguous batches of 16 rows each (`python adapt_exact.py 256 272`, `272 288`, ..., `496 512`), or one full batch. Requires Python and NumPy; optional system GMP only accelerates exact multiplication. No floating-point comparisons decide assertions. The original executed code used a temporary absolute path for the JSON budget; this copy uses the working directory. The scalar exact output is asserted.

```python
from fractions import Fraction as F
from math import comb,factorial
import json
N=256;H=2**22;T=512;D=F(1,N);mesh=16;S=10**16
norms=[[151,352,1084,4069,17760,180000],[204,635,2585,12710,72010,464000],[244,909,4395,25530,170100,1268000],[278,1180,6490,42800,323200,2725000],[309,1452,8845,64510,538800,5014000]]
cs=[[F(c,100) for c in n] for n in norms]
def exup(x):
 term=F(1);a=term
 for j in range(1,13):term=term*x/j;a+=term
 return 1/a
ex64=1/sum((F(64)**j/factorial(j) for j in range(180)),F(0))
ex93=1/sum((F(93)**j/factorial(j) for j in range(240)),F(0))
errs=[]
for it,nn in enumerate(cs):
 beta=F(4*(it+1));acc=[0]*3
 for j in range(T*mesh):
  a=F(j,mesh);b=F(j+1,mesh)
  E=min([F(1)]+[nn[r-1]*(F(6,5)/a)**r for r in range(1,7)]) if j else F(1)
  damp=exup(a*a/(16*N))
  L=(F(81,100)*D**2+F(1,2*H)+F(1,4*H**2))*(b*b+2*beta*b)+D**3*min(F(2,21)*((beta*beta+b*b)**2+beta**4),F(8,21)*b*(beta*beta+b*b)*(beta+b))
  for r in range(3):
   v=(E*damp*(L+(b*b/(6*H**2) if r else 0))+F(2,10**15))*b**r/mesh
   acc[r]+=-(-v.numerator*S//v.denominator)
 er=[]
 for r in range(3):
  tail=400*ex64*sum(comb(r,j)*T**(r-j)*factorial(j)*8**(j+1) for j in range(r+1))
  ref=ex93*sum(comb(r,j)*T**(r-j)*factorial(j)*3**(j+1) for j in range(r+1))
  alias=3*nn[-1]*16*95/F(768**(6-r))
  e=(F(acc[r],S)+tail+ref+alias)/3+F(1,10**12)+F(1,10**15)
  er.append(-(-e.numerator*10**7//e.denominator))
 print(it,nn,[x/1e7 for x in er],flush=True);errs.append(er)
assert errs==[[3601,13852,84357],[11531,52752,343624],[25078,133101,988483],[46286,275620,2264883],[77941,509722,4542647]]
json.dump(dict(norms=norms,errors=errs),open('adapt_budgets.json','w'))
```

```python
from math import comb
import ctypes as C,ctypes.util,sys,time
import json
N=256;S=10**30;WGT=10**600;DEN=120*S;SCALE=10**5
BUD=json.load(open('adapt_budgets.json'));NORMS=BUD['norms'];ERRORS=BUD['errors']
try:
 g=C.CDLL(ctypes.util.find_library('gmp'))
 class Z(C.Structure):_fields_=[('alloc',C.c_int),('size',C.c_int),('ptr',C.c_void_p)]
 init=g.__gmpz_init;init.argtypes=[C.POINTER(Z)]
 clear=g.__gmpz_clear;clear.argtypes=[C.POINTER(Z)]
 imp=g.__gmpz_import;imp.argtypes=[C.POINTER(Z),C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p]
 exp=g.__gmpz_export;exp.argtypes=[C.c_void_p,C.POINTER(C.c_size_t),C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.POINTER(Z)];exp.restype=C.c_void_p
 gm=g.__gmpz_mul;gm.argtypes=[C.POINTER(Z),C.POINTER(Z),C.POINTER(Z)]
 def mul(a,b):
  aa=a.to_bytes((a.bit_length()+7)//8,'little');bb=b.to_bytes((b.bit_length()+7)//8,'little');x,y,z=Z(),Z(),Z();init(C.byref(x));init(C.byref(y));init(C.byref(z))
  try:
   imp(C.byref(x),len(aa),-1,1,0,0,aa);imp(C.byref(y),len(bb),-1,1,0,0,bb);gm(C.byref(z),C.byref(x),C.byref(y));out=C.create_string_buffer(len(aa)+len(bb));n=C.c_size_t();exp(out,C.byref(n),-1,1,0,0,C.byref(z));return int.from_bytes(out.raw[:n.value],'little')
  finally:clear(C.byref(x));clear(C.byref(y));clear(C.byref(z))
except Exception:
 def mul(a,b):return a*b

def pack(a,w,step=1):return int.from_bytes(b''.join(x.to_bytes(w,'little')+b'\0'*(step-1)*w for x in a),'little')
def unpack(a,w,n):
 b=a.to_bytes(w*n,'little');return [int.from_bytes(b[i:i+w],'little') for i in range(0,len(b),w)]
def jump(a,L,bits):
 for j in range(L.bit_length()-1):a+=a<<(2*bits*(1<<j))
 return a

weights=[]
for j in range(1,6):
 a=[WGT]
 for i in range(14000):a.append(64*a[-1]//(64+j))
 assert a[-1]>10**15
 weights.append(a)

def tilt(v,it):
 assert len(v)<=len(weights[it]);a=[p*w for p,w in zip(v,reversed(weights[it][:len(v)]))];z=sum(a);sv=sum(v)
 assert 130*sv*10**35<z
 return [p*S//z for p in a]

def select(m,r):
 v=2*r+1
 if 10*v<=63*m:return 0
 if 5*v<=37*m:return 1
 if 5*v<=43*m:return 2
 if 2*v<=19*m:return 3
 return 4

def run(start=N,stop=2*N):
 import numpy as np
 from math import gcd
 P=[[1]];mass=[1]
 for m in range(1,stop):
  L=2*(m&-m);h=m//2;t=L*mass[-1]+(1<<(2*m))*mass[h];w=(t.bit_length()+7)//8;bits=8*w
  a=jump(pack(P[-1],w),L,bits);b=mul(pack([comb(2*m,j) for j in range(2*m+1)],w),pack(P[h],w,2));d=2*m+2*(len(P[h])-1)+1;p=unpack(a+b,w,d);assert sum(p)==t;P.append(p);mass.append(t)
 W=[]
 for d in range(-3,3):
  a=[sum((-1)**j*comb(6,j)*(d+3-j)**(5-i)*(d+4-j)**i for j in range(d+4)) for i in range(6)]
  b=[(i*(a[i]-a[i-1]) if i else 0)+((5-i)*(a[i+1]-a[i]) if i<5 else 0) for i in range(6)]
  c3=[20*(a[j+2]-2*a[j+1]+a[j]) for j in range(4)];c=[sum(comb(3,j)*comb(2,i-j)*c3[j] for j in range(4) if 0<=i-j<=2)//comb(5,i) for i in range(6)]
  assert all(sum(comb(3,j)*comb(2,i-j)*c3[j] for j in range(4) if 0<=i-j<=2)%comb(5,i)==0 for i in range(6));W.append([a,b,c])
 W=[[[W[5-j][r][i] for j in range(6)] for r in range(3)] for i in range(6)]
 W=np.array(W,dtype=np.int64);C=10**15;BS=10**8;V=120*C//BS
 assert 120*C%BS==0
 for r in range(3):
  assert 2*int(np.max(np.sum(np.abs(W[:,r,:]),axis=1)))*N**(r+1)*10**6 + 120*C*10**6//BS <120*C
 fac=[]
 for r in range(3):
  g=gcd(N**(r+1),V);fac.append((N**(r+1)//g,V//g))
 errs=np.array(ERRORS,dtype=np.int64)*10+100;counts=[0,0,0];smallest=None;maxscore=0;maxsecond=0;minb=BS;wc=(S*S).bit_length()//8+1;t0=time.time();cache={}
 for m in range(start,stop):
  D=len(P[m]);center=D//2+m;begin=4*N;end=11*N//2;size=end-begin
  which=[select(m,r) for r in range(begin,end)];its=sorted(set(which));pos={it:np.array([i for i,v in enumerate(which) if v==it]) for it in its}
  assert sum(len(p) for p in pos.values())==size
  w=(sum((2*(i&-i)).bit_length() for i in range(m-31,m+1))+8)//8+1;bits=8*w;J=1
  bins={it:pack(tilt([comb(2*m,j) for j in range(2*m+1)],it),wc) for it in its}
  low=np.empty((33,size,6),dtype=np.int64);up=low.copy();se=low.copy();wwall=low.copy()
  for lag in range(33):
   a=m-lag;Jv=unpack(J,w,D-len(P[a])+1);assert sum(Jv)>0
   for it in its:
    key=(a,it)
    if key not in cache:
     vv=tilt(P[a],it);assert sum(vv)<=S;cache[key]=pack(vv,wc)
    jj=tilt(Jv,it);assert sum(jj)<=S
    pp=mul(cache[key],pack(jj,wc));pv=[x//S for x in unpack(pp,wc,D)];assert sum(pv)<=S
    dv=pv
    for r,Cn in enumerate(NORMS[it],1):
     dv=[dv[0]]+[b-a for a,b in zip(dv,dv[1:])]+[-dv[-1]]
     lhs=(N**r*sum(abs(x) for x in dv)+(2*N)**r*(2*D+3))*100
     assert lhs<=S*Cn,(m,lag,it,r,lhs/S/100,Cn/100);counts[0]+=1
    prod=mul(pack(pv,wc),bins[it]);q=[x//S for x in unpack(prod,wc,D+2*m)];assert sum(q)<=S
    q=np.array([x//(S//C) for x in q[center-2+begin:center+end+3]],dtype=np.int64)
    vals=np.lib.stride_tricks.sliding_window_view(q,6)[pos[it]]
    assert int(np.max(np.abs(vals)))*int(np.max(np.sum(np.abs(W),axis=2)))<2**63
    a0=np.einsum('ij,krj->ikr',vals,W)
    for r,(num,den) in enumerate(fac):
     assert int(np.max(np.abs(a0[:,:,r])))*num<2**63
     a0[:,:,r]=a0[:,:,r]*num//den
    b,d,s=a0.transpose(2,0,1);e=errs[it]
    blo,bhi=b-e[0],b+e[0];dlo,dhi=-d-e[1],-d+e[1];shi=s+e[2]
    assert np.min(blo)>BS//1000,(m,lag,it,int(np.min(blo)))
    minb=min(minb,int(np.min(blo)))
    assert (int(np.max(np.abs(a0))) + int(np.max(e)))*SCALE <2**62
    l=SCALE*dlo//np.where(dlo>=0,bhi,blo);u=-(-SCALE*dhi//np.where(dhi>=0,blo,bhi));z=-(-SCALE*shi//np.where(shi>=0,blo,bhi));ww=-(-SCALE*(np.abs(s)+e[2])//blo)
    low[lag,pos[it]]=l;up[lag,pos[it]]=u;se[lag,pos[it]]=z;wwall[lag,pos[it]]=ww;counts[1]+=l.size
   if lag<32:J=jump(J,2*((m-lag)&-(m-lag)),bits)
  lower=low.min(axis=(0,2));upper=up.max(axis=(0,2));second=wwall.max(axis=(0,2));maxscore=max(maxscore,int(np.abs(lower).max()),int(np.abs(upper).max()));maxsecond=max(maxsecond,int(second.max()))
  assert maxscore<=50*SCALE;assert maxsecond<=1000*SCALE
  assert np.max(np.abs(se))<=1000*SCALE
  L=lower[None,:,None];U=upper[None,:,None]
  margin=np.minimum(np.min(np.minimum(-low*low+4*L*low-2*L*L,-up*up+4*L*up-2*L*L)-se*SCALE,axis=(0,2)),np.min(np.minimum(-low*low+4*U*low-2*U*U,-up*up+4*U*up-2*U*U)-se*SCALE,axis=(0,2)))
  assert np.min(margin)*100>=SCALE*SCALE,(m,int(np.argmin(margin))+begin,int(np.min(margin)))
  ii=int(np.argmin(margin));mm=int(margin[ii]);counts[2]+=size
  if smallest is None or mm<smallest[0]:smallest=(mm,m,ii+begin,which[ii],int(lower[ii]),int(upper[ii]))
  for k in list(cache):
   if k[0]<m-32:del cache[k]
  if m%4==0:print('progress',m,counts,smallest,maxscore,maxsecond,'minb',minb/BS,time.time()-t0,flush=True)
 print('RESULT',counts,smallest,maxscore,maxsecond,'minb',minb/BS,time.time()-t0,flush=True)
if __name__=='__main__':run(*(int(x) for x in sys.argv[1:]))
```

Executed totals [117612,19464192,98304], with 77856768 corners. Minimum integer margin 15355006567 (M=480, r=1024, zero-based tilt 0); normalized minimum 1.5355006567. Max score bound 745256/100000, max second-ratio bound 4105693/100000, min positive value lower bound 2333209/100000000. All 16 batches completed with no failed assertions. Full analytic theorem and finite computation remain unformalized in Lean.
