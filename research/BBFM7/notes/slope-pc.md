# First-difference PC route (Issue #55)

## Mathematical reduction
Write PC(p,a,b,c) for (b-a)(c-b) <= p(b^2-ac). For a prefix sequence f, set A=f(k-1), x=f(k-1)-f(k-2), y=f(k)-f(k-1), z=f(k+1)-f(k). Suppose p>=1, A>=0, x>=0, y>0. PC(p,x,y,z) is equivalent to L(z-y)<=p*y*(y-x), where L=y+(p-1)*x>0. Previous PC(p+1,A-x,A,A+y) is equivalent to (p+1)*A*(y-x)<=p*x*y. Combining these inequalities gives (p+1)*A*(z-y)*L<=p^2*x*y^2<=((p+1)*y^2-y*z)*L. Cancel L to obtain PC(p+1,A,A+y,A+y+z). The initial zero-padded boundary follows directly from PC(p,0,y,z). Thus PC(n-2) of the positive lower-half first differences implies PC(n-1) and consequently LC of the source lower half. Symmetry handles the upper half and shape handles the center. The modules BBFM7SlopePC and BBFM7StrictSlope implement this reduction, including kernel-checked independent positivity of the lower-half slopes: the smoothing summand is strictly increasing by half-index induction and the geometric summand is nondecreasing by its shape theorem.

The actual all-index slope PC inequality remains an open hypothesis. These modules are locally compiled but are not a proof of RevisedConjecture7 without that hypothesis.

## Exact arithmetic exploratory scan
Source P, odd residual R, even residual T=R/(1+X), and third residual U are as defined in the third-residual note. No failures through n=384 on the following ranges (all even n, positive lower-half first differences with zero padding):
- source n>=12, p=n-2: 126648 triples;
- residual n>=20, p=n-3: 126363 triples;
- second n>=26, p=n-4: 126246 triples;
- third n>=26, p=n-5: 126066 triples.

This is finite empirical evidence only. Reproduce with Python 3 (arbitrary precision):

```python
from math import comb
from sys import argv
limit=int(argv[1]) if len(argv)>1 else 384
rows=[[1]]; counts={};bad={};small={}
def quotient(a):
 out=[];v=0
 for x in a:v=x-v;out.append(v)
 assert out.pop()==0;return out
def strip(a):
 c=len(a)//2;A=sum(a[::2])-sum(a[1::2]);b=a[:];b[c]-=(-1)**c*A;return quotient(b)
def scan(n,tag,v,p,start):
 d=[v[0]]+[v[i]-v[i-1] for i in range(1,(len(v)-1)//2+1)]
 key=(tag,n);fail=[]
 for i in range(len(d)):
  x,y,z=d[i-1] if i else 0,d[i],d[i+1] if i+1<len(d) else 0
  if y<=0 or p*(y*y-x*z)<(y-x)*(z-y):fail.append(i)
 if n<start:
  if fail:small[key]=fail
 else:
  counts[tag]=counts.get(tag,0)+len(d)
  if fail:
   b=bad.setdefault(tag,[0,n,fail[0],n]);b[0]+=len(fail);b[3]=n
for m in range(1,limit//2+1):
 n=2*m;q=2*(m&-m);a,b=rows[-1],rows[m//2];N=max(len(a)+2*(q-1),2*len(b)-1+n);w=((sum(a)*q+(sum(b)<<n)).bit_length()+7)//8
 def pack(a,s=1):
  b=bytearray((s*(len(a)-1)+1)*w)
  for i,x in enumerate(a):b[s*i*w:(s*i+1)*w]=x.to_bytes(w,'little')
  return int.from_bytes(b,'little')
 def unpack(x):
  b=x.to_bytes(N*w,'little');return [int.from_bytes(b[i:i+w],'little') for i in range(0,len(b),w)]
 P=unpack(pack(a)*pack([1]*q,2)+pack(b,2)*pack([comb(n,k) for k in range(n+1)]));rows.append(P)
 if n<6:continue
 R=strip(P);T=quotient(R);U=strip(T)
 scan(n,'source',P,n-2,12);scan(n,'residual',R,n-3,20);scan(n,'second',T,n-4,26);scan(n,'third',U,n-5,26)
print('final',limit,counts,bad,'small',small)
```

## Verification and next step
Candidate Lean modules require Research Verification CI. Local runtime has no Lean toolchain and cannot fetch it directly. Next: verify modules with `python3 scripts/check_research.py --base origin/main`, then attempt preservation of slope PC in the exact recurrence. Generic shape or ordinary LC of summands is insufficient to establish LC of their sum; the slope invariant needs its own argument.
