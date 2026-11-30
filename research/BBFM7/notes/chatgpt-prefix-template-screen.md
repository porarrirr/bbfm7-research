# Exact positive prefix template screening

This is the independent Python 3 computation cited in
`chatgpt-positive-prefix-absorption.md`. It tests the full
polynomial identities, not floating-point ratios.

```python
from math import comb
N=512
p=[[1]]
def mul(a,b):
    if not any(a) or not any(b):return [0]*(len(a)+len(b)-1)
    assert min(a)>=0 and min(b)>=0
    w=(sum(a).bit_length()+sum(b).bit_length()+7)//8+1
    aa=int.from_bytes(b''.join(x.to_bytes(w,'little') for x in a),'little')
    bb=int.from_bytes(b''.join(x.to_bytes(w,'little') for x in b),'little')
    raw=(aa*bb).to_bytes((len(a)+len(b)-1)*w,'little')
    return [int.from_bytes(raw[i:i+w],'little') for i in range(0,len(raw),w)]
def J(a):return [1,0]*(2*((a+1)&-(a+1))-1)+[1]
def add(a,b):
    assert len(a)==len(b);return [x+y for x,y in zip(a,b)]
def div1x(a):
    r=[];v=0
    for x in a:v=x-v;r.append(v)
    assert r[-1]==0;return r[:-1]
def shape(a):
    return a==a[::-1] and min(a)>=0 and all(a[i]<=a[i+1] for i in range((len(a)-1)//2))
for m in range(1,N//2+1):
    a=mul(p[-1],J(m-1))
    b=mul([comb(2*m,k) for k in range(2*m+1)],
          [v for i,x in enumerate(p[m//2]) for v in ([x] if i==len(p[m//2])-1 else [x,0])])
    p.append(add(a,b))
count=0
for m in range(64,N//2+1):
    for h in range((m//64).bit_length()):
        L=2**h
        if m<64*L:continue
        t=m//L*L;a=t-1;src=p[a];c=len(src)//2
        A=sum((-1)**i*x for i,x in enumerate(src));assert A>0;sig=(-1)**c
        src0=src.copy();src0[c]-=sig*A;R=div1x(src0);assert shape(R)
        q=2*(t&-t);T=[1];Tprime=[1]
        for i in range(a,m):
            T=mul(T,J(i))
            if i!=a:Tprime=mul(Tprime,J(i))
        M=sum(T);r=q;d=r+L;assert c>d
        tri=mul([1]*r,[1]*(r+1));V=[M*x for x in mul([1,1],tri)]
        V[r]+=(-1)**(c-d);assert min(V)>=0
        TV=mul(T,V);assert shape(TV),(m,L)
        W=[0]*(c-d)+mul([1]*(2*L+1),V)+[0]*(c-d)
        W[c]-=sig;S=div1x(W)
        Rnew=[x-A*y for x,y in zip(R,S)];assert shape(Rnew),(m,L)
        part1=mul([1]*(2*q),mul(Tprime,Rnew))
        part2=mul([1]*(2*L+1),[0]*(c-d)+[A*x for x in TV]+[0]*(c-d))
        assert add(part1,part2)==mul(T,src),(m,L)
        count+=1
print('exact template prefix checks',count)
```

Observed output:

    exact template prefix checks 323

No failures for m=64..256, every admissible p=2^h.
This finite check is not a substitute for a kernel proof.
