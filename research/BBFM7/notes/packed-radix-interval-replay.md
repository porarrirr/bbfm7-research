# Carry-free packed dyadic interval finite replay

Refs #1, #166, #179, #269, #276. Status: mathematical local arithmetic proof candidates and independent exact integer prototype, NOT a kernel-certified finite interval or terminal proof.

## Why this is a different bottleneck

The half-array candidate #276 saves a factor of two in stored scalar coefficients, but still needs approximately 12.07 billion scalar writes. Rather than rounding one scalar mantissa per shift, use one natural-number word for B separate p-bit lanes; for the basic implementation B=16 and p=256. Each word carries a common exponent e and two packed words L,U. Lane i encloses the exact coefficient a_i by

    digit(L,i)*2^e <= a_i <= digit(U,i)*2^e,
    digit(X,i) = floor(X/2^(p*i)) mod 2^p.

This eliminates the need for an accumulated global relative-rounding-depth estimate in this alternative checker. Every addition and multiplication by a small integer is carry free only when ALL input lanes satisfy the corresponding bounds. The implementation keeps four guard bits.

Let M_t be the word consisting of B copies of 2^t-1 in p-bit lanes. A simultaneous floor division by 2^s is precisely

    floorPacked(X,s) = (X >> s) & M_(p-s)

with M_0=0 when s>=p. Thus one shift and one bitwise AND replaces B scalar divisions. For upper rounding use t=min(s,p-2) and floorPacked(X+M_t,t). If the original lanes fit p-1 bits, this addition is carry free. Its lane is ceil(x_i/2^t); after raising the shared exponent by s>=t it is a rigorous upper bound. The lower word uses the actual s. No fictitious equality is used for the clamped upper bound. The tighter prototype invariant gives the exact ceil even for s>p-2.

The word mask test (X & (M_p xor M_t))=0 together with X<2^(pB) certifies all lane bounds at once. A shifted block uses at most two source-word slices. Compute each slice by shifting, taking a remainder modulo 2^(p*length), then shifting into the destination lanes. These are exact zero-padded slices. Align input slices to the largest exponent of the nonzero contributing words, sum with weights 1 or 2 (total weight <=4 in a pair, square or carry operation), and renormalize by three bits only if any lane reaches 2^(p-4). The result has strict headroom again. Comparison uses lower-center squared versus upper-neighbor product; cancel the common power of two before comparing the bounded mantissas.

The pinned Lean source is directly relevant: [type_checker.cpp at v4.34.0-rc2](https://github.com/leanprover/lean4/blob/v4.34.0-rc2/src/kernel/type_checker.cpp) has ordinary kernel numeral reduction cases for Nat.add, mul, div, mod, pow, land, xor, shiftLeft and shiftRight (reduce_nat). It has a default 128 MB numeral size limit. These are normal kernel arithmetic reductions, not native_decide or compile-time execution. Our 4096-bit words are far below the size limit. This justifies investigating kernel block replay, but does not establish its actual time or memory consumption; kernel evaluation and sharing of the complete replay must still be measured.

## Lean candidate and exact boundary

New module BBFM7RadixInterval.lean: digit_add, digit_mul_scalar, fits_sound, digit_floorPacked, digit_ceilPacked, digit_slicePacked, Block.raise_sound, Block.addSame_sound, scaledLE_iff, checkTriple_sound, PackedRow.check_sound and literal_step_lane. The module relates the *actual* integer coefficients to the packed enclosure and checks lower-half LC via the protected shape theorem, with no global depth premise. literal_step_lane connects the certified mask and carry enclosures to the literal protected layered recurrence from #179. Still missing: the complete Lean array-level construction and proof of all shifted source-word slices and the global checked block replay acceptance equality. In particular PackedRow.check_sound still assumes PackedRow.Rep; the external experiment below does not discharge that assumption in Lean. No new finite coverage claimed.

## Independent exact computation

The following standalone Python 3 reproducer uses only Python integers for interval calculations, exponent alignment and acceptance; no floating-point coefficient tests. The timing uses a clock only. Full-array geometry is used deliberately, independent of #276's unverified compressed proof. Compare every coefficient of every layer with a separate exact integer recurrence through m=128, including rounded cases at p=256. From m=3 through the requested endpoint check every lower-half triple.

```python
import sys, time
from dataclasses import dataclass
MAX = int(sys.argv[1]) if len(sys.argv)>1 else 256
B = int(sys.argv[2]) if len(sys.argv)>2 else 16
P = int(sys.argv[3]) if len(sys.argv)>3 else 256
PREC = P-4
BASE = 1<<P
ONE = ((1<<(P*B))-1)//(BASE-1)
LOW = [((1<<i)-1)*ONE for i in range(P+1)]
MASK = (1<<(B*P))-1
@dataclass(slots=True)
class Block:
    lo:int
    hi:int
    e:int
Z=Block(0,0,0)
@dataclass(slots=True)
class Row:
    n:int
    blocks:list
def floorlane(x,s):
    if s<=0:return x<<(-s)
    if s>=P:return 0
    return (x>>s)&LOW[P-s]
def ceillane(x,s):
    if s<=0:return x<<(-s)
    t=min(s,P-2)
    return floorlane(x+LOW[t],t)
def slice_parts(row,start):
    begin=max(0,start);end=min(row.n,start+B)
    while begin<end:
        bi,off=divmod(begin,B);n=min(end-begin,B-off)
        a=row.blocks[bi];cut=(1<<(P*n))-1
        lo=((a.lo>>(off*P))&cut)<<((begin-start)*P)
        hi=((a.hi>>(off*P))&cut)<<((begin-start)*P)
        if hi:yield Block(lo,hi,a.e)
        begin+=n
counts=[0,0,0,0]
def combine(terms,n):
    out=[]
    for j in range(0,n,B):
        parts=[(p,weight) for row,w,weight in terms
               for p in slice_parts(row,j-w)]
        counts[0]+=1;counts[1]+=len(parts)
        if not parts:out.append(Z);continue
        e=max(p.e for p,_ in parts)
        lo=hi=0
        for p,weight in parts:
            s=e-p.e
            counts[2]+=bool(s)
            lo+=weight*floorlane(p.lo,s)
            hi+=weight*ceillane(p.hi,s)
        assert (hi & (MASK^LOW[P-1]))==0
        if hi & (MASK^LOW[PREC]):
            s=3;counts[3]+=1
            lo=floorlane(lo,s);hi=ceillane(hi,s);e+=s
        assert (hi & (MASK^LOW[PREC]))==0
        out.append(Block(lo,hi,e))
    return Row(n,out)
def v2(n):return (n&-n).bit_length()-1
def mask(r,m,w=1):
    if r==0:return [(w*2**(j+1),0) for j in range(v2(m+1)+1)]
    return [(w,1)]+(mask(r-1,m//2,2*w) if m%2 else [])
def step(rows,m):
    new=[]
    for r,row in enumerate(rows):
        for w,s in mask(r,m):
            if s:
                row=combine([(row,0,1),(row,2*w,1),(row,w,2)],row.n+2*w)
            else:
                row=combine([(row,0,1),(row,w,1)],row.n+w)
        new.append(row)
    for r in range(len(rows)-1,-1,-1):
        if (m+1)%(1<<r)==0:
            assert r+1<len(rows) and new[r].n==new[r+1].n
            new[r]=combine([(new[r],0,1),(new[r+1],0,1)],new[r].n)
    return new
def exact_step(rows,m):
    def get(a,k):return a[k] if 0<=k<len(a) else 0
    new=[]
    for r,a in enumerate(rows):
        for w,s in mask(r,m):
            if s:a=[get(a,k)+2*get(a,k-w)+get(a,k-2*w)
                    for k in range(len(a)+2*w)]
            else:a=[get(a,k)+get(a,k-w) for k in range(len(a)+w)]
        new.append(a)
    for r in range(len(rows)-1,-1,-1):
        if (m+1)%(1<<r)==0:
            new[r]=[a+b for a,b in zip(new[r],new[r+1])]
    return new
def unpack(row):
    l=[];h=[]
    for a in row.blocks:
        x,y=a.lo,a.hi
        for _ in range(B):
            l.append((x&(BASE-1))<<a.e)
            h.append((y&(BASE-1))<<a.e)
            x>>=P;y>>=P
    return l[:row.n],h[:row.n]
def check(row):
    l,h=unpack(row)
    for k in range(1,(row.n+1)//2):
        if l[k]*l[k]<h[k-1]*h[k+1]:return k
    return None
levels=MAX.bit_length()+1
rows=[Row(1,[Block(1,1,0)]) for _ in range(levels)]
exact=[[1] for _ in range(levels)]
tests=matches=0;now=time.perf_counter()
for m in range(1,MAX+1):
    rows=step(rows,m-1)
    if m<=128:
        exact=exact_step(exact,m-1)
        for row,a in zip(rows,exact):
            l,h=unpack(row)
            assert len(a)==len(l)
            for x,y,z in zip(l,a,h):
                assert x<=y<=z
                matches+=1
    if m>=3:
        assert check(rows[0]) is None, m
        tests+=(rows[0].n-1)//2
    if m%32==0 or m==MAX:
        print(m,tests,matches,counts,time.perf_counter()-now,flush=True)
```

Observed completed run (256 16 256):
- 1,006,080 exact scalar coefficient enclosures across all layers through m=128, including nonzero exponent changes.
- 231,803 lower-half comparisons through m=256, no failures.
- 645,685 output word updates, 2,696,139 source fragments, 668,781 nonzero align shifts, 180,936 renormalizations.
- 10.75 seconds for this Python prototype, including exact coefficient comparisons through 128. Not a Lean benchmark.
- A separate wider-word run (512 64 1024) reached m=320, 389,979 lower-half checks with no failures, before the execution limit stopped it; it is NOT a completed m=512 run. By m=320 its printed elapsed time was 33.05 seconds. Wider words do not imply a corresponding runtime speedup.

Exact geometry through m=8191 (independent integer count, not execution of coefficients):

```python
counts={16:0,32:0,64:0};half={16:0,32:0,64:0}
full=halfw=0;r=[0]*14
for m in range(1,8192):
    v=(m&-m).bit_length()-1
    for i in range(14):
        ops=[2**j for j in range(min(i,v+1))]
        if i<=v:ops.extend(2**j for j in range(i,v+1))
        for w in ops:
            r[i]+=w;full+=2*r[i]+1;halfw+=r[i]+1
            for b in counts:
                counts[b]+=(2*r[i]+b)//b
                half[b]+=(r[i]+b)//b
    for i in range(v,-1,-1):
        assert r[i]==r[i+1]
        full+=2*r[i]+1;halfw+=r[i]+1
        for b in counts:
            counts[b]+=(2*r[i]+b)//b
            half[b]+=(r[i]+b)//b
print(full,halfw,counts,half)
```

| Storage geometry | Output updates |
|---|---:|
| scalar full | 24,133,132,119 |
| scalar half (#276) | 12,066,688,827 |
| 16-lane full | 1,508,475,181 |
| 16-lane half (projected, not implemented) | 754,322,477 |
| 32-lane full | 754,322,477 |
| 64-lane full | 377,224,493 |
| 64-lane half (projected, not implemented) | 188,675,629 |

Counts measure output blocks, not scalar work, runtime, actual kernel reductions or the number of inequalities; each block uses multiple multiword operations. The remaining full-range replay is still expensive. The more fundamental follow-on is to reduce the number of layer passes (lazy dyadic carry checkpoints or aggregated masks), and use independently checked block checkpoints if useful; do not claim the geometry alone solves full acceptance.

Environment: local Lean, Lake and gh unavailable; direct git DNS failed. Stacked on #179 head 153b2a98a41897c387571c58f5f90ce853105cef (Research CI success 46469935292), not the unverified #276. Local mandatory pinned check_research.py could not be run. New module and note only, no changes to protected sources or pre-existing modules relative to the parent. Candidate requires pinned CI and independent review. Keep #166 and #1 open.
