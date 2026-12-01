# Bit-parallel exact mantissa lanes: finite replay feasibility

Refs #1, #166, #269, #296, #394. This is a diagnostic, not a new Lean proof. Main at 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. The #394 repaired recurrence and soundness modules compiled at b83161b8, but accept128 failed before the complete acceptance. The separate split128 repair was already claimed; do not duplicate or interrupt it.

## Exact arithmetic

Take W=72, B=2^W and R=(B^n-1)/(B-1). Represent n mantissas and exponents as separate packed natural numbers A=sum a_i B^i and E=sum e_i B^i, with a_i<2^64 and e_i<2^14. Zero padding agrees with arrRead and shiftRead. A lane selector S has digits in {0,1}; S(B-1) has all bits set in each selected lane, no bits in others. Thus select(S,A,C)=C XOR ((A XOR C) AND S(B-1)) is a componentwise conditional.

For two exponent words E,F, let G=2^14. Each digit of E+GR-F is e_i+G-f_i in [1,2G-1]. No cross-lane borrow or carry occurs. The guard bit at position 14 selects e_i>=f_i. Select the larger exponent and its mantissa; subtract the selected lower exponent word componentwise. The resulting difference d_i is nonnegative and <G.

To align the lower mantissa, for j=0..5 conditionally right-shift by 2^j per lane according to bit j of the difference. Mask the shifted word with R(2^(64-2^j)-1) to discard spill from adjacent lanes: the wanted bits are precisely the low 64-2^j bits in each lane. Then zero all lanes with difference >=64, selected by guard bit 14 of D+(G-64)R. The aligned mantissa is therefore exactly floor(a_i / 2^d_i), including when d_i>=64. Add aligned and larger mantissas; since the sum is <2^65<B, there is no inter-lane carry. Bit 64 is exactly the overflow flag; conditionally divide that lane by two, retain the low 64 bits, and add one to its exponent. The output matches the literal #296 addDown. Ties pick the first operand, as the source does. doubleExact uses bit 63 to select unchanged mantissa + incremented exponent or doubled mantissa + unchanged exponent.

This calculation uses only Nat addition/subtraction/multiplication, powers, shifts, and bitwise AND/XOR, which the pinned kernel handles on literals (leanprover/lean4 v4.34.0-rc2 src/kernel/type_checker.cpp reduce_nat). Nothing relies on native evaluation. Formalization still needs per-digit no-carry/borrow and bitwise lemmas, input exponent bounds (or a checked guard), and a pointwise equality theorem to the verified RowState operations. Output exponents must be checked again before reuse. A blockwise version can bound kernel numeral/cache size by using fixed-size tiles and checked halos. Do not assert a speedup until measured in the kernel.

## Executed Python diagnostic

Every intermediate mask and carry update of the literal #296 recurrence was compared against a separate scalar implementation with the same rounding order. At m<=128: 4,343 vector additions, 3,438,071 scalar-lane additions, max width 2,049 lanes, max exponent 439; all agree. At m<=256: 9,718 vector additions, 17,685,494 scalar-lane additions, max width 4,609 lanes, max exponent 950; all agree; 12.571 seconds elapsed, 108,560 KiB process max RSS (both implementations and comparison combined). Also tested 23,960 random lane pairs including exponent differences greater than 63, plus doubling. These are not Lean timings or new LC coverage. The vector counts are not counts of underlying big-integer operations. Full m<=2047 replay remains untested by this new algorithm.

Reproduce: save the code below as packed_mantissa.py and run python3 packed_mantissa.py 256.

```python
from functools import lru_cache
from time import perf_counter
import random, sys
W=72
B=(1<<W)-1
A=(1<<64)-1
G=1<<14
@lru_cache(maxsize=64)
def rep(n):
    return ((1<<(W*n))-1)//B

def select(s,a,b):
    return b ^ ((a^b)&((s<<W)-s))

def add(x,y):
    a,e,n=x; b,f,m=y; n=max(n,m); R=rep(n)
    s=((e+(R<<14)-f)&(R<<14))>>14
    hi=select(s,a,b); lo=select(s,b,a)
    E=select(s,e,f); F=select(s,f,e)
    d=E-F
    for j in range(6):
        q=1<<j
        s=(d>>j)&R
        lo=select(s,(lo>>q)&(R*((1<<(64-q))-1)),lo)
    s=((d+R*(G-64))&(R<<14))>>14
    lo=select(s,0,lo)
    z=hi+lo
    carry=(z>>64)&R
    z=select(carry,(z>>1)&(R*A),z)
    return z,E+carry,n

def twice(x):
    a,e,n=x; R=rep(n); s=(a>>63)&R
    return select(s,a,a<<1),e+s,n

def shift(x,w):
    a,e,n=x; return a<<(W*w),e<<(W*w),n+w

def pair(x,w): return add(x,shift(x,w))
def square(x,w): return add(add(x,shift(x,2*w)),twice(shift(x,w)))

def pack(xs):
    a=int.from_bytes(b''.join(x.to_bytes(9,'little') for x,e in xs),'little')
    e=int.from_bytes(b''.join(e.to_bytes(9,'little') for x,e in xs),'little')
    return a,e,len(xs)

def unpack(x):
    a,e,n=x; a=a.to_bytes(9*n,'little'); e=e.to_bytes(9*n,'little')
    return [(int.from_bytes(a[i:i+9],'little'),int.from_bytes(e[i:i+9],'little')) for i in range(0,len(a),9)]

def scalar(x,y):
    a,e=x; b,f=y
    if e<f: a,b=b,a; e,f=f,e
    z=a+(b>>(e-f))
    return (z>>1,e+1) if z>=1<<64 else (z,e)

def scalar_twice(x):
    a,e=x
    return (a,e+1) if a>=1<<63 else (2*a,e)

def scalar_add(x,y):
    z=(0,0); n=max(len(x),len(y))
    return [scalar(x[i] if i<len(x) else z,y[i] if i<len(y) else z) for i in range(n)]

def scalar_pair(x,w): return scalar_add(x,[(0,0)]*w+x)
def scalar_square(x,w): return scalar_add(scalar_add(x,[(0,0)]*(2*w)+x),[(0,0)]*w+[scalar_twice(a) for a in x])

def masks(r,m,w=1):
    if r==0:
        v=((m+1)&-(m+1)).bit_length()-1
        return [(1,w<<(j+1)) for j in range(v+1)]
    return [(2,w)]+(masks(r-1,m//2,2*w) if m%2 else [])

def carry(r,m): return (m+1)%(1<<r)==0

def run(limit):
    D=limit.bit_length()+1
    p=[(1,0,1)]*D; q=[[(1,0)]]*D
    ops=lanes=0; maxn=0; maxe=0; start=perf_counter()
    for m in range(limit):
        for r in range(D-1,-1,-1):
            for kind,w in masks(r,m):
                if kind==1:
                    p[r]=pair(p[r],w); q[r]=scalar_pair(q[r],w); ops+=1; lanes+=len(q[r])
                else:
                    n=len(q[r]); p[r]=square(p[r],w); q[r]=scalar_square(q[r],w); ops+=2; lanes+=2*(n+2*w)
                assert unpack(p[r])==q[r],(m,r,kind,w)
            if carry(r,m):
                p[r]=add(p[r],p[r+1]); q[r]=scalar_add(q[r],q[r+1]); ops+=1; lanes+=len(q[r])
                assert unpack(p[r])==q[r],(m,r,'carry')
            maxn=max(maxn,len(q[r])); maxe=max(maxe,max(e for a,e in q[r]))
    print(f'actual rows={limit}, layers={D}, vector_adds={ops}, scalar_lane_adds={lanes}, max_lanes={maxn}, max_exponent={maxe}, elapsed={perf_counter()-start:.3f}s, all intermediate states agree',flush=True)

def fuzz():
    rng=random.Random(166)
    for n in [1,2,3,7,32,129,1024]:
        for k in range(20):
            a=[(rng.randrange(1<<64),rng.randrange(8192)) for i in range(n)]
            b=[(rng.randrange(1<<64),max(0,min(8191,e+rng.randrange(-80,81)))) for _,e in a]
            assert unpack(add(pack(a),pack(b)))==scalar_add(a,b)
            assert unpack(twice(pack(a)))==[scalar_twice(x) for x in a]
    print('fuzz 23,960 lane pairs passed (including large exponent differences)',flush=True)

if __name__=='__main__':
    fuzz(); run(int(sys.argv[1]) if len(sys.argv)>1 else 128)
```

No Lean module or protected file was changed; local pinned Lean, Lake, Elan and gh are unavailable, git and Lean installer DNS fail. This note is an independently reproducible diagnostic only. Prefer the existing exact #394 split replay if it succeeds. If it encounters resource limits at high rows, prove the packed lane equality to #296, use #269 checked checkpoint composition, and perform actual closed kernel pilot and axiom audit before scaling. Keep #166 and #1 open.
