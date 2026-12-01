# Central coarse-prefix fixed-point arithmetic soundness

Root #1; task #177; original central certificate #162 at head
c7a346bbd7b284d83f864ba81e6546bd1a46ab24. Independent audit of
the exact directed arithmetic, not a replacement for its source
path law or for the finite envelope replay. #176 and #179 address
different layers.

## Improvement

Write delta=2^-61. A positive leading-62-bit normalization loses
less than delta times its input; a zero or left-shift branch is exact.
If x'<=x and y'<=y are nonnegative approximations losing at most
e*x and f*y, then

    xy-x'y' = (x-x')y+x'(y-y') <= (e+f)xy.

Successive downward roundings also add their error budgets.
Starting at the exact power 1, the jth rational tilted power therefore
loses at most j*delta. Truncating the coefficient once and normalizing
the final product once gives (j+2)*delta. The new Lean module contains
candidate proofs of these statements and of exact natural division
bounds for right shifting and alignment.

For degree D let w_j be the exact nonnegative tilted weights,
v_j their rounded values, A_j=u*a_j the aligned values, where u is the
common binary unit and a_j is the aligned natural mantissa. Put
S=sum w_j, T=sum A_j. Each alignment loses less than u; at least one
maximum-exponent nonzero mantissa is >=2^61, so u<=delta*S.
Consequently S-T <= (2D+3)*delta*S.

A sharper coordinate normalization argument than the original
l1 estimate is available. For any coordinate,

    0<=A<=w, A<=T<=S, w-A<=S-T,
    |A/T-w/S| <= (S-T)/S.

Indeed A*S <= T*(w+S-T) by multiplying A<=w by T and A<=T
by S-T. The opposite inequality (w-(S-T))*T <= A*S follows
from w-A<=S-T, A>=0, and T<=S. Both denominators are positive.
This controls each coordinate directly, with no factor two.

Let t=sum a_j and r_j=floor(2^60*a_j/t), exactly the integer
division in the original C++ checker. The quotient/remainder
identity implies 0<=a_j/t-r_j/2^60<2^-60. Hence

    |r_j/2^60 - w_j/S| <= ((2D+3)/2^61)+2^-60
                       <= (4D+16)/2^60.

This derives the original conservative probability error budget
without assuming a normalized probability or total-mass error premise
in the array-level theorem. For the signed second difference the
three errors have multiplicities 1,2,1; thus the integer check

    B_int*Q <= 2*r_j-r_(j-1)-r_(j+1)-4*(4D+16)

implies (B_int/2^60)*Q <= 2*p_j-p_(j-1)-p_(j+1) for either sign of Q.
In particular Q may be the signed quadratic R2-(j-xi)^2. These
statements do not require preceding-row LC.

## Evidence and boundaries

Independent exact Python integer arithmetic:
902 arrays, 200858 coordinate checks, 200858 signed second-difference
checks all PASS. This included actual prefix rows m=1..36 with up to
four intervening jumps at five rational tilts and separately synthetic
extreme exponent/zero cases through degree 9198. It verifies the
per-weight budget, alignment unit, mass budget, stronger coordinate
normalization, and original signed correction by integer cross-products.
This is a diagnostic, not a replay of the 4.95-billion accepted
coefficient constructions in #162.

Kernel-verified Lean module BBFM7CentralFixedPoint.lean, endpoints
Swarm.BBFM7.CentralFixedPoint.fixedpoint_array_sound and
curvature_from_fixedpoint. It is separate from #176/#179. Local pinned
verification now passes: `python3 scripts/check_research.py --base
origin/main` completed successfully (3243 jobs; `leanchecker` replayed
every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The module models exact arithmetic, not a verified
C++ machine model: a future replay must generate the integer arrays
from the actual coarse polynomial, prove the local operation
contracts and machine-width facts or implement the checker with
unbounded naturals, and prove every accepted envelope/overlap
certificate. No terminal theorem. Keep #177 and #1 open.

## Exact independent diagnostic reproducer

```python
from random import Random
from math import comb
rng=Random(162)
SCALE=1<<60
DEL=1<<61

def normal(n,e):
    if not n: return 0,0
    k=n.bit_length()-62
    return (n>>k if k>=0 else n<<(-k)),e+k

def mul(a,b):
    return normal(a[0]*b[0],a[1]+b[1])

def jump(c,m):
    L=2*(m&-m); d=[0]*(len(c)+2*(L-1))
    for k in range(len(d)):
        d[k]=(d[k-2] if k>=2 else 0)+(c[k] if k<len(c) else 0)-(c[k-2*L] if 0<=k-2*L<len(c) else 0)
    return d

def rows(n):
    p=[[1]]
    for m in range(1,n+1):
        a=jump(p[-1],m)
        b=[comb(2*m,k) for k in range(2*m+1)]
        for j,x in enumerate(p[m//2]):
            for k,y in enumerate(b): a[2*j+k]+=x*y
        p.append(a)
    return p

count=arrays=triples=0
def verify(c,num):
    global count,arrays,triples
    D=len(c)-1; shift=12*D+128
    p=[(DEL,-61)]
    for i in range(D): p.append(normal(p[-1][0]*num,p[-1][1]-12))
    vals=[mul(normal(x,0),y) for x,y in zip(c,p)]
    E=max(e for a,e in vals if a)
    a=[(x>>(E-e)) if x and E-e<64 else 0 for x,e in vals]
    assert max(a)>=DEL
    U=1<<(E+shift); w=[]; pv=1
    for j,x in enumerate(c):
        w.append((x*pv)<<(12*(D-j)+128)); pv*=num
    v=[x<<(e+shift) if x else 0 for x,e in vals]
    A=[x*U for x in a]; S=sum(w); T=sum(A)
    assert 0<T<=S
    assert DEL*(S-T)<=(2*D+3)*S
    tn=sum(a); prob=[(x*SCALE)//tn for x in a]
    for j in range(D+1):
        assert 0<=w[j]-v[j] and DEL*(w[j]-v[j])<=(j+2)*w[j]
        assert 0<=v[j]-A[j]<U
        assert abs(A[j]*S-w[j]*T)<=(S-T)*T
        assert abs(prob[j]*S-w[j]*SCALE)<=(4*D+16)*S
        count+=1
    ww=[0]+w+[0]; pp=[0]+prob+[0]
    for j in range(D+1):
        approx=2*pp[j+1]-pp[j]-pp[j+2]-4*(4*D+16)
        assert approx*S<=SCALE*(2*ww[j+1]-ww[j]-ww[j+2])
        triples+=1
    arrays+=1

P=rows(36)
for m in range(1,37):
    for a in range(max(0,m-4),m+1):
        c=P[a]
        for j in range(a+1,m+1): c=jump(c,j)
        for n in (1536,2049,3686,3687,4096): verify(c,n)
for D in (0,1,7,63,127,511,2047,9198):
    for n in (1536,2049,3687,4096):
        c=[rng.getrandbits(rng.randrange(1,1025)) if rng.randrange(7) else 0 for j in range(D+1)]
        c[0]=max(1,c[0]); verify(c,n)
print('PASS arrays',arrays,'coordinates',count,'signed differences',triples)
```
