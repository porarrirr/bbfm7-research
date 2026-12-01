# Finite replay: first CI repair and compact source checkpoints

Refs #1, #166, #392, #394. Claim 7309513925. Branch starts from #392
at 138afac5e23626ae347ee9e3615d99dfec316b23, main at
076a1cd75734ec8b7b2f9411fd373035d2ce6d27. The repair commit is
9e682e5058991e15b81aa58404fc44fe5cc32030. The existing PR branches are unchanged.

## Repair and verification boundary

Research run 46583225760 (job 142422703900), and #394 run
46583437632 (job 142423412166), stopped in BBFM7LazyCarry before
evaluating any closed range. The odd base case now proves the exponent
equality separately, makes all fixed powers explicit, uses the original
packedEven recurrence and associativity/commutativity, and removes the three
reported unused simp arguments. Only the proof script changed.
The original accept128 and source_through257 declarations remain intact.
Diff against main: six added Lean modules and notes only; the changed
Lean modules were scanned using the forbidden-token pattern of the
protected verifier, zero matches. This is a static source scan, not
check_research.py or a kernel audit.

Local lean/lake/elan/gh absent; GitHub and releases.lean-lang.org DNS
resolution failed, elan installer download failed, and apt-get download
elan reported no package. No local Lean verification, no workflow-dispatch
action available through the connector, no new PR. The existing Research
verification workflow supports manual dispatch on this branch. Run:

    gh workflow run research.yml --ref agent/bbfm7-finite128-ci-repair-20261201

On a checkout with the pinned Lean v4.34.0-rc2 and Mathlib cache:

    lake build Swarm.Contributions.BBFM7LazyCarry
    lake build Swarm.Contributions.BBFM7LazyCarryReplay
    lake build Swarm.Contributions.BBFM7LazyCarryBase
    python3 scripts/check_research.py --base origin/main

Do not submit or merge this branch as verified until actual kernel and
axiom checks succeed. The original #166 range m<=8191 exceeds the reduced
goal m<=2047; #394 remains unverified.

## New checkpoint representation (paper derivation, exact diagnostic)

Let P_q(B) = packedEven q B, F_r(B) = factor r B. The exact identity is

    batched r q B = F_r(B)^q * P_(q/2)(B^(2^(r+1))).

Base r=0 is batched_base and pow_mul. For r+1 apply batched_succ and the
induction hypothesis at B^2, then combine the two factors by mul_pow
and (B^2)^(2^(r+1)) = B^(2^(r+2)). This uses no numerical premise.

For a checkpoint at row m with modulus B^N, let s=2^(r+1).
Instead of serializing the full batched cache word at level r, store

    X_r = P_(m/s)(B) mod B^ceil(N/s).

The source mass guard gives exact base-B digits without carries. Lift
digit i of X_r to digit s*i; omitted digits have s*i>=N and hence vanish
modulo B^N. Multiply by F_r(B)^(m/2^r) modulo B^N to reconstruct the
original cache word. Keep the exact root word and handle the separate
mass stream by its exact recurrence. Fixed factors are recomputed, not
trusted. A Lean implementation must prove the digit-lifting and factor
identity, and certify all checkpoint transitions from the verified initial
state. No hash or external acceptance substitutes for this.

Executed exact Python 3 integer diagnostic with the actual accept128
parameters (M=128,p=512,N=1026,d=8):
- all 128 direct/lazy root words equal;
- all 1024 batched cache states equal their direct layer values;
- 50,235 literal lower-half Turan comparisons, zero failures and zero
  leading-48-bit comparison fallbacks;
- 64 compact checkpoint reconstructions (all eight layers at all eight
  checkpoints m=16,32,...,128) equal the original cache words.

For the seven intermediate checkpoints through m=112, variable-word
binary payload (root plus cache, excluding fixed factors, separate mass
state, syntax and proof terms) decreases from 2,467,876 to 571,287 bytes,
a 76.85% decrease. At m=128, from 590,967 to 129,337 bytes. This is a
payload measure, not a Lean memory or time improvement. The compact
representation is not yet implemented or verified in Lean.

## Reproducer (Python, external computation only)

```python
from functools import lru_cache
M,p,N,d=128,512,1026,8
bits=p*N
mask=(1<<bits)-1
B=1<<p
def v2(n):
    return (n&-n).bit_length()-1
def jump(x,n,s):
    for j in range(v2(n)+1):
        x=(x+(x<<(s*(2<<j))))&mask
    return x
P=[[] for _ in range(d+1)]
for r in reversed(range(d+1)):
    qmax=M>>r
    s=p<<r
    rows=[1]
    sm=1
    for q in range(1,qmax+1):
        sm=(sm+(sm<<(s+1))+(sm<<(2*s)))&mask
        rows.append((jump(rows[-1],q,s)+sm*P[r+1][q//2])&mask)
    P[r]=rows
def fixed(r):
    x=1
    for j in range(r+1):
        for _ in range(1<<(r+1-j)):
            x=(x+(x<<(p<<j)))&mask
    return x
F=[fixed(r) for r in range(d)]
@lru_cache(None)
def layer(r,m,sidx):
    if r==0:return P[sidx][m]
    s=p<<sidx
    sm=pow(1+(1<<s),2*m,1<<bits)
    return sm*layer(r-1,m//2,sidx+1)&mask
words=[1]*d
root=1
mass=[1]
def upd(r,q):
    if r==d:
        assert q==0
        return
    if q%2:upd(r+1,q//2)
    z=F[r]*words[r]&mask
    if q%2:z=(jump(z,q//2+1,p<<(r+1))+(words[r+1] if r+1<d else 1))&mask
    words[r]=z
@lru_cache(None)
def center(n):
    return 0 if not n else n//2+2*center(n//2)
def mant(x):
    e=min(16383,max(0,x.bit_length()-48))
    l=x>>e
    return l,l+bool(e),e
def powmask(a,n):
    z=1
    while n:
        if n&1:z=z*a&mask
        n>>=1
        if n:a=a*a&mask
    return z
nchecks=matches=cachechecks=fallbacks=compact_checks=0
cp_sizes=[]
compact_sizes=[]
for m in range(1,M+1):
    upd(0,m-1)
    root=(jump(root,m,p)+words[0])&mask
    assert root==P[0][m]
    for r,w in enumerate(words):
        assert w==layer(r+1,(m>>r)<<r,0)
        cachechecks+=1
    mass.append((mass[-1]<<(v2(m)+1))+(mass[m//2]<<(2*m)))
    if m>=3:
        c=center(2*m)
        assert c+2<=N and mass[m]<B and 2*m<2**14 and c<=2**(c.bit_length())
        raw=root.to_bytes((bits+7)//8,'little')
        ds=[int.from_bytes(raw[k*64:(k+1)*64],'little') for k in range(c+2)]
        assert sum(ds)<=mass[m]
        matches+=len(ds)
        for k in range(1,c+1):
            a,b,z=ds[k-1:k+2]
            assert a*z<=b*b
            la,ha,ea=mant(a); lb,hb,eb=mant(b); lz,hz,ez=mant(z)
            if (ha*hz<<(ea+ez)) > (lb*lb<<(2*eb)):fallbacks+=1
            nchecks+=1
    if m%16==0:
        cp_sizes.append((m,sum((x.bit_length()+7)//8 for x in [root]+words)))
        compact=[root]
        for r,w in enumerate(words):
            stride=1<<(r+1)
            cap=(N+stride-1)//stride
            x=P[0][m//stride] & ((1<<(p*cap))-1)
            compact.append(x)
            raw=x.to_bytes(cap*64,'little')
            buf=bytearray(N*64)
            for i in range(cap):
                off=i*stride*64
                buf[off:off+64]=raw[i*64:(i+1)*64]
            lifted=int.from_bytes(buf,'little')
            assert lifted==P[r+1][m//stride]
            assert (powmask(F[r],m>>r)*lifted)&mask==w
            compact_checks+=1
        compact_sizes.append((m,sum((x.bit_length()+7)//8 for x in compact)))
print(nchecks,fallbacks,matches,cachechecks,compact_checks)
print(cp_sizes,compact_sizes)
print(sum(x[1] for x in cp_sizes[:-1]),sum(x[1] for x in compact_sizes[:-1]))
```

Next: dispatch the unmodified Research workflow on the repair branch.
If accept128 exceeds memory, use the compact source checkpoint identity
and closed individual transition/guard decisions, with explicit checked
source linkage. No new full-range proof claim.
