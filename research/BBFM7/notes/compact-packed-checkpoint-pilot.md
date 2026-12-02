# Compact exact packed checkpoint pilot (m <= 128)

Refs #1, #166, #392, #394. Claim 7309824942. Parent #392
138afac5e23626ae347ee9e3615d99dfec316b23; main
076a1cd75734ec8b7b2f9411fd373035d2ce6d27. The recurrence module is
byte-identical to the CI-built b83161b8c341a4bfa2c27a1e4ac7ad152d4601bf
(#394 Research 46635499164). That run built BBFM7LazyCarry and
BBFM7LazyCarryReplay, but accept128 failed to reduce, not an evaluated
false result. Existing #394 independent-prefix split work is separate.

The original accept128 and source_through257 statement are unchanged.
The current proof uses thirty-two adjacent four-row fused decisions.
Each decision evaluates one tail-recursive runner which advances the exact
mass stream, advances the modular value stream, and accumulates the same
guard Boolean as the original replay. Algebra proved inside Lean projects
the two advanced streams and the replay Boolean from that single run;
appendAccepted then composes the segments. The initial value state is
the original Stream.start. Every four-row checkpoint is a literal
candidate whose entire restored Stream must equal the advanced stream
returned by the fused run. It is not a trusted digest. Even a wrong
compressor, repacker, or candidate word cannot establish the original
Boolean without the closed equalities. No external assertion is used as
a theorem premise. The tail-recursive runner was required because the
first non-tail fused version retained intermediate streams and pushed
later segments toward the 6 GiB compiler memory cap.

## Compression

At m let P_q be packedEven q as a polynomial. For r=0..7 put s=2^(r+1)
and q=floor(m/s). The r-th batched cache word is
factor(r,B)^(floor(m/2^r)) * P_q(B^s) mod B^N. Store the low
min(ceil(N/s), 2*center(2*q)+1) unweighted source coefficients of P_q,
with lane width bitLength(P_q(1)) instead of fixed p=512. The root
uses s=1 and q=m. repack expands the compact word to the destination
stride by a balanced binary tree, skipping zero subwords; restoreEntries
recomputes the fixed factors and restores every entry. Closed equality
tests check the root, every word, every factor, and the list length.
No general proof of the compression identity is needed for the pilot.

Executed exact JavaScript BigInt diagnostic using the actual parameters
M=128,p=512,N=1026,d=8:
- all 128 root words match the independent packedEven recurrence;
- all 50,235 original lower-half Turan comparisons pass;
- seven compact checkpoint root restorations and all 56 layer
  restorations match their literal lazy-stream counterparts;
- raw root/cache variable words at m=16,32,...,112 total 2,467,876 bytes
  (binary numeral payload); compact data total 254,057 bytes, 89.71%
  smaller. Excludes factors, mass stream, Lean syntax, and proof terms.
  This is not a measured Lean memory or runtime improvement.

Reproduction (Python exact arithmetic, same algorithm as the generator):
```python
M,p,N,d=128,512,1026,8
B=1<<p
mask=(1<<(p*N))-1
def v2(n): return (n&-n).bit_length()-1
def jump(x,n,s):
    for j in range(v2(n)+1):
        x=(x+(x<<(s*(2<<j))))&mask
    return x
P=[None]*(d+1)
for r in range(d,-1,-1):
    s=p<<r
    rows=[1]
    sm=1
    for q in range(1,(M>>r)+1):
        sm=(sm+(sm<<(s+1))+(sm<<(2*s)))&mask
        rows.append((jump(rows[-1],q,s)+sm*P[r+1][q//2])&mask)
    P[r]=rows
mass=[1]
for m in range(1,M+1):
    mass.append((mass[-1]<<(v2(m)+1))+(mass[m//2]<<(2*m)))
def center(n):
    return 0 if n==0 else n//2+2*center(n//2)
def fixed(r):
    x=1
    for j in range(r+1):
        for _ in range(1<<(r+1-j)):
            x=(x+(x<<(p<<j)))&mask
    return x
F=[fixed(r) for r in range(d)]
words=[1]*d
def upd(r,q):
    if r==d:
        assert q==0
        return
    if q%2: upd(r+1,q//2)
    x=F[r]*words[r]&mask
    if q%2:
        x=(jump(x,q//2+1,p<<(r+1))+
           (words[r+1] if r+1<d else 1))&mask
    words[r]=x
def compact(q,stride):
    cap=min((N+stride-1)//stride,2*center(2*q)+1)
    width=mass[q].bit_length()
    height=(cap-1).bit_length()
    x=0
    for j in reversed(range(cap)):
        a=(P[0][q]>>(p*j))&(B-1)
        assert a<1<<width
        x=(x<<width)|a
    return width,height,x
def lift(w,stride):
    a,h,x=w
    y=0
    for j in range(1<<h):
        y|=((x>>(a*j))&((1<<a)-1))<<(p*stride*j)
    return y&mask
def size(x): return (x.bit_length()+7)//8
root=1
checks=layers=raw=small=0
for m in range(1,M+1):
    upd(0,m-1)
    root=(jump(root,m,p)+words[0])&mask
    assert root==P[0][m]
    if m>=3:
        c=center(2*m)
        raw_digits=root.to_bytes((p*N+7)//8,'little')
        ds=[int.from_bytes(raw_digits[i*64:(i+1)*64],'little')
            for i in range(c+2)]
        for k in range(1,c+1):
            assert ds[k-1]*ds[k+1]<=ds[k]**2
            checks+=1
    if m%16==0 and m<128:
        w=compact(m,1)
        cs=[compact(m>>(r+1),1<<(r+1)) for r in range(d)]
        assert lift(w,1)==root
        for r,t in enumerate(cs):
            assert pow(F[r],m>>r,1<<(p*N))*lift(t,1<<(r+1))&mask==words[r]
            layers+=1
        raw+=size(root)+sum(size(x) for x in words)
        small+=size(w[2])+sum(size(t[2]) for t in cs)
print(checks,layers,raw,small)
# 50235 56 2467876 254057
```

Verification boundary: local Lean/Lake/Elan/gh absent; GitHub and elan
DNS failed. New Lean modules are uncompiled candidates, not verified
coverage. The compact form does not by itself solve memory at m=2047;
exact roots grow substantially and independent later ranges still need
a checked transition strategy. No protected changes, no new PR. Run
the existing Research verification, inspect appendAccepted and the first
state equality, then all eight segment decisions and source_through257.
Only after successful build, leanchecker and audit can any larger range
reuse this approach. Keep #166 and #1 open.
