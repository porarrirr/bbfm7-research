# Finite kernel pilot repair

Refs #1, #166, #392, #394; claim 7309495583. The proof-only repair commit is `9ece6bf8cf1e87ff0f910d2956ab54e6158ddfce`, based on #392 head `138afac5e23626ae347ee9e3615d99dfec316b23`. It avoids broad normalization of a product equality in the odd base case of batched_step, proves the exponent identity separately, and removes the three unused simp arguments reported by CI. It preserves accept128 and source_through257. No protected changes relative to main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. Connector compare and forbidden-token scan on all six newly added Lean modules passed. These are static checks, not the mandatory local verifier.

## Exact independent pilot

The original fixed parameters of accept128 are M=128, p=512, N=1026, depth=8. The Python integer test below compares each lazy-carry packed root and its mass against an independent direct layer recurrence. It checks all lower-half triples with the same directed 48-bit mantissa inequality, including exact fallback. For these inputs the exponent search saturates nowhere. Result on this container:

    source and mass independently agree on 128 rows
    checks=50235; quick=50235; exact_fallback=0
    max_word_bits=525303; elapsed=4.397s; max_rss_kib=97816

This is an external mathematical computation, NOT Lean evaluation, NOT a new kernel-certified interval, and NOT a Lean resource benchmark. It checks the intended semantics of the same fixed inputs. In particular it cannot detect a remaining elaboration error or kernel evaluator resource failure.

```python
import time
M,p,N,d=128,512,1026,8
B=1<<p; cap=p*N; mask=(1<<cap)-1
now=time.monotonic()
vals=[1]*(d+1); smooth=[1]*(d+1)
def japply(x,q,stride,mask):
    for j in range(((q+1)&-(q+1)).bit_length()):
        x=(x+(x<<(stride*(1<<(j+1)))))&mask
    return x
def reference_step(r,q):
    if q%2: reference_step(r+1,q//2)
    s=p<<r
    u=smooth[r]
    smooth[r]=(u+(u<<(s+1))+(u<<(2*s)))&mask
    vals[r]=(japply(vals[r],q,s,mask)+smooth[r]*vals[r+1])&mask
def make_factors(basep,limit,d):
    if limit is None:
        return [1<<((1<<(r+2))-2) for r in range(d)]
    C=1<<limit; out=[]
    for r in range(d):
        f=1
        for j in range(r+1):
            f=f*pow(1+(1<<(basep<<j)),1<<(r+1-j),C)%C
        out.append(f)
    return out
fs=make_factors(p,cap,d); mf=make_factors(0,None,d)
v=[1]*d; mv=[1]*d; root=mass=1
ref_mass=[1]
def step(r,q):
    if q%2: step(r+1,q//2)
    v[r]=v[r]*fs[r]&mask
    mv[r]*=mf[r]
    if q%2:
        v[r]=(japply(v[r],q//2,p<<(r+1),mask)+v[r+1])&mask
        mv[r]=(mv[r]<<((q//2+1)&-(q//2+1)).bit_length())+mv[r+1]
def center(n):
    if n==0:return 0
    return n//2+2*center(n//2)
def bounds(x):
    e=max(0,x.bit_length()-48)
    l=x>>e
    return l,l+bool(e),e
checks=quick=fallback=0; maxbits=0
for m in range(1,M+1):
    step(0,m-1)
    root=(japply(root,m-1,p,mask)+v[0])&mask
    mass=(mass<<((m&-m).bit_length()))+mv[0]
    ref_mass.append((ref_mass[m-1]<<((m&-m).bit_length()))+(ref_mass[m//2]<<(2*m)))
    reference_step(0,m-1)
    assert root==vals[0], ('row',m)
    assert mass==ref_mass[m], ('mass',m)
    if m<3: continue
    c=center(2*m); t=c.bit_length()
    assert 2*m<1<<14 and c+2<=N and mass<B and c<=1<<t
    x=root
    a=x&(B-1); x>>=p; b=x&(B-1); x>>=p
    for k in range(1,c+1):
        z=x&(B-1); x>>=p
        al,ah,ae=bounds(a); bl,bh,be=bounds(b); cl,ch,ce=bounds(z)
        qc=(ah*ch<<(ae+ce)) <= (bl*bl<<(2*be))
        assert qc or a*z<=b*b, (m,k)
        quick+=qc; fallback+=not qc; checks+=1
        a,b=b,z
    maxbits=max(maxbits,root.bit_length())
print(checks,quick,fallback,maxbits,time.monotonic()-now)
```

## Verification commands

On a pinned Lean v4.34.0-rc2 checkout, after obtaining the Mathlib cache:

    lake build Swarm.Contributions.BBFM7LazyCarry
    lake build Swarm.Contributions.BBFM7LazyCarryReplay
    lake build Swarm.Contributions.BBFM7LazyCarryBase
    python3 scripts/check_research.py --base origin/main

Alternatively manually dispatch the existing research.yml workflow on this pilot branch. The branch is not a pull request, so push alone does not trigger it. The available connector has no dispatch action. Local Lean/Lake/Elan/gh absent and GitHub/raw host resolution fails, so neither mandatory local verification nor axiom audit was run.

If all pilot checks pass, transplant the repair into the full #394 attempt and verify the existing serial ranges, without weakening any hypothesis or the endpoint. If the pilot runs out of memory, record the exact phase and first failing closed decision, not just the external result. Keep #166 and #1 open. No new PR is opened; this branch is an isolated, unverified repair candidate, not a new proof.
