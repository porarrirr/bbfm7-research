# Third residual: exact recurrence and unconditional second-residual shape

Root #1; related #40, #34 and PRs #30/#43/#44/#46. Status: mathematical derivation, exact finite screening, candidate Lean modules pending verification.

## Definitions and exact recurrence

Write P_n=numB(n), C_n=center(n), A_n=P_n(-1), R_n the upstream odd residual, and T_n=R_n/(1+X). Odd reflection of R_n makes this division exact. Define B_n=T_n(-1) and
U_n=(T_n-(-1)^(C_n-1) B_n X^(C_n-1))/(1+X).
The latter has odd degree 2C_n-3 and symmetric coefficients, since the numerator has even reflection and vanishes at -1.

For n=2m+2, q=jumpLength(m), c=C_(n-2), a=(-1)^c A_(n-2), b=(-1)^(c-1) B_(n-2), J=sum_{j=0}^{q-1} X^(2j), let
D=(J+q X^(q-1))/(1+X) (the upstream correction),
E=D/(1+X), and H=(E-E(-1) X^(q-2))/(1+X).
D has odd reflection, so E exists, and q is even, so H also exists. C_n=c+q-1. Divide the exact residual recurrence to obtain
```
T_n = J T_(n-2) + (1+X)^(n-2) P_(n/2)(X^2) + a X^c E.
B_n = q B_(n-2) + A_(n-2) E(-1).
U_n = J U_(n-2) + (1+X)^(n-3) P_(n/2)(X^2)
      + b X^(c-1) D + a X^c H.
```
For the last identity multiply by 1+X, use the first two identities and the center/sign relation. This is an exact identity, not a surrogate sequence. In fact E(-1)=q(q^2-1)/6: differentiate (1+X)^2 E=J+q X^(q-1) twice, evaluate at -1, and sum the quadratic polynomial over j. The Lean candidate needs only the weaker uniform bounds below.

## Uniform bounds and mathematical shape proof

The existing bound |D_k|<=q and the coefficient recursion Q_k=P_k-Q_(k-1) for (1+X)Q=P give |E_k|<=2q^2 (degree at most 2q-4), hence |E(-1)|<=4q^3. Applying the same recursion to H gives |H_k|<=12q^4 (degree at most 2q-5, with zero H for q=2). Since B_2=2 and A_2=2, induction gives |B_(2m)|<=16m^3 A_(2m): use q<=2(m+1), A_n=q A_(n-2) and 16m^3+4q^2<=16(m+1)^3. Thus the combined correction K=b X^(c-1)D+a X^c H has
|K_k|<=128(m+1)^3 A_n<=128(m+1)^3 2^n,
and is zero below c-1. Its first differences have absolute value <=256(m+1)^3 2^n.

Induct on m from n=96 (the exact existing r096 list gives the T_96 and U_96 lists by division; checked by the upstream residualCheck_identity). Assume U_(n-2) has symmetric nonnegative unimodal shape. Its odd degree makes J U_(n-2) unimodal by the upstream odd-geometric theorem. The other term S=(1+X)^(n-3)P_(m+1)(X^2) also has that shape by positive binomial smoothing. In the entire central window
C_n-1-n <= k < C_n-1,
the upstream central_slope_transfer with t=m and e=2 floor((m+1)/2)>=m proves
S_k-S_(k-1) >= 3^e choose(2m-3,m-2) >= 3^(2m),
where the last inequality uses central_smoothing_budget_four. Its hypotheses hold because e>=48, W=e+2>=m+1, and the center of the smoothed polynomial is m+2C_(m+1)=C_n-1.

For m>=48, 3^(2m)>=1024(m+1)^3 2^(2m+2), by direct base m=48 and induction using (m+2)^3<=2(m+1)^3. Hence in this window
U_k-U_(k-1) >=512(m+1)^3 2^n.
Below the window the correction is identically zero, since q<=n. Reflection handles the upper half and the two equal middle coefficients; the constant coefficient is b(n)>0. This proves unconditional shape of U for all even n>=96 given the finite base. Reconstruct T=(1+X)U+(-1)^(C_n-1) B_n X^(C_n-1). Away from the center, binomial closure supplies shape. At its center, the last lower-half first difference of U dominates |B_n| by the preceding slope bound and |B_n|<=16(n/2)^3 A_n. Thus T also has unconditional shape for even n>=96.

This removes the separate second-residual shape hypothesis by a different route from #44 (which inferred it from PC), and gives an explicit strong third-residual slope. It does not prove PC of T or U, nor the mixed residual PC inequality. The endpoint is still open.

## Exact computational screening

A local integer computation based on the exact source recurrence checked both new quotient recurrences coefficient by coefficient, the alternating mass identity (including the exact closed form for E(-1)), the correction coefficient bound, and the stated central slope bound. Through n=384:
- 505407 individual coefficient identities for the two quotient recurrences (n=4..384).
- 34704 central third-residual slope inequalities (n=98..384).
- 120823 lower-half consecutive inequalities each for T and U (n=96..384).
- All passed. The n=96 lists are computed from the source and checked as symmetric nonnegative unimodal. This is supplemental exact arithmetic, not a verified Lean result.

Reproduction:
```python
from math import comb
from sys import argv
limit=int(argv[1]) if len(argv)>1 else 384
rows=[[1]]; prevT=prevU=None; Aold=Bold=0
checks=[0,0,0,0]
def quotient(a):
    out=[]; prev=0
    for x in a:
        prev=x-prev; out.append(prev)
    assert out.pop()==0
    return out
def alt(a): return sum(a[::2])-sum(a[1::2])
def strip(a):
    c=len(a)//2; A=alt(a); p=a[:];p[c]-=(-1)**c*A
    return quotient(p),A
def even_convolve(a,q,N):
    out=[]; sums=[0,0]
    for i in range(N):
        t=i%2
        if i<len(a): sums[t]+=a[i]
        if 0<=i-2*q<len(a): sums[t]-=a[i-2*q]
        out.append(sums[t])
    return out
def add_shift(a,b,s,f):
    for i,x in enumerate(b): a[s+i]+=f*x
for m in range(1,limit//2+1):
    n=2*m; q=2*(m&-m); p,h=rows[-1],rows[m//2]
    w=((sum(p)*q+(sum(h)<<n)).bit_length()+7)//8
    N=max(len(p)+2*(q-1),2*len(h)-1+n)
    def pack(a,s=1):
        b=bytearray((s*(len(a)-1)+1)*w)
        for i,x in enumerate(a): b[s*i*w:(s*i+1)*w]=x.to_bytes(w,'little')
        return int.from_bytes(b,'little')
    def unpack(a):
        b=a.to_bytes(N*w,'little')
        return [int.from_bytes(b[i:i+w],'little') for i in range(0,len(b),w)]
    f=even_convolve(p,q,N)
    g=unpack(pack(h,2)*pack([comb(n,i) for i in range(n+1)]))
    a=[x+y for x,y in zip(f,g)];rows.append(a)
    R,A=strip(a);T=quotient(R);U,B=strip(T)
    assert T==T[::-1] and U==U[::-1]
    assert abs(B)<=16*m**3*A
    if m>1:
        c=(len(p)-1)//2
        J=[int(i%2==0) for i in range(2*q-1)];J[q-1]+=q
        D=quotient(J);E=quotient(D);H,e=strip(E)
        assert e==q*(q*q-1)//6
        assert B==q*Bold+Aold*e
        G2=quotient(quotient(g));G3=quotient(G2)
        X=even_convolve(prevT,q,len(T));X=[x+y for x,y in zip(X,G2)]
        add_shift(X,E,c,(-1)**c*Aold); assert X==T
        Y=even_convolve(prevU,q,len(U));Y=[x+y for x,y in zip(Y,G3)]
        K=[0]*len(U); add_shift(K,D,c-1,(-1)**(c-1)*Bold);add_shift(K,H,c,(-1)**c*Aold)
        assert max(map(abs,K),default=0)<=128*m**3*A
        assert [x+y for x,y in zip(Y,K)]==U
        checks[0]+=len(T)+len(U)
        if m>=49:
            cnew=(len(T)-1)//2
            assert 1024*m**3*2**n<=3**(n-2)
            assert all(U[k]-U[k-1]>=512*m**3*2**n for k in range(cnew-n,cnew))
            checks[1]+=n
    for j,v in enumerate([T,U]):
        if n>=96:
            assert all(x>=0 for x in v)
            assert all(v[k]<=v[k+1] for k in range(len(v)//2))
            checks[2+j]+=len(v)//2
    prevT,prevU,Aold,Bold=T,U,A,B
print('final',limit,checks)
```

Output: `final 384 [505407, 34704, 120823, 120823]`.

## Lean and next step

New modules: BBFM7ThirdResidual, BBFM7ThirdResidualBounds, BBFM7ThirdResidualShape under Swarm/Contributions. Candidate endpoint of this subtask: Swarm.BBFM7.ThirdResidual.secondResidual_shape_even. No protected sources, registry, verifier or dependencies modified. Local environment lacks Lean, Lake and gh and direct git DNS failed, so no local build/audit was possible. Request Research verification; only successful kernel replay and independent review can certify these results.

Next: prove T or U power-concavity, and the mixed residual defect (Issue #35); do not confuse symmetric unimodality with log-concavity. The recurrence gives a possible higher-residual induction hierarchy, but climbing it alone does not close the mixed-defect problem.

## CI handoff
Run 46397998565 reached Lean and exposed three errors in the first module; commit c977d50 corrects the reported style and ring elaboration issues. The subsequent run 46399132581 stopped before Lean because main changed AGENTS.md between the event base and merge checkout. The actual branch comparison contains only the three contribution modules and this note. This note update requests verification against the current base. The remaining proof obligations are PC of the residuals and control of the mixed term; no terminal claim is made.
