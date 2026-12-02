# Positive multiscale first-fill hierarchy

Refs #1, #65, #66, #70. This is a candidate Lean contribution and exact finite
computation, not a proof of the full conjecture.

## Exact all-scale identity

Let P_m = numB(2m), J_m = jump(m), A = (1+X)^2, B = 1+X^2, and define
H_(2r)=1, H_(2r+1)=J_r(X^2), so J_m=B H_m.
Write S_m=(1+X)^(2m+2) numB(m+1)(X^2).
The first-fill decomposition is

    P_(m+1) = E_m + R_m
    E_m = A H_m P_m
    R_m = S_m - 2X H_m P_m.

Rather than analyze the difference of two large, comparable polynomials, the
new identities remove subtraction entirely:

    R_0 = B
    R_(2r+2) = B R_(2r+1)
    R_(2r+1) = B J_r(X^2) R_(2r)
       + (1+X)^(4r+4) B^(2r+2) numB(r+1)(X^4).

Consequently, with V_0=1 and

    V_(r+1) = J_r(X^2) V_r + (1+X)^(4r+4) numB(r+1)(X^4),

we have the exact positive factorization

    R_m = B^(m+1) V_floor((m+1)/2).

The above is the d=1 case of a genuinely scale-uniform identity. For any
polynomial A and integer scale d>=1, set

    Q(d,A,0) = 1
    Q(d,A,m+1) = J_m(X^d) Q(d,A,m)
                 + A^(m+1) numB(m+1)(X^(2d))
    B_d = 1+X^(2d)
    H_d(2r)=1, H_d(2r+1)=J_r(X^(2d)).

Then

    Q(d,A,m+1) =
      A H_d(m) Q(d,A,m)
      + B_d^(m+1) Q(2d,A^2,floor((m+1)/2)).            (H)

In particular Q(1,(1+X)^2,m)=P_m and Q(2,(1+X)^4,r)=V_r.
Formula (H) can be iterated to arbitrary dyadic depth, with strictly smaller
indices in both branches and no negative coefficients when A is nonnegative.
The proof uses the exact source recurrence, the odd/even identity, and the
elementary switch: if q=B H old+S=A H old+R, then Bq+AS=Aq+BR. Applying
it alternately at the two parities gives (H) by induction on pairs.

Candidate formal endpoints:
- `Swarm.BBFM7.ScaleHierarchy.split`, `source_identification`, `scaled_nonneg`
- `Swarm.BBFM7.MultiscaleFill.remainder_factor`, `remainder_nonneg`
- `Swarm.BBFM7.MultiscaleFill.even_first_fill_step`.

At even m=2r the first-fill geometric polynomial E_m=A P_m is ordinary
two-fold Bernoulli convolution. Its PC parameter increases by two via the
upstream closure theorem. Thus, under PC(4r-1) of P_m, the step to PC(4r+1)
needs only PC(4r+1) of the factored R_m and the actual mixed PC(E_m,R_m).
The other parity still needs geometric PC for E_m as well. The scale
hierarchy does not prove these curvature claims by positivity alone.

## Exact screening and a new obstruction

All counts use even source n=2t; E,R are for m=t-1. Define the local defects

    D_p(a,b,c)=p(b*b-a*c)-(b-a)*(c-b)
    M_p((a,b,c),(A,B,C)) =
      p*(2*b*B-a*C-A*c)-(b-a)*(C-B)-(B-A)*(c-b).

For the full gap fill write F=uniform(2*jumpLength(m)-1)*P_m and
T=P_(m+1)-F, as in #66.

Carry-free exact arithmetic over the full lower half for even n=20..384:
- 126,363 triples each for E, R, F/T.
- E and R each satisfy LC and PC(n-1), and their mixed LC and mixed PC pass.
- T satisfies LC and PC(n-1), and the mixed LC and mixed PC(F,T) pass.
- The bare quotient V is not universally LC: 4 violating lower-half
  triples in this range, first at source n=20, quotient index 22.
  Removing the common sparse mask and assuming LC of the quotient is not
  valid without a carefully delimited base or an accumulated-mask invariant.

Independent exact truncated recurrence for even n=100..20000, k=1..32
(318,432 triples each):
- PC(n-1) of E and R and their mixed PC all pass.
- T LC, T PC(n-1), mixed LC(F,T), and mixed PC(2n-1)(F,T) all pass.
- **Mixed PC(n-1)(F,T) is false**: first witness in the scanned ordering is
  n=14736, k=26, and 26,063 negative triples total. This refutes only
  that stronger auxiliary invariant, not the source LC conjecture or
  the ordinary mixed LC route in #65.
- No assertion beyond the scanned ranges. In particular this is not a
  kernel-certified source counterexample.

The first-fill pair is therefore currently a better candidate for the
strong PC(n-1) induction than the fully filled pair. Its positive remainder
has the smaller-scale structure (H), which is absent from the original
signed residual induction. Neither the general mixed bound nor the odd
geometric step has been proved.

Strong interleaving synchronization cannot simply replace mixed PC:
in a separate full lower-half scan at n=20..256, E_(k-1) R_(k+1)
<= E_k R_k fails at 23,138 of 50,107 triples, first n=20,k=7;
the opposite inequality R_(k-1) E_(k+1)<=E_k R_k passes all 50,107.
Thus any generic synchronization argument must allow the one-sided
ratio discrepancy.

### Reproduction: truncated exact scan

```python
N,K=20000,32
rows=[[1]+[0]*(K+1)]
counts,fail={},{}
def test(s,b,n,k):
    counts[s]=counts.get(s,0)+1
    if not b:
        if s not in fail:
            fail[s]=[0,n,k]
            print('FIRST',s,n,k,flush=True)
        fail[s][0]+=1
for t in range(1,N//2+1):
    n=2*t; L=2*(t&-t); p=rows[-1]; h=rows[t//2]; bs=[1]
    for k in range(1,K+2):
        bs.append(bs[-1]*(n-k+1)//k if k<=n else 0)
    G=[sum(p[k-2*i] for i in range(min(L,k//2+1)))
       for k in range(K+2)]
    S=[sum(bs[k-2*i]*h[i] for i in range(k//2+1))
       for k in range(K+2)]
    F=[G[k]+(sum(p[k-1-2*i] for i in range(min(L-1,(k-1)//2+1))) if k else 0)
       for k in range(K+2)]
    E=[G[k]+2*(sum(p[k-1-4*i] for i in range(min(L//2,(k-1)//4+1))) if k else 0)
       for k in range(K+2)]
    P=[a+b for a,b in zip(G,S)]; rows.append(P)
    T=[a-b for a,b in zip(P,F)]; R=[a-b for a,b in zip(P,E)]
    if n<100: continue
    for k in range(1,K+1):
        a,b,c=R[k-1:k+2]; A,B,C=T[k-1:k+2]
        d,e,f=F[k-1:k+2]; j,l,r=E[k-1:k+2]
        test('E_PC',(n-1)*(l*l-j*r)>=(l-j)*(r-l),n,k)
        test('R_PC',(n-1)*(b*b-a*c)>=(b-a)*(c-b),n,k)
        test('T_LC',A*C<=B*B,n,k)
        test('T_PC',(n-1)*(B*B-A*C)>=(B-A)*(C-B),n,k)
        test('T_mix',d*C+A*f<=2*e*B,n,k)
        test('T_mix_PC',(n-1)*(2*e*B-d*C-A*f)>=(e-d)*(C-B)+(B-A)*(f-e),n,k)
        test('T_mix_PC2',(2*n-1)*(2*e*B-d*C-A*f)>=(e-d)*(C-B)+(B-A)*(f-e),n,k)
        test('R_mix',j*c+a*r<=2*l*b,n,k)
        test('R_mix_PC',(n-1)*(2*l*b-j*c-a*r)>=(l-j)*(c-b)+(b-a)*(r-l),n,k)
print(N,K,counts,fail)
# 20000 32; all counts 318432; {'T_mix_PC': [26063,14736,26]}
```

### Reproduction: exact full lower-half scan

```python
N=384
rows=[[1]]; rems=[[1]]; vs=[[1]]; failures={}; counts={}
def check(name,ok,n,k):
    counts[name]=counts.get(name,0)+1
    if not ok:
        if name not in failures: failures[name]=[0,n,k]
        failures[name][0]+=1
for t in range(1,N//2+1):
    n=2*t; L=2*(t&-t); prev=rows[-1]; half=rows[t//2]
    mass=L*sum(prev)+(1<<n)*sum(half); w=(mass.bit_length()+7)//8
    def pack(r,stride=1):
        return int.from_bytes(b''.join(x.to_bytes(w,'little')+b'\0'*(w*(stride-1)) for x in r),'little')
    def unpack(x,l):
        v=x.to_bytes(l*w,'little')
        return [int.from_bytes(v[i:i+w],'little') for i in range(0,len(v),w)]
    x=1<<(8*w); G=pack(prev)
    for j in range(L.bit_length()-1): G+=G<<(16*w*(1<<j))
    S=pow(1+x,n)*pack(half,2); l=len(prev)+2*(L-1)
    rows.append(unpack(G+S,l))
    H=pack(prev)
    for j in range(L.bit_length()-2): H+=H<<(32*w*(1<<j))
    R=[a-b for a,b in zip(unpack(S,l),unpack(2*x*H,l))]
    assert min(R)>=0
    if t==1: assert R==[1,0,1]
    elif t%2: assert pack(R)==(1+x*x)*pack(rems[-1])
    else:
        q=t//2; L2=2*(q&-q); A=pack(rems[-2])
        for j in range(L2.bit_length()-1): A+=A<<(32*w*(1<<j))
        B=pow(1+x*x,t)*pow(1+x,2*t)*pack(rows[q//2],4)
        assert pack(R)==(1+x*x)**2*A+B
    rems.append(R)
    if t%2: V=vs[-1]
    else:
        q=t//2; L2=2*(q&-q); A=pack(vs[-2])
        for j in range(L2.bit_length()-1): A+=A<<(32*w*(1<<j))
        B=pow(1+x,2*t)*pack(rows[q//2],4)
        V=unpack(A+B,l-2*t)
    assert pack(R)==pow(1+x*x,t)*pack(V)
    vs.append(V)
    if n<20: continue
    for k in range(1,len(V)//2+1):
        a,b,c=V[k-1:k+2]
        check('V_LC',a*c<=b*b,n,k)
        check('V_PC',(n-1)*(b*b-a*c)>=(b-a)*(c-b),n,k)
    E=unpack(G+2*x*H,l)
    F=unpack(G+((G-(pack(prev)<<(16*w*(L-1))))<<(8*w)),l)
    T=[a-b for a,b in zip(rows[-1],F)]
    for k in range(1,l//2+1):
        a,b,c=R[k-1:k+2]; A,B,C=T[k-1:k+2]; d,e,f=F[k-1:k+2]
        j,z,r=E[k-1:k+2]
        check('E_LC',j*r<=z*z,n,k)
        check('E_PC',(n-1)*(z*z-j*r)>=(z-j)*(r-z),n,k)
        check('E_mix_PC',(n-1)*(2*z*b-j*c-a*r)>=(z-j)*(c-b)+(b-a)*(r-z),n,k)
        check('E_mix',j*c+a*r<=2*z*b,n,k)
        check('R_LC',a*c<=b*b,n,k)
        check('R_PC',(n-1)*(b*b-a*c)>=(b-a)*(c-b),n,k)
        check('T_LC',A*C<=B*B,n,k)
        check('T_PC',(n-1)*(B*B-A*C)>=(B-A)*(C-B),n,k)
        check('T_mix',d*C+A*f<=2*e*B,n,k)
        check('T_mix_PC',(n-1)*(2*e*B-d*C-A*f)>=(e-d)*(C-B)+(B-A)*(f-e),n,k)
print(N,counts,failures)
# V:107880 each; other counts:126363 each; V_LC and V_PC each 4 failures.
```

## Validation and next step

No local Lean, Lake, elan, or gh binary is available. Direct git ls-remote
fails DNS. The research board claim and source commits were made via the
GitHub connector. The exact arithmetic scripts ran in the local Python
runtime, not Lean. The candidate Lean modules require Research CI and review.
Do not merge or close the root issue based on this note.

Next: prove the mixed PC of the first-fill pair using the explicit positive
factorization of R and the actual E/R relative slopes; then the remaining
odd-index geometric step and all-scale curvature. The doubled-scale
hierarchy may support an accumulated-mask invariant; bare quotient LC alone
is insufficient. The narrower ordinary mixed LC of the full-fill pair
remains open and is not refuted by the new PC counterexample.
