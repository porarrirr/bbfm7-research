# Filled ordinary-uniform jump

Related: #1, #65, #34, #35, #51. This is a conditional route, not the terminal theorem. The new Lean file is a candidate pending CI.

Write P_m = numB(2m), L = jumpLength(m) = 2^(v₂(m+1)+1), J_m = Σ_{j=0}^{L-1} X^(2j), S_m = (1+X)^(2m+2) numB(m+1)(X²). The source recurrence is P_(m+1) = J_m P_m + S_m. Put U_d = 1+X+...+X^(d-1).

Define F_m = U_(2L-1) P_m, T_m = P_(m+1)-F_m. F_m is ordinary-uniform convolution of P_m, so the existing LC closure theorem establishes its LC from that of P_m, without a second residual or a sparse-jump LC assumption. Both F and T have the same symmetry center as P_(m+1). The conditional Lean reduction only needs the finite base and LC(T_m) plus MixedLC(F_m,T_m) for m≥49, where MixedLC is the cross inequality on every triple. These are still open.

## Exact nonnegative first fill

Set H_j=J_j/(1+X²). The exact formulas are H_(2r)=1, H_(2r+1)=J_r(X²). By BlockMonotonicity, blockAdvance(j)−2X H_j numB(j)(X²) is zero for even j, and for odd j=2r is (1+X)²(1+X²)^(2r+2) numB(r+1)(X⁴), coefficientwise nonnegative.

Let B_j=sourceBlock(t,j) and C_j=tailFactor(t,j+1)(1+X)^(2j)H_j numB(j)(X²), j<t. Then (1+X²)C_j=B_j. The block increment is B_(j+1)−B_j−2X C_j≥0 coefficientwise. Sum this for j<t and use sourceBlock_prefix, cancellation by the nonzero 1+X², and tailFactor_step to get Σ C_j=H_(t−1)P_(t−1). Since B_0≥0, the first remainder R_m=S_m−2X H_m P_m is nonnegative, and P_(m+1)=(1+X)² H_m P_m+R_m. This is the first-fill portion of the Lean candidate.

## Hand proof: all gaps can be filled with nonnegative remainder for m≥24

This additional argument is mathematical, not yet formalized. Put N=2m, c=center(N)=m+2center(m), and P=P_m. For even L let A_L=Σ_{j=0}^{L−2} (−1)^j X^(2j). Then 2H_m−U_(L−1)(X²)=A_L and (1+X²)A_L=1+X^(2(L−1)). Thus T_m=R_m+X A_L P.

Modulo 1+X², the recurrence for P gives P≡(1+X)^(2m)numB(m)(X²)≡2^m amplitude(m)X^m (since X²≡−1). With α=(−1)^center(m) 2^m amplitude(m), this is αX^c. Hence P=(1+X²)V+αX^c for a polynomial V over ℤ. The known amplitude bound gives |α|≤2^N.

The exact source degree bound and reflection imply deg V≤2c−2 and V is symmetric about c−1: reflect the displayed identity in degree 2c, use reflection of 1+X² in degree 2, and cancel that factor. Below c the coefficient equation is v_k=p_k−v_(k−2) with negative indices zero. Induction using source unimodality shows 0≤v_k≤p_k and v_k≥p_k−p_(k−2). Reflection now gives nonnegativity everywhere. The established central slope bound (strong_even m, m≥24) gives v_i≥3^N for c−(N+2)≤i≤c−1 (the indices here are positive by center_window).

Now A_L P=V+X^(2(L−1))V+αX^c A_L, symmetric about c+L−2. On the lower half the signed correction can be nonzero only for c≤k≤c+L−2. For such k, v_k=v_(2c−2−k)≥3^N, since c−L≤2c−2−k≤c−2 and L≤N+2. This dominates |α|≤2^N; outside this window the correction vanishes. All coefficients of A_L P are therefore nonnegative. This proves T_m≥0 mathematically for m≥24. It does not establish LC(T_m) or the cross inequality.

## Exact screening

Carry-free Python integer packing, no floating point. Source recurrence is the literal even recurrence. For even n=18..256, all 50,260 lower-half triples (including k=0) passed positivity and monotonicity of T, PC(T,p=n−1), mixed PC(F,T), and the three one-sided/mass-weighted budgets below. These observations are not Lean certificates.

```python
rows=[[1]]; N=256; counts=[0]*7; tested=0
for m in range(1,N//2+1):
 n=2*m; L=2*(m&-m); prev=rows[-1]; half=rows[m//2]
 mass=L*sum(prev)+(1<<n)*sum(half); w=(mass.bit_length()+7)//8
 def pack(r,stride=1):
  return int.from_bytes(b''.join(x.to_bytes(w,'little')+b'\0'*(w*(stride-1)) for x in r),'little')
 def unpack(x,l):
  v=x.to_bytes(l*w,'little')
  return [int.from_bytes(v[i:i+w],'little') for i in range(0,len(v),w)]
 G=pack(prev)
 for j in range(L.bit_length()-1): G+=G<<(16*w*(1<<j))
 S=pow(1+(1<<(8*w)),n)*pack(half,2); l=len(prev)+2*(L-1)
 rows.append(unpack(G+S,l))
 if n<18: continue
 K=(G-(pack(prev)<<(16*w*(L-1))))<<(8*w)
 F=unpack(G+K,l); H=unpack(S,l); K=unpack(K,l)
 T=[s-k for s,k in zip(H,K)]; p=n-1
 for k in range(l//2+1):
  a,b,c=F[k-1] if k else 0,F[k],F[k+1]
  A,B,C=T[k-1] if k else 0,T[k],T[k+1]
  d=p*(b*b-a*c)-(b-a)*(c-b); D=p*(B*B-A*C)-(B-A)*(C-B)
  cross=p*(2*b*B-a*C-A*c)-(b-a)*(C-B)-(B-A)*(c-b)
  W=(p-1)*(a*B-A*b)*(C*b-c*B)
  tests=[B>0,A<=B,D>=0,cross>=0,W<=B*B*d,W<=(b+B)*B*d,W<=b*b*D]
  tested+=1
  for i,t in enumerate(tests):
   if not t: counts[i]+=1
print(tested,counts)
# 50260 [0,0,0,0,0,0,0]
```

Separate extension of the exact source/positive-U3-quotient scan from #51 using the C/GMP program in its research note, run with limit 2048:

```
n=1664 source_lower=3082331 quotient=3082314 quotient_bad=0,0,0
n=1792 source_lower=3596987 quotient=3596970 quotient_bad=0,0,0
n=1920 source_lower=4148379 quotient=4148362 quotient_bad=0,0,0
n=2048 source_lower=4730363 quotient=4730346 quotient_bad=0,0,0
wall=141.59 rss=589760
```

All even source n=6..2048 lower-half k≥1 passed exact LC; quotient n=10..2048 lower-half k≥0 passed positivity, monotonicity, LC and PC(n−3). No counterexample. This does not certify the infinite statement.

## Next

Formalize the parity residual positivity and prove the remaining LC(T) and cross condition. The local runtime has no Lean/Lake/gh and direct GitHub DNS is unavailable; use repository research CI, not an unverified claim of compilation. Do not merge until the contribution is audited on a current base.
