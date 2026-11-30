# Positive three-term uniform quotient and paired recurrence

Root issue #1. Related residual induction #27, #34, #35. This is an independent structural route and an unverified Lean candidate, not a terminal theorem.

## Exact algebra

Put (P_m=\mathrm{numB}(2m)), (J_m=\mathrm{jump}(m)), (U=1+X+X^2=\mathrm{uniform}(3)).
The existing recurrence is
```
P_m = J_(m-1)*P_(m-1) + (1+X)^(2m)*P_(floor(m/2))(X^2).
```
For m=1, P_1=2U. For m>=2, if P_(m-1)=U Q_(m-1) and P_(floor(m/2))=U Q_(floor(m/2)), the identity
```
(1+X)*U(X^2) = U(X)*(1+X^3)
```
gives the exact positive quotient recurrence
```
Q_1=2
Q_m=J_(m-1)*Q_(m-1)+(1+X)^(2m-1)*(1+X^3)*Q_(floor(m/2))(X^2).
```
All factors and summands are coefficientwise nonnegative. The quotient has contiguous strictly positive support: for m>=2 the kernel (1+X)^(2m-1)*(1+X^3) has a strictly positive coefficient at every integer index 0..2m+2, since the two shifted binomial intervals overlap. The stretched previous quotient has positive coefficients at every even index through twice its degree. Their convolution is positive across the full support required by center_double, including both endpoints. Beyond that support a positive quotient coefficient would, by multiplying with the X^2 term of U, contradict the already proved source support. Ordinary uniform convolution then transfers LC of Q_m to LC of P_m. The source cases m=3 and m=4 are separately finite certificates (odd source n reduces to even). Thus the sufficient infinite hypothesis is exactly LC of Q_m for every m>=5. Note that LC of Q_m is not proved merely by nonnegativity.

The n=4r+2 two-step recurrence uses the same half-source for both adjacent smoothing terms, since numB(2r+1)=numB(2r), and jump(2r)=1+X^2. Write S=(1+X)^(4r-1)*numB(2r)(X^2). Then the signed-corrected residual R satisfies
```
R_(4r+2) =
  J_(2r)*(J_(2r-1)*R_(4r-2)+signedCorrection(2r-1))
  + signedCorrection(2r) + 2*U*S.
```
The factor 2U arises from (1+X^2)+(1+X)^2=2U. Under half-source PC(2r-1), existing refinement closure yields PC(4r-2) for S; uniform closure costs one, so 2U*S has PC(4r-1), stronger than target PC(4r). The old two-jump geometric term and its mixed contribution still need universal control.

## Exact mass-weighted defect

For D(p,a,b,c)=p(b^2-ac)-(b-a)(c-b) and triples of geometric and smoothing coefficients (a,b,c), (A,B,C), direct expansion gives
```
b B D(p,a+A,b+B,c+C)
 = (b+B)(B D(p,a,b,c)+b D(p,A,B,C))
   -(p-1)(a B-A b)(C b-c B).
```
This avoids the squared weighted-denominator bound in PR #30, and is an exact criterion for total PC on positive middle coefficients. With W denoting the last product, the stronger one-sided sufficient bound W<=B^2 D_F, together with D_G>=0, implies the mixed defect is nonnegative (expand the separate mixed defect). The weaker bound W<=(b+B)B D_F suffices for the sum even if mixed PC itself is not needed, assuming D_G>=0. These are algebraic reductions, not established inequalities for all parameters.

## Exact computation

Independent Python carry-free recurrence runs through n=256 found:
- All 50,218 lower-half quotient positions (including zero and center, even n=10..256) have positive coefficients, monotonicity, LC and PC at p=n-3. The stronger quotient fails at n=6,k=3 (32,32,36) and n=8,k=9 (876,876,920), at these actual coefficient indices; the two source cases are handled separately by the finite certificates.
- At 21,591 lower-half paired-residual positions for n=102,106,...,254, both individual PC and their mixed PC at p=n-2 are nonnegative, as is the one-sided squared-ratio budget from PR #30.
- At 44,167 lower-half original residual positions for even n=100..256, W<=B^2 D_F held in every case. The analogous W<=b^2 D_G failed 305 times, and the mass-weighted smoothing-only bound W<=(b+B)b D_G failed 270 times. Thus the geometric-side budget is empirically the appropriate direction.
- Merely using PC and the full universal allowed ratio envelope is insufficient: the corresponding worst-case ratio bounds fail extensively. The actual coupling of the two source summands is essential.

Reproduction (standard Python arbitrary-precision integers; no floating point arithmetic). The quotient check includes k=0, and the residual check uses the exact lower-half coefficients; the last entry is duplicated by odd symmetry.

```python
rows = [[1]]
quot_count = pair_count = slope_count = 0
prevS = None
bad_smoothing = bad_smoothing_mass = 0
for m in range(1, 129):
    n = 2*m
    L = 2*(m & -m)
    prev, half = rows[-1], rows[m//2]
    mass = L*sum(prev) + (1<<n)*sum(half)
    w = (mass.bit_length()+7)//8
    def pack(row, stride=1):
        return int.from_bytes(b''.join(x.to_bytes(w,'little') +
            b'\x00'*(w*(stride-1)) for x in row), 'little')
    def unpack(x, length):
        z = x.to_bytes(length*w,'little')
        return [int.from_bytes(z[i:i+w],'little')
                for i in range(0,len(z),w)]
    G = pack(prev)
    for j in range(L.bit_length()-1):
        G += G << (16*w*(1<<j))
    S = pow(1+(1<<(8*w)),n)*pack(half,2)
    length = len(prev)+2*(L-1)
    row = unpack(G+S,length)
    rows.append(row)
    mid = length//2
    q = []
    for i,x in enumerate(row):
        q.append(x-(q[-1] if i else 0)-(q[-2] if i>=2 else 0))
    assert q[-2:]==[0,0]
    q = q[:-2]
    if n>=10:
        for k in range(len(q)//2+1):
            a,b,c = q[k-1] if k else 0,q[k],q[k+1]
            p = n-3
            assert 0<b and a<=b and a*c<=b*b
            assert p*(b*b-a*c)>=(b-a)*(c-b)
            quot_count += 1
    def residual(arr):
        s = [0]
        for x in arr[:mid]:
            s.append(x-s[-1])
        return s+[s[-1]]
    def D(p,a,b,c):
        return p*(b*b-a*c)-(b-a)*(c-b)
    if n>=100:
        F,H = residual(unpack(G,length)),residual(unpack(S,length))
        p=n-2
        for k in range(mid):
            a,b,c=F[k:k+3]; A,B,C=H[k:k+3]
            W=(p-1)*(a*B-A*b)*(C*b-c*B)
            d,e=D(p,a,b,c),D(p,A,B,C)
            assert W<=B*B*d
            bad_smoothing += W>b*b*e
            bad_smoothing_mass += W>(b+B)*b*e
            slope_count+=1
        if n%4==2:
            old=pack(prevS)
            old+=old<<(16*w)
            F,H=residual(unpack(G-old,length)),residual(unpack(S+old,length))
            for k in range(mid):
                a,b,c=F[k:k+3]; A,B,C=H[k:k+3]
                d,e=D(p,a,b,c),D(p,A,B,C)
                u,v=b+(p-1)*a,B+(p-1)*A
                K=p*p*(p-1)*(a*B-A*b)**2
                assert d>=0 and e>=0 and v*v*d>=K
                pair_count+=1
    if n%4==0:
        prevS=unpack(S,length)
print(quot_count,pair_count,slope_count,bad_smoothing,bad_smoothing_mass)
# 50218 21591 44167 305 270
```

The individual scan runs produced those counts; the consolidated code above combines them and is included for reproduction. The quotient and residual finite scans are not Lean certificates. The proposed Lean module contains only algebraic and conditional reductions, with explicit hypotheses for the open infinite step.

## Verification / next

This runtime has no Lean, Lake, elan or gh, and `git ls-remote https://github.com/porarrirr/bbfm7-research.git HEAD` fails DNS. The board protocol was reproduced through the GitHub connector. Maintenance PR #39 has now merged, moving the registry import to BBFM.Binary.Results, so the new branch starts from the repaired main. Mandatory local research check could not run; wait for actual Research CI and inspect the contribution errors before accepting any theorem. Do not close the root issue. Next prove LC of Q_m directly from its positive recurrence, or prove the actual geometric-side slope-discrepancy bound and two-jump PC; neither is established universally.


## Extended exact scan (GMP)

A separate carry-free implementation in C reached the following checkpoint, before the 40-second command timeout on a requested upper limit of 1536:

```
n=1024 source_lower=1053947 quotient=1053930 quotient_bad=0,0,0
n=1152 source_lower=1392347 quotient=1392330 quotient_bad=0,0,0
n=1280 source_lower=1759547 quotient=1759530 quotient_bad=0,0,0
```

All source triples with positive indices on the lower half for even n=6..1280 passed. Quotient triples for even n=10..1280, including index zero and the center, passed LC, PC(n-3), positivity and lower monotonicity. The scan does not certify an infinite statement or itself constitute a Lean proof; no coverage after n=1280 is claimed. The source recurrence and symmetry justify the lower-half scan. The independent quotient factorization explains the quotient's symmetry.

Reproduce with `cc -O3 scan.c -lgmp -o scan && ./scan 1280` (GMP development headers required):

```c
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>
typedef struct { size_t len,w; unsigned char *a; mpz_t mass; } Row;
static void pack(mpz_t out, Row *p, size_t w, size_t stride) {
  assert(w>=p->w); size_t z=((p->len-1)*stride+1)*w;
  unsigned char *a=calloc(z,1); assert(a);
  for(size_t i=0;i<p->len;i++) memcpy(a+i*stride*w,p->a+i*p->w,p->w);
  mpz_import(out,z,-1,1,0,0,a); free(a);
}
static void load(mpz_t z,Row *p,size_t i) {
  assert(i<p->len); mpz_import(z,p->w,-1,1,0,0,p->a+i*p->w);
}
static void release(Row *p) {
  if(p->a){ free(p->a); p->a=NULL; mpz_clear(p->mass); }
}
int main(int argc,char **argv){
 unsigned limit=argc>1?atoi(argv[1]):1280,maxm=limit/2;
 Row *rows=calloc(maxm+1,sizeof(Row)); assert(rows);
 rows[0].len=rows[0].w=1; rows[0].a=malloc(1); rows[0].a[0]=1;
 mpz_init_set_ui(rows[0].mass,1);
 mpz_t G,S,H,P,B,Z,tmp,a,b,c,A,F,C,def,u,v;
 mpz_inits(G,S,H,P,B,Z,tmp,a,b,c,A,F,C,def,u,v,NULL);
 unsigned long source=0,quot=0,pc_bad=0,lc_bad=0,mono_bad=0;
 for(unsigned m=1;m<=maxm;m++){
  unsigned n=2*m,L=2*(m&(-m));
  Row *prev=&rows[m-1],*half=&rows[m/2],*r=&rows[m];
  assert(prev->a&&half->a); mpz_init(r->mass);
  mpz_mul_ui(r->mass,prev->mass,L);
  mpz_mul_2exp(tmp,half->mass,n); mpz_add(r->mass,r->mass,tmp);
  r->w=(mpz_sizeinbase(r->mass,2)+7)/8;
  size_t len1=prev->len+2*(L-1),len2=2*half->len-1+n;
  assert(len1==len2); r->len=len1;
  size_t bytes=r->len*r->w,cnt=0;
  r->a=calloc(bytes,1); assert(r->a);
  pack(G,prev,r->w,1);
  for(unsigned q=1;q<L;q*=2){
   mpz_mul_2exp(tmp,G,16*r->w*q); mpz_add(G,G,tmp);
  }
  pack(H,half,r->w,2); mpz_set_ui(B,1); mpz_setbit(B,8*r->w);
  mpz_pow_ui(P,B,n); mpz_mul(S,P,H); mpz_add(Z,G,S);
  assert(mpz_sizeinbase(Z,2)<=8*bytes);
  mpz_export(r->a,&cnt,-1,1,0,0,Z); assert(cnt<=bytes);
  size_t mid=r->len/2; assert(r->len%2==1);
  for(size_t k=0;k<mid;k++)
   assert(!memcmp(r->a+k*r->w,r->a+(r->len-1-k)*r->w,r->w));
  if(n>=6){
   mpz_set_ui(a,0); load(b,r,0);
   for(size_t k=0;k<=mid;k++){
    load(c,r,k+1); mpz_mul(def,b,b); mpz_submul(def,a,c);
    if(k){
     source++;
     if(mpz_sgn(def)<0){
      gmp_printf("SOURCE COUNTEREXAMPLE n=%u k=%zu %Zd %Zd %Zd\n",n,k,a,b,c);
      return 1;
     }
    }
    mpz_swap(a,b); mpz_swap(b,c);
   }
  }
  if(n>=10){
   mpz_set_ui(A,0); load(F,r,0);
   for(size_t k=0;k<mid;k++){
    load(C,r,k+1); mpz_sub(C,C,F); mpz_sub(C,C,A);
    assert(mpz_sgn(F)>0);
    if(mpz_cmp(A,F)>0){
     if(!mono_bad) printf("FIRST Q MONO FAIL n=%u k=%zu\n",n,k);
     mono_bad++;
    }
    mpz_mul(def,F,F); mpz_submul(def,A,C);
    if(mpz_sgn(def)<0){
     if(!lc_bad) gmp_printf("FIRST Q LC FAIL n=%u k=%zu %Zd %Zd %Zd\n",n,k,A,F,C);
     lc_bad++;
    }
    mpz_mul_ui(def,def,n-3); mpz_sub(u,F,A); mpz_sub(v,C,F);
    mpz_submul(def,u,v);
    if(mpz_sgn(def)<0){
     if(!pc_bad) gmp_printf("FIRST Q PC FAIL n=%u k=%zu %Zd %Zd %Zd\n",n,k,A,F,C);
     pc_bad++;
    }
    mpz_swap(A,F); mpz_swap(F,C); quot++;
   }
  }
  if(n%128==0||m==maxm){
   printf("n=%u source_lower=%lu quotient=%lu quotient_bad=%lu,%lu,%lu\n",
    n,source,quot,lc_bad,pc_bad,mono_bad); fflush(stdout);
  }
  if(m-1>maxm/2) release(prev);
  if((m&1)&&m/2<m-1) release(half);
 }
 for(unsigned j=0;j<=maxm;j++) release(&rows[j]);
 free(rows); mpz_clears(G,S,H,P,B,Z,tmp,a,b,c,A,F,C,def,u,v,NULL);
 return 0;
}
```

First research CI run 46398250369 reached the contribution module and reported Lean 4.34 lint/deprecation diagnostics and the antidiagonal namespace error. Corrected them in c2f70c7d99765720ee7b063f7b24250d9cbfdf80; another full Research verification is required.
