# GMP exact screening of the residual induction obligations

Issue #27; conditional induction in PR #30. This is computational evidence, **not a Lean certificate or proof of the infinite conjecture**.

## Method and scope

Write (P_m=\mathrm{numB}(2m)), with the initial polynomial (P_0=1). The checked source recurrence is
`P_m = G + S`, where `G = P_(m-1) * (1 + X^2 + ... + X^(2*(L-1)))`, `L = 2*lowbit(m)`, and `S = (1+X)^(2*m) * P_(floor(m/2))(X^2)`.
For each step the exact total mass is `L*mass_prev + 2^(2*m)*mass_half`. Store each coefficient in a byte slot of width w with radix 2^(8*w) strictly greater than that mass. All coefficients of both summands and their sum are nonnegative and bounded by this mass. Integer multiplication therefore exactly implements polynomial convolution without carries between slots. The program asserts the expected degrees and symmetry.

For even n>=6, test ordinary LC for all k=1..center. Symmetry accounts for the other half and the zero tail is trivial. For n>=18, test source PC at p=n-1, both source summands and their mixed defect, including k=0. For residual summands, coefficients below the central correction are obtained by division by 1+X, via r[k]=a[k]-r[k-1]. Odd symmetry gives the two central coefficients equal. Test their individual PC and the mixed defect at p=n-2 for k=0..center-1. This uses the residual-summand identification and symmetry in PR #30, not an independently kernel-verified reduction.

## Result

```text
n=128 lower_LC=10715 source_PC=10676 residual_triples=10620 bad=0,0,0,0,0,0,0
n=256 lower_LC=50235 source_PC=50260 residual_triples=50140 bad=0,0,0,0,0,0,0
n=384 lower_LC=126491 source_PC=126580 residual_triples=126396 bad=0,0,0,0,0,0,0
n=512 lower_LC=231803 source_PC=231956 residual_triples=231708 bad=0,0,0,0,0,0,0
n=640 lower_LC=389979 source_PC=390196 residual_triples=389884 bad=0,0,0,0,0,0,0
n=768 lower_LC=576955 source_PC=577236 residual_triples=576860 bad=0,0,0,0,0,0,0
n=896 lower_LC=800667 source_PC=801012 residual_triples=800572 bad=0,0,0,0,0,0,0
n=1024 lower_LC=1053947 source_PC=1054356 residual_triples=1053852 bad=0,0,0,0,0,0,0
wall=21.26 sec maxrss=75148 KiB
```

Bad counters respectively mean ordinary LC, source PC, G PC, S PC, source mixed PC, residual G PC, residual mixed PC. Residual S PC is separately asserted. No violations. The original LC scan covers 2,107,384 internal coefficient positions for even n=6..1024 after reflecting the lower half and counting the center only once; odd n reduces to the preceding even n. In particular the large dyadic jump at 1024 does not violate these tested conditions.

## Reproduction

Copy the following C source to /tmp/bbfm_gmp_scan.c, install GMP development headers, then run:

```sh
gcc -O3 -Wall -Wextra /tmp/bbfm_gmp_scan.c -lgmp -o /tmp/bbfm_gmp_scan
/usr/bin/time -f 'wall=%e sec maxrss=%M KiB' /tmp/bbfm_gmp_scan 1024
```

```c
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <assert.h>

typedef struct { size_t len,w; unsigned char *a; mpz_t mass; } Row;
static void pack(mpz_t out, Row *p, size_t w, size_t stride) {
  assert(w>=p->w);
  size_t z=((p->len-1)*stride+1)*w;
  unsigned char *a=calloc(z,1); assert(a);
  for(size_t i=0;i<p->len;i++) memcpy(a+i*stride*w,p->a+i*p->w,p->w);
  mpz_import(out,z,-1,1,0,0,a); free(a);
}
static void export_row(unsigned char *a,size_t len,size_t w,mpz_t v) {
  size_t cnt=0; assert(mpz_sizeinbase(v,2)<=len*w*8);
  mpz_export(a,&cnt,-1,1,0,0,v); assert(cnt<=len*w);
}
static void load(mpz_t z,unsigned char *a,size_t w,size_t i) { mpz_import(z,w,-1,1,0,0,a+i*w); }
static void release(Row *p) {if(p->a){free(p->a);p->a=NULL;mpz_clear(p->mass);}}
static void local_defect(mpz_t z,mpz_t a,mpz_t b,mpz_t c,unsigned long p,mpz_t u,mpz_t v,mpz_t w) {
  mpz_mul(z,b,b);mpz_submul(z,a,c);mpz_mul_ui(z,z,p);
  mpz_sub(u,b,a);mpz_sub(v,c,b);mpz_mul(w,u,v);mpz_sub(z,z,w);
}
static void mixed_defect(mpz_t z,mpz_t a,mpz_t b,mpz_t c,mpz_t A,mpz_t B,mpz_t C,unsigned long p,mpz_t u,mpz_t v,mpz_t w) {
  mpz_mul(z,b,B);mpz_mul_ui(z,z,2);mpz_submul(z,a,C);mpz_submul(z,A,c);mpz_mul_ui(z,z,p);
  mpz_sub(u,b,a);mpz_sub(v,C,B);mpz_mul(w,u,v);mpz_sub(z,z,w);
  mpz_sub(u,B,A);mpz_sub(v,c,b);mpz_mul(w,u,v);mpz_sub(z,z,w);
}
static unsigned long bad[7];
static void check(mpz_t z,int tag,unsigned n,size_t k) {
  if(mpz_sgn(z)<0){ if(!bad[tag]) {printf("FIRST FAIL tag=%d n=%u k=%zu\n",tag,n,k);fflush(stdout);} bad[tag]++; }
}
int main(int argc,char **argv) {
  unsigned limit=argc>1?atoi(argv[1]):2048, maxm=limit/2;
  Row *rows=calloc(maxm+1,sizeof(Row)); assert(rows);
  rows[0].len=rows[0].w=1; rows[0].a=malloc(1); rows[0].a[0]=1; mpz_init_set_ui(rows[0].mass,1);
  mpz_t G,S,H,P,B,Z,tmp; mpz_inits(G,S,H,P,B,Z,tmp,NULL);
  mpz_t a,b,c,A,F,C,u,v,w,d;mpz_inits(a,b,c,A,F,C,u,v,w,d,NULL);
  unsigned long lc_count=0,src_count=0,res_count=0;
  for(unsigned m=1;m<=maxm;m++) {
    unsigned n=2*m,L=2*(m&(-m)); Row *prev=&rows[m-1],*half=&rows[m/2],*r=&rows[m];
    assert(prev->a && half->a); mpz_init(r->mass);
    mpz_mul_ui(r->mass,prev->mass,L); mpz_mul_2exp(tmp,half->mass,n);mpz_add(r->mass,r->mass,tmp);
    r->w=(mpz_sizeinbase(r->mass,2)+7)/8;
    size_t len1=prev->len+2*(L-1),len2=2*half->len-1+n;assert(len1==len2);r->len=len1;
    size_t bytes=r->len*r->w; r->a=calloc(bytes,1); assert(r->a);
    pack(G,prev,r->w,1);
    for(unsigned q=1;q<L;q*=2){mpz_mul_2exp(tmp,G,16*r->w*q);mpz_add(G,G,tmp);}
    pack(H,half,r->w,2);mpz_set_ui(B,1);mpz_setbit(B,8*r->w);mpz_pow_ui(P,B,n);mpz_mul(S,P,H);mpz_add(Z,G,S);
    export_row(r->a,r->len,r->w,Z);
    size_t mid=r->len/2; assert(r->len%2==1);
    for(size_t k=0;k<mid;k++)assert(!memcmp(r->a+k*r->w,r->a+(r->len-1-k)*r->w,r->w));
    if(n>=6){
      mpz_set_ui(a,0);load(b,r->a,r->w,0);
      for(size_t k=0;k<=mid;k++){
        load(c,r->a,r->w,k+1);mpz_mul(d,b,b);mpz_submul(d,a,c);
        if(k){check(d,0,n,k);lc_count++;if(mpz_sgn(d)<0){gmp_printf("COUNTEREXAMPLE %u %zu %Zd %Zd %Zd\n",n,k,a,b,c);return 1;}}
        if(n>=18){local_defect(d,a,b,c,n-1,u,v,w);check(d,1,n,k);src_count++;}
        mpz_swap(a,b);mpz_swap(b,c);
      }
    }
    if(n>=18){
      unsigned char *ga=calloc(bytes,1),*sa=calloc(bytes,1);assert(ga&&sa);
      export_row(ga,r->len,r->w,G);export_row(sa,r->len,r->w,S);
      for(size_t k=0;k<mid;k++){assert(!memcmp(ga+k*r->w,ga+(r->len-1-k)*r->w,r->w));assert(!memcmp(sa+k*r->w,sa+(r->len-1-k)*r->w,r->w));}
      mpz_set_ui(a,0);mpz_set_ui(A,0);load(b,ga,r->w,0);load(F,sa,r->w,0);
      for(size_t k=0;k<=mid;k++){
        load(c,ga,r->w,k+1);load(C,sa,r->w,k+1);
        local_defect(d,a,b,c,n-1,u,v,w);check(d,2,n,k);
        local_defect(d,A,F,C,n-1,u,v,w);check(d,3,n,k);
        mixed_defect(d,a,b,c,A,F,C,n-1,u,v,w);check(d,4,n,k);
        mpz_swap(a,b);mpz_swap(b,c);mpz_swap(A,F);mpz_swap(F,C);
      }
      mpz_set_ui(a,0);mpz_set_ui(A,0);load(b,ga,r->w,0);load(F,sa,r->w,0);
      for(size_t k=0;k<mid;k++){
        if(k+1==mid){mpz_set(c,b);mpz_set(C,F);}else{load(c,ga,r->w,k+1);mpz_sub(c,c,b);load(C,sa,r->w,k+1);mpz_sub(C,C,F);}
        local_defect(d,a,b,c,n-2,u,v,w);check(d,5,n,k);
        local_defect(d,A,F,C,n-2,u,v,w);assert(mpz_sgn(d)>=0);
        mixed_defect(d,a,b,c,A,F,C,n-2,u,v,w);check(d,6,n,k);
        mpz_swap(a,b);mpz_swap(b,c);mpz_swap(A,F);mpz_swap(F,C);res_count++;
      }
      free(ga);free(sa);
    }
    if(n%128==0||m==maxm){printf("n=%u lower_LC=%lu source_PC=%lu residual_triples=%lu bad=",n,lc_count,src_count,res_count);for(int j=0;j<7;j++)printf("%s%lu",j?",":"",bad[j]);printf("\n");fflush(stdout);}
    if(m-1>maxm/2)release(prev);
    if((m&1)&&m/2<m-1)release(half);
  }
  for(unsigned j=0;j<=maxm;j++)release(&rows[j]);
  free(rows);
  mpz_clears(G,S,H,P,B,Z,tmp,a,b,c,A,F,C,u,v,w,d,NULL);
  return 0;
}
```

The two loop comments were removed and the final release/free statement split across lines to avoid a misleading-indentation warning; the tested algorithm is otherwise unchanged.

## Remaining mathematical problem

The finite scan does not establish `ResidualStep` in PR #30. In particular, power concavity of both summands alone is not enough to prove nonnegative mixed power defect. Quantitative bounds relating adjacent ratios of the *actual* recurrence summands are needed. Do not close the root conjecture. Lean and gh are unavailable in this local environment, and baseline CI is blocked independently (#17; repair proposed in #39).
