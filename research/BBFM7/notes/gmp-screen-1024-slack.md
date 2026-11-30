# GMP screening through 1024 and a parameter-slack obstruction

Refs #1, #3, #35, PR #30 and PR #47. Status: exact integer computation and candidate Lean arithmetic lemmas, not a terminal proof.

## Result

The exact recurrence in scripts/scan_bbfm7.py was evaluated using GMP integer multiplication for the smoothing term and a two-step sliding window for the geometric term. The packed digit base exceeds the total smoothing coefficient mass; therefore there can be no carries between digits. The complete numerator was cross-checked against direct nested-loop convolution through n=128.

Completed run through even n=1024 (exit success):
- 2,107,384 source interior LC indices, counting reflections; no failures.
- 1,054,457 source lower-half PC(n-1) triples, including the zero boundary, for n=6..1024.
- 1,053,917 residual R lower-half PC(n-2) triples, n=12..1024.
- 1,053,819 second residual S lower-half PC(n-3) triples, n=20..1024.
- 1,047,879 lower-half triples for the two residual summands F,G, n=100..1024. Both component PC(n-2) defects, their mixed defect, and the stronger geometric-only margin from PR #47 were nonnegative at every checked position.
- Reverse smoothing-only condition had 636 failures through n=400 (not counted above 400 in the final run).

All relevant arrays were checked for positive coefficients, symmetry and lower-half monotonicity. The second residual is obtained by dividing R by 1+X; its alternating sum is zero. These are computational checks only.

## Reproduction

Save outside proof modules as scan.cpp; compile with `g++ -O3 -std=c++17 scan.cpp -lgmpxx -lgmp -o scan`, then run `./scan 1024`. Do not compile with NDEBUG; assertions are the checks. Requires GMP and its C++ headers.

```cpp
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <cstdlib>
#include <algorithm>
#include <cassert>
#include <cstdint>
using Z=mpz_class; using Row=std::vector<Z>;
Z pack(const Row& a, size_t w, size_t step=1) {
    std::vector<uint64_t> data(w*((a.size()-1)*step+1),0);
    for(size_t i=0;i<a.size();++i) {
        assert(a[i]>=0 && mpz_sizeinbase(a[i].get_mpz_t(),2)<=64*w);
        size_t count=0;
        mpz_export(data.data()+i*step*w,&count,-1,sizeof(uint64_t),0,0,a[i].get_mpz_t());
        assert(count<=w);
    }
    Z out; mpz_import(out.get_mpz_t(),data.size(),-1,sizeof(uint64_t),0,0,data.data()); return out;
}
Row unpack(const Z& a,size_t w,size_t len) {
    std::vector<uint64_t> data(w*len,0); size_t count=0;
    assert(mpz_sizeinbase(a.get_mpz_t(),2)<=64*w*len);
    mpz_export(data.data(),&count,-1,sizeof(uint64_t),0,0,a.get_mpz_t());
    Row out(len); for(size_t i=0;i<len;++i) mpz_import(out[i].get_mpz_t(),w,-1,sizeof(uint64_t),0,0,data.data()+i*w);
    assert(out.back()>0);return out;
}
Z sum(const Row& a) { Z s=0;for(const auto& x:a)s+=x;return s; }
Row binomial(unsigned n) {
    Row b(n+1);b[0]=1; for(unsigned j=0;j<n;++j){b[j+1]=b[j]*(n-j);b[j+1]/=j+1;} return b;
}
Row direct(const Row& prev,const Row& half,const Row& bin,size_t jmp) {
    Row out(std::max(prev.size()+2*(jmp-1),2*half.size()-2+bin.size()));
    for(size_t i=0;i<prev.size();++i)for(size_t j=0;j<jmp;++j)out[i+2*j]+=prev[i];
    for(size_t i=0;i<half.size();++i)for(size_t j=0;j<bin.size();++j)out[2*i+j]+=half[i]*bin[j];
    return out;
}
Row residual(const Row& a){
    Row r(a.size()-1); Z amp=0;
    for(size_t i=0;i<a.size();++i) {if(i%2==0)amp+=a[i];else amp-=a[i];}
    size_t c=(a.size()-1)/2; if(c%2)amp=-amp;
    r[0]=a[0]; for(size_t j=1;j<r.size();++j){r[j]=a[j]-r[j-1];if(j==c)r[j]-=amp;}
    assert(r.back()==a.back());return r;
}
Z coeff(const Row& r,long k){return k<0||size_t(k)>=r.size()?Z(0):r[k];}
Z defect(long p,const Z& a,const Z& b,const Z& c){return p*(b*b-a*c)-(b-a)*(c-b);}
void shape(const Row& r){for(size_t k=0;k<r.size();++k){assert(r[k]>0&&r[k]==r[r.size()-1-k]);if(k+1<=(r.size()-1)/2)assert(r[k]<=r[k+1]);}}
void test(const Row& r,unsigned n,long p,unsigned long long& count,const char* tag){
    shape(r);for(size_t k=0;k<=(r.size()-1)/2;++k){
        Z a=coeff(r,k-1L),b=r[k],c=coeff(r,k+1),d=defect(p,a,b,c);
        if(d<0){std::cout<<"FAIL "<<tag<<" n="<<n<<" k="<<k<<" "<<a<<" "<<b<<" "<<c<<std::endl;std::exit(1);}++count;
    }
}
int main(int argc,char** argv){
    unsigned N=argc>1?std::atoi(argv[1]):1024;std::vector<Row> rows(N/2+1);rows[0]={1};
    unsigned long long lc=0,spc=0,rpc=0,sspc=0,mix=0,one=0,oneBad=0,revBad=0;bool first=true;
    for(unsigned m=1;m<=N/2;++m){
        unsigned n=2*m;size_t jump=2*(m&-m);const Row& prev=rows[m-1];const Row& half=rows[m/2];
        Z bound=(sum(half)<<(n-1));size_t w=(mpz_sizeinbase(bound.get_mpz_t(),2)+63)/64;
        size_t len=2*half.size()-2+n+1;assert(len==prev.size()+2*(jump-1));
        Row s=unpack(pack(half,w,2)*pack(binomial(n-1),w),w,len-1);assert(sum(s)==bound);
        Row f(len),a(len);
        for(size_t k=0;k<len;++k){
            f[k]=coeff(prev,k);if(k>=2)f[k]+=f[k-2];if(k>=2*jump)f[k]-=coeff(prev,k-2*jump);
            a[k]=f[k]+coeff(s,k)+coeff(s,k-1L);
        }
        assert(sum(a)==sum(prev)*jump+(bound<<1));if(n<=128)assert(a==direct(prev,half,binomial(n),jump));
        if(n>=6){
            test(a,n,n-1,spc,"source PC");
            for(size_t k=1;k<=(a.size()-1)/2;++k){assert(a[k]*a[k]>=a[k-1]*a[k+1]);lc+=2-(2*k==a.size()-1);}
        }
        if(n>=12){
            Row r=residual(a);test(r,n,n-2,rpc,"R PC");if(n>=20)test(residual(r),n,n-3,sspc,"S PC");
            if(n>=100){
                Row g(r.size());for(size_t k=0;k<r.size();++k)g[k]=r[k]-s[k];shape(g);shape(s);long p=n-2;
                for(size_t k=0;k<=(r.size()-1)/2;++k){
                    Z A=coeff(s,k-1L),B=s[k],C=coeff(s,k+1),a=coeff(g,k-1L),b=g[k],c=coeff(g,k+1);
                    Z df=defect(p,a,b,c),dg=defect(p,A,B,C);assert(df>=0&&dg>=0);
                    Z cross=p*(2*b*B-a*C-A*c)-(b-a)*(C-B)-(B-A)*(c-b);assert(cross>=0);++mix;
                    Z T=a*B-A*b;Z spread=p*p*(p-1)*T*T;Z LG=B+(p-1)*A,LF=b+(p-1)*a;
                    if(n<=400)assert(cross*LF*LG==df*LG*LG+dg*LF*LF-spread);
                    if(df*LG*LG<spread){++oneBad;if(first){std::cout<<"FIRST geometric-only FAIL n="<<n<<" k="<<k<<" F="<<a<<","<<b<<","<<c<<" G="<<A<<","<<B<<","<<C<<std::endl;first=false;}}
                    if(n<=400 && dg*LF*LF<spread)++revBad;++one;
                }
            }
        }
        rows[m]=std::move(a);if(m%2==1 && m/2+1<m)Row().swap(rows[m/2]);
        if(n%128==0||n==N||n==400)std::cout<<"n="<<n<<" LC="<<lc<<" PC="<<spc<<" RPC="<<rpc<<" SPC="<<sspc<<" mixed="<<mix<<" one="<<one<<" badF="<<oneBad<<" badG="<<revBad<<std::endl;
    }
}
```

Final output (timing field omitted):
```
n=400 LC=276536 PC=138565 RPC=138337 SPC=138239 mixed=132299 one=132299 badF=0 badG=636
n=640 LC=779640 PC=390297 RPC=389949 SPC=389851 mixed=383911 one=383911 badF=0 badG=636
n=896 LC=1600888 PC=801113 RPC=800637 SPC=800539 mixed=794599 one=794599 badF=0 badG=636
n=1024 LC=2107384 PC=1054457 RPC=1053917 SPC=1053819 mixed=1047879 one=1047879 badF=0 badG=636
```

## Parameter slack

Write D_p = p(b^2-ac)-(b-a)(c-b), L_p=b+(p-1)a. The identity
`D_p L_q = D_q L_p + (p-q)b(b-a)^2`
follows by expansion. Thus PC(q) on F and the separate bound
`spread L_q <= (p-q)b(b-a)^2 L_G^2`
imply the geometric-only margin from PR #47. The latter is not a consequence of a fixed small parameter slack alone.

The module `Swarm.Contributions.BBFM7GeometricSlack` proposes the exact identity, this implication, and an arithmetic obstruction at the exact scan triple n=100,k=1:
F=(9042,699328,28430756), G=(786,77814,3843144), p=98, q=96.
D_q is positive, the displayed separate bound fails, but the original geometric-only margin holds. The Lean theorem checks arithmetic on constants, not the coefficient identification.

For all 132299 triples at even n=100..400, the following separate conditions were screened:
```
q               D_q<0       slack ratio bound fails
floor(p/2)      15171        1475
ceil(3p/4)       5209        2951
ceil(7p/8)       1537        5925
p-2                 0       60483
```
To reproduce, inside the mixed loop (with n<=400) set q to each candidate and count:
```cpp
Z dq=defect(q,a,b,c), Lq=b+(q-1)*a;
assert(df*Lq==dq*LF+(p-q)*b*(b-a)*(b-a));
bool pcBad=dq<0;
bool ratioBad=spread*Lq>(p-q)*b*(b-a)*(b-a)*LG*LG;
```
This rules out the stated uniform separable sufficient conditions; it is not a counterexample to the original conjecture or mixed inequality.

## Next

Prove the geometric-only margin uniformly, or find a counterexample to that stronger condition. A fixed q-slack shortcut is inadequate. Prove the second residual invariant separately. Local Lean/lake/gh are absent and GitHub direct DNS fails; no local research check was executed. Maintenance PR #39 merged while this attempt was running; branch was advanced to main a40611a3968f053a93bd51d6e6c03085c4e9489f before contributions. Full verification must be obtained on the PR. No protected files changed.
