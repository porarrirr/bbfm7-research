# Lazy carry generation for a closed finite certificate

Refs #1, #166, #294, #296, #377, #378, #387, #389.
Claim 7301751426. Base #294 pinned a46e89add001eeacffbcde9d34d0db3e56dfb054
(Research 46568586167 success). Includes #377 WholewordFinite with
the two known exact-head CI repairs: nested modulus lemma orientation
and the deprecated ite lemma. No protected modifications.

## New source recurrence

Write P_m=numB(2m) and R_0(m)=P_m,
R_(r+1)(m)=(1+X)^(2m) R_r(floor(m/2))(X^2).
Only R_(r+1) at multiples of 2^r can ever be requested by its
parent. Define Q_r(q)=R_(r+1)(2^r q). Let

    F_r(X)= product_(j=0..r) (1+X^(2^j))^(2^(r+1-j)).

Then Q_r(q+1) equals F_r Q_r(q) when q is even. When q is odd,

    Q_r(q+1)=F_r J_(q/2)(X^(2^(r+1))) Q_r(q)
                  + Q_(r+1)((q+1)/2),

where J_i is the protected even jump polynomial. This follows by
induction on r directly from the literal recurrence, using
Q_(r+1)(q)=(1+X)^(2^(r+2)q) Q_r(q)(X^2).
In the odd case q+1=2*((q+1)/2), so the NEW child has exactly
the required smoothing prefix. The root update remains
P_(m+1)=J_m P_m+Q_0(m+1). Evaluating at B=2^p modulo B^N
commutes with every multiplication/addition; the separate radix-one
exact stream checks the coefficient mass.

In particular the number of batched child updates through 2047 is
sum floor(2047/2^r)=4083, with 2036 fixed-factor multiplications
for r>=1, 4017 child jump factors, and 4083 root jump factors.
The earlier reflected algorithm #378 performs 53079 mask/carry
operations. These are different operation types, so the counts are
NOT a runtime speed ratio. The higher-level fixed factors are cached.
No rounded values enter source generation.

## Exact external check

Local C++17 GMP prototype (below) generated the actual modular word.
At m<=256 the independent #294 direct recurrence also agreed on
all 232320 lower-half and two-extra-digit checks, including m=1,2.
All 231803 Turan triples passed (wall 2.15 s including the direct
crosscheck). At m<=512, 1053947 exact products passed, exact root
mass agreed on every row, wall 6.40 s. This is not new external
coverage beyond #160 and is not a Lean timing. Full lazy external
run through 2047 was not performed; the older exact #378 and
linear #389 independently completed that range.

The new LazyCarry module proves candidate batched_step,
update_rep, Stream.step_rep. LazyCarryReplay connects the actual
modular source to the lower-half checker and the fast binary
center. The separate closed accept128 candidate uses ordinary
decide +kernel. No local Lean/Lake/gh; direct git DNS failed;
mandatory local verifier/audit not run. Await exact-head Research
verification. The base contribution is isolated from the larger
full-range attempt; all base files added relative to main.

## Reproduction

```cpp
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <chrono>
#include <cassert>
#include <algorithm>
#include <cstdlib>
using Z=mpz_class;
static unsigned v2(unsigned x){assert(x);return __builtin_ctz(x);}
static unsigned center(unsigned m){unsigned c=0;for(unsigned w=1;w<=m;w*=2)c+=m/w*w;return c;}
static Z clip(const Z &x,size_t bits){Z z;mpz_fdiv_r_2exp(z.get_mpz_t(),x.get_mpz_t(),bits);return z;}
static void shiftAdd(Z& x,size_t s,size_t cap){if(s>=cap)return;Z a=clip(x,cap-s);a<<=s;x+=a;mpz_fdiv_r_2exp(x.get_mpz_t(),x.get_mpz_t(),cap);}
static void jump(Z &x,unsigned q,size_t stride,size_t cap){for(unsigned j=0;j<=v2(q+1);j++)shiftAdd(x,stride<<(j+1),cap);}
static Z get(const Z& v,size_t p,size_t k){Z a;size_t lane=p/GMP_NUMB_BITS,off=k*lane,used=mpz_size(v.get_mpz_t());if(off>=used)return a;mpz_import(a.get_mpz_t(),std::min(lane,used-off),-1,sizeof(mp_limb_t),0,GMP_NAIL_BITS,mpz_limbs_read(v.get_mpz_t())+off);return a;}
struct Lazy {
 size_t p,cap;unsigned d;std::vector<Z> v,f,mass;unsigned long long updates=0,shifts=0,muls=0;
 Lazy(unsigned M,size_t p,unsigned n):p(p),cap(p*n),d(1){while((1u<<d)<=M)++d;v.assign(d+1,1);mass.assign(d+1,1);f.assign(d+1,1);for(unsigned r=0;r<=d;r++){Z z=1;for(unsigned j=0;j<=r;j++){Z a=(Z(1)<<(p*(1u<<j)))+1;Z pw;mpz_pow_ui(pw.get_mpz_t(),a.get_mpz_t(),1u<<(r+1-j));z=clip(z*pw,cap);}f[r]=std::move(z);}}
 void up(unsigned r,unsigned q){assert(r<v.size());bool carry=q&1;if(carry){assert(r+1<v.size());up(r+1,q/2);}
   if(r==0){shiftAdd(v[r],p,cap);shiftAdd(v[r],p,cap);shifts+=2;}else{v[r]=clip(v[r]*f[r],cap);++muls;}
   mass[r]<<=(1u<<(r+2))-2;
   if(carry){jump(v[r],q/2,p*(1u<<(r+1)),cap);shifts+=v2(q/2+1)+1;mass[r]<<=(v2(q/2+1)+1);v[r]+=v[r+1];v[r]=clip(v[r],cap);mass[r]+=mass[r+1];}
   ++updates;
 }
};
struct Direct {Z value=1,smooth=1;};
static void directStep(std::vector<Direct>& E,unsigned q,unsigned r,size_t p){
 if((q&1)&&r+1<E.size())directStep(E,q/2,r+1,p);
 auto &s=E[r];size_t w=p<<r;
 for(unsigned j=0;j<=v2(q+1);j++){Z tmp=s.value<<(w<<(j+1));s.value+=tmp;}
 Z old=s.smooth;s.smooth+=(old<<(w+1))+(old<<(2*w));
 if(r+1<E.size())s.value+=s.smooth*E[r+1].value;else s.value+=s.smooth;
}
int main(int argc,char**argv){
 unsigned M=argc>1?atoi(argv[1]):256;
 std::vector<Z> mass(M+1);mass[0]=1;
 for(unsigned m=1;m<=M;m++)mass[m]=(mass[m-1]<<(v2(m)+1))+(mass[m/2]<<(2*m));
 size_t p=((mpz_sizeinbase(mass[M].get_mpz_t(),2)+63)/64)*64;
 unsigned N=center(M)+2;auto now=std::chrono::steady_clock::now();Lazy a(M,p,N);Z root=1,rm=1;
 size_t checks=0,compared=0;std::vector<Direct> dc(a.d+1);
 for(unsigned m=1;m<=M;m++){
  a.up(0,m-1);jump(root,m-1,p,a.cap);root+=a.v[0];root=clip(root,a.cap);
  rm=(rm<<(v2(m)+1))+a.mass[0];assert(rm==mass[m]);
  if(m<=256){directStep(dc,m-1,0,p);assert(root==clip(dc[0].value,a.cap));compared+=center(m)+2;}
  if(m>=3){Z l=get(root,p,0),b=get(root,p,1),c;for(unsigned k=1;k<=center(m);k++){
   c=get(root,p,k+1);if(l*c>b*b){std::cerr<<"FAIL "<<m<<" "<<k<<"\n";return 2;}++checks;l.swap(b);b.swap(c);}}
 }
 std::cout<<"DONE "<<M<<" "<<checks<<" "<<a.updates<<" "<<a.shifts<<" "<<a.muls<<" independentDigits="<<compared<<"\n";
}
```

Compile with g++ -O3 -std=c++17 lazy_carry.cpp -lgmpxx -lgmp -o lazy_carry.
For the 512-row timing use the same code without the independent direct
crosscheck (the check of exact root mass remains). The GMP implementation
uses bit shifts at level zero, whereas Lean currently uses a cached
factor multiplication; the equality is exact, but kernel performance
must be measured separately.
