# Integer-only finite-base reproducer

External computation, not kernel verification. Exact executed source, length 5200, FNV-1a 0x191ddb0d. Extract to `finite.cpp`; compile `g++ -O3 -std=c++20 finite.cpp -lgmpxx -lgmp -o finite`. Run `./finite 6144 64 finite6144.chk`, then `./finite 8191 64 - finite6144.chk`; the uninterrupted equivalent is `./finite 8191 64`. Assertions must remain enabled. Checkpoint is a native-endian local serialization, not an independently trusted certificate; generate it in the first invocation.

```cpp
// Positive relative-rounding certificate for the dyadic hierarchy, prototype.
#include <algorithm>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <gmpxx.h>
#include <chrono>
#include <fstream>
#include <string>
using U=uint64_t; using W=__uint128_t;
constexpr U MASK=(U(1)<<48)-1, TOP=U(1)<<47, EUNIT=U(1)<<48;
constexpr U ONE=EUNIT|TOP;
inline U add(U a,U b){
 if(!b)return a;if(!a)return b;
 if(a<b)std::swap(a,b);
 unsigned e=(unsigned)(a>>48),d=e-(unsigned)(b>>48);
 U v=(a&MASK)+(d<48?((b&MASK)>>d):0);
 if(v>>48){v>>=1;++e;}
 assert(e<65536);return (U(e)<<48)|v;
}
inline U twice(U a){if(!a)return 0;assert((a>>48)<65535);return a+EUNIT;}
struct Poly{
 int d=0;std::vector<U>a{ONE};
 U get(int k,int oldd)const{if(k<0||k>oldd)return 0;return a[std::min(k,oldd-k)];}
 void mul1(int w){int oldd=d,oc=d/2;d+=w;int c=d/2;a.resize(c+1);
  for(int k=c;k>oc;--k)a[k]=add(get(k,oldd),get(k-w,oldd));
  for(int k=oc;k>=w;--k)a[k]=add(a[k],a[k-w]);
 }
 void mul2(int w){int oldd=d,oc=d/2;d+=2*w;int c=d/2;a.resize(c+1);
  for(int k=c;k>oc;--k)a[k]=add(add(get(k,oldd),twice(get(k-w,oldd))),get(k-2*w,oldd));
  for(int k=oc;k>=2*w;--k)a[k]=add(add(a[k],twice(a[k-w])),a[k-2*w]);
  for(int k=std::min(oc,2*w-1);k>=w;--k)a[k]=add(a[k],twice(a[k-w]));
 }
 void plus(const Poly& b){assert(d==b.d);for(size_t k=0;k<a.size();++k)a[k]=add(a[k],b.a[k]);}
};
inline W ceilshift(W a,int d){if(d<=0)return a;if(d>=128)return a?1:0;return (a>>d)+((a&((W(1)<<d)-1))!=0);}
inline W floorshift(W a,int d){if(d<=0)return a;if(d>=128)return 0;return a>>d;}
inline bool cmp(U l,U b,U r,int T){if(!b)return !l||!r;if(!l||!r)return true;
 W A=W(b&MASK)*(b&MASK),B=W(l&MASK)*(r&MASK);
 int diff=2*int(b>>48)-int(l>>48)-int(r>>48);
 if(diff>0)B=ceilshift(B,diff);else if(diff<0)A=floorshift(A,-diff);
 return A>=B && A-B>=W(2*T)*ceilshift(A,47);
}
using I=mpz_class;using V=std::vector<I>;
V exactrow(int m,const std::vector<V>& rows){const V& p=rows[m-1],&q=rows[m/2];int J=2*(m&-m);V out(p.size()+2*(J-1));
 for(size_t i=0;i<p.size();++i)for(int j=0;j<J;++j)out[i+2*j]+=p[i];
 V bin(2*m+1);bin[0]=1;for(int k=0;k<2*m;++k)bin[k+1]=bin[k]*(2*m-k)/(k+1);
 assert(out.size()==2*q.size()-1+2*m);
 for(size_t i=0;i<q.size();++i)for(int k=0;k<=2*m;++k)out[2*i+k]+=q[i]*bin[k];return out;
}
void exactcheck(const Poly&p,const V&v,int T){assert(p.d+1==(int)v.size());for(size_t j=0;j<p.a.size();++j){U x=p.a[j];I lo=x&MASK,hi=v[j];int e=int(x>>48)-1-47;
 if(e>=0)lo<<=e;else hi<<=-e;
 assert(lo<=hi);assert((lo<<47)>=hi*((I(1)<<47)-T));}}
void save(const char* name,int m,int T,unsigned long long checks,const std::vector<Poly>&B){std::ofstream out(name,std::ios::binary);assert(out);out.write((char*)&m,sizeof(m));out.write((char*)&T,sizeof(T));out.write((char*)&checks,sizeof(checks));int n=B.size();out.write((char*)&n,sizeof(n));for(const auto &p:B){out.write((char*)&p.d,sizeof(p.d));out.write((char*)p.a.data(),p.a.size()*sizeof(U));}assert(out);}
int load(const char* name,int &T,unsigned long long &checks,std::vector<Poly>&B){std::ifstream in(name,std::ios::binary);assert(in);int m,n;in.read((char*)&m,sizeof(m));in.read((char*)&T,sizeof(T));in.read((char*)&checks,sizeof(checks));in.read((char*)&n,sizeof(n));assert(m>=64&&n==int(std::bit_width((unsigned)m))+1&&T==6*m-3*std::popcount((unsigned)m));B.resize(n);for(auto &p:B){in.read((char*)&p.d,sizeof(p.d));p.a.resize(p.d/2+1);in.read((char*)p.a.data(),p.a.size()*sizeof(U));}assert(in);assert(in.peek()==EOF);return m;}
int main(int argc,char**argv){int end=argc>1?atoi(argv[1]):512,exactend=argc>2?atoi(argv[2]):64;assert(3<=end&&end<=8191);exactend=std::min(exactend,end);std::vector<Poly> B(1);std::vector<V> rows{{I(1)}};int T=0;unsigned long long checks=0;auto start=std::chrono::steady_clock::now();int first=1;
 if(argc>4&&std::string(argv[4])!="-"){first=load(argv[4],T,checks,B)+1;assert(first>exactend&&first<=end);printf("RESUME m=%d T=%d checked=%llu\n",first-1,T,checks);}
 for(int m=first;m<=end;++m){int t=std::countr_zero((unsigned)m),L=std::bit_width((unsigned)m);if((int)B.size()<=L)B.push_back(B.back());assert((int)B.size()==L+1);
  for(int i=L;i>=0;--i){if(i>t){for(int j=0;j<=t;++j)B[i].mul2(1<<j);}else{for(int j=0;j<i;++j)B[i].mul2(1<<j);for(int j=i+1;j<=t+1;++j)B[i].mul1(1<<j);B[i].plus(B[i+1]);}}
  T+=3*(t+1);assert(T<=6*m);int d=0;for(int j=0;(m>>j)>0;++j)d+=2*(m>>j)*(1<<j);assert(B[0].d==d);
  if(m<=exactend){rows.push_back(exactrow(m,rows));exactcheck(B[0],rows.back(),T);}
  if(m>=3){auto &a=B[0].a;int c=d/2;for(int k=1;k<=c;++k){if(!cmp(a[k-1],a[k],a[k==c?k-1:k+1],T)){if(m<=exactend){assert(rows.back()[k]*rows.back()[k]>=rows.back()[k-1]*rows.back()[k+1]);++checks;continue;}printf("UNRESOLVED m=%d k=%d T=%d l=%llx b=%llx r=%llx\n",m,k,T,(unsigned long long)a[k-1],(unsigned long long)a[k],(unsigned long long)a[k==c?k-1:k+1]);return 2;}++checks;}}
  if(m%64==0||m==end){double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();printf("PASS m=%d checked=%llu T=%d time=%.3f\n",m,checks,T,sec);fflush(stdout);}
 }
 if(argc>3&&std::string(argv[3])!="-"){save(argv[3],end,T,checks,B);printf("CHECKPOINT m=%d %s\n",end,argv[3]);}
}
```
