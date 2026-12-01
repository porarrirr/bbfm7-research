# Grouped packed replay of all accepted central witnesses

The accepted witness CSV from PR #361 (the same 6469 witnesses as #362) was replayed independently by the 80-bit packed subprobability algorithm of #363. Grouping witnesses by their tilt numerator allows reuse of the normalized row table; the rational tilt is reduced by gcd before constructing its homogeneous masses. Each prefix uses one packed guard test and one exact missing-mass calculation, rather than scanning individual coefficient inequalities. All computations except elapsed time use integers.

Observed outputs (GMP, four OpenMP threads):

```text
TOTAL groups=4 of=1270 certs=377 of=6469 checks=12441 fail=0 maxloss=99287 elapsed=11.5765
TOTAL groups=1266 of=1270 certs=6092 of=6469 checks=201036 fail=0 maxloss=103688 elapsed=116.304
```

Combined: 1270/1270 distinct tilts, 6469/6469 witnesses, 213477 prefix guard tests, zero failures. Max missing mass is 103688/2^80. This is external exact-computation evidence, NOT a Lean theorem. The new `BBFM7CentralPackedSemantics` module provides proof candidates for carry-free unpacking, packed multiplication/addition/floor, lower-polynomial invariant and normalized mixture. Remaining: connect the exact homogeneous mass recurrence, row-table/prefix construction, and guard residual encoding to the invariant; execute a kernel-checkable finite replay and discharge PR #367's `fullReplay = true` or an equivalent sound acceptance premise. Do not infer the unconditional central theorem from these logs.

Reproducer: save the following as `packed_group.cpp`, compile with `g++ -O3 -std=c++17 -fopenmp packed_group.cpp -lgmpxx -lgmp -o packed_group`, then run `OMP_NUM_THREADS=4 ./packed_group accepted.csv 0 4` and `OMP_NUM_THREADS=4 ./packed_group accepted.csv 4 1270`. The CSV columns are M,n,B,R,g,h,dp,dm,xi[0..32], with a header.

```cpp
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <fstream>
#include <sstream>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <map>
#include <numeric>
#include <omp.h>
using namespace std;
using Z=mpz_class; using V=vector<Z>; using U=uint64_t; using L=long;
Z zp(Z x,unsigned k){Z t;mpz_pow_ui(t.get_mpz_t(),x.get_mpz_t(),k);return t;}
Z hj(int m,Z const&n,Z const&q){int l=2*(m&-m);if(n==q)return Z(l)*zp(q,2*(l-1));return (zp(n,2*l)-zp(q,2*l))/(n*n-q*q);}
struct Pack {
 int prec=80,width=161,maxD; Z scale=Z(1)<<80,base=Z(1)<<161,guard=Z(1)<<160,mask;
 Pack(int D):maxD(D){mask=((Z(1)<<(width*(D+1)))-1)/(base-1)*(2*scale-1);}
 Z sh(Z const& x,int j){return x<<(width*j);}
 Z floor(Z const& x){return (x>>prec)&mask;}
 Z mul(Z const&a,Z const&b){return floor(a*b);}
 Z scalar(Z const&a,Z const&w){return floor(a*w);}
 Z bern(Z const& n,Z const&q,int stride){Z den=n+q;return scale*q/den+sh(scale*n/den,stride);}
 Z gmass(Z const &a){return a%(base-1);}
 struct Rows{V p,e,j;};
 Rows rows(int M,Z n,Z q,int stride){
  if(!M)return {{scale},{1},{}};
  auto sub=rows(M/2,n*n,q*q,stride*2);
  V p(M+1),e(M+1),js; p[0]=scale;e[0]=1;
  Z pair=bern(n,q,stride);pair=mul(pair,pair);
  Z bin=scale,binmass=1,bb=(n+q)*(n+q);
  Z jn=n*n,jq=q*q,j=scale;int st=2*stride;
  for(int t=1;t<=2*M;t*=2){j=mul(j,bern(jn,jq,st));js.push_back(j);jn*=jn;jq*=jq;st*=2;}
  for(int m=1;m<=M;m++){
   int idx=__builtin_ctz((unsigned)m);bin=mul(bin,pair);binmass*=bb;
   Z left=e[m-1]*hj(m,n,q),right=binmass*sub.e[m/2];e[m]=left+right;
   Z a=mul(p[m-1],js[idx]),b=mul(bin,sub.p[m/2]);
   p[m]=scalar(a,scale*left/e[m])+scalar(b,scale*right/e[m]);
   assert(gmass(p[m])<=scale);
  }
  return {move(p),move(e),move(js)};
 }
 struct Mom{Z g,s,t;};
 Mom moments(int N){if(!N)return {0,0,0};int h=N/2;auto a=moments(h);
  Mom b{a.g+sh(a.g,h),a.s+sh(a.s+h*a.g,h),a.t+sh(a.t+2*h*a.s+L(h)*h*a.g,h)};
  if(N%2){Z v=sh(Z(1),2*h);b.g+=v;b.s+=2*h*v;b.t+=4L*h*h*v;}return b;}
 bool check(Z const& p,int D,int xi,int R,U B,Z& loss, Mom const&m){
  Z E=scale-gmass(p);assert(E>=0);loss=max(loss,E);
  Z G=guard*m.g; Z b=Z(B)<<(prec-60);
  Z d2=m.t-2*(xi+1)*m.s+L(xi+1)*(xi+1)*m.g;
  Z v=G-(base-1)*(base-1)*p-E*m.g-b*(R*m.g-d2);
  return v>=0&&(v&G)==G;
 }
};
struct Entry {int M,n,g,h,R,dp,dm;U B;vector<int> xi;};
int main(int argc,char**argv){
 if(argc<2)return 2;ifstream in(argv[1]);string line;getline(in,line);
 map<int,vector<Entry>> groups;int deg[512]={0};for(int m=1;m<=511;m++)deg[m]=deg[m-1]+2*(2*(m&-m)-1);
 long expected=0;while(getline(in,line)){replace(line.begin(),line.end(),',',' ');istringstream s(line);Entry e;if(!(s>>e.M>>e.n>>e.B>>e.R>>e.g>>e.h>>e.dp>>e.dm))return 3;e.xi.resize(33);for(auto&x:e.xi)if(!(s>>x))return 4;assert(e.M>=256&&e.M<=511&&e.n>=1536&&e.n<=4096&&e.B>=65536&&e.B<=(1ULL<<60));groups[e.n].push_back(move(e));expected++;}
 vector<pair<int,vector<Entry>>> jobs;for(auto &kv:groups)jobs.push_back(move(kv));
 sort(jobs.begin(),jobs.end(),[](auto&a,auto&b){if(a.second.size()!=b.second.size())return a.second.size()>b.second.size();return a.first>b.first;});
 int start=argc>=3?atoi(argv[2]):0,end=argc>=4?atoi(argv[3]):jobs.size();end=min(end,(int)jobs.size());
 long certs=0,checks=0,fails=0,completed=0;Z maxloss=0;
 double begin=omp_get_wtime();
 #pragma omp parallel for schedule(dynamic) reduction(+:certs,checks,fails,completed)
 for(int ix=start;ix<end;ix++){
  auto const& kv=jobs[ix];int n=kv.first,M=0;for(auto const&e:kv.second)M=max(M,e.M);
  Pack p(deg[M]);int gg=gcd(n,4096);auto r=p.rows(M,Z(n/gg),Z(4096/gg),1);Z loss=0;long localfail=0;
  for(auto const& e:kv.second){int D=deg[e.M];auto mom=p.moments(D+3);Z tail=p.scale;
   for(int d=0;d<=32;d++){
    int xi=e.xi[32-d];assert(xi>=0&&xi<=D);Z a=p.mul(r.p[e.M-d],tail);
    if(!p.check(a,D,xi,e.R,e.B,loss,mom)){
     localfail++;if(localfail<=2){
      #pragma omp critical
      cerr<<"FAIL "<<e.M<<' '<<n<<' '<<d<<endl;
     }
    }
    checks++;if(d<32)tail=p.mul(tail,r.j[__builtin_ctz((unsigned)(e.M-d))]);
   }
   certs++;
  }
  fails+=localfail;completed++;
  #pragma omp critical
  {maxloss=max(maxloss,loss);cout<<"GROUP "<<ix<<" tilt="<<n<<" certs="<<kv.second.size()<<" maxM="<<M<<" fail="<<localfail<<" maxloss="<<loss<<" elapsed="<<omp_get_wtime()-begin<<endl;}
 }
 cout<<"TOTAL groups="<<completed<<" of="<<jobs.size()<<" certs="<<certs<<" of="<<expected<<" checks="<<checks<<" fail="<<fails<<" maxloss="<<maxloss<<" elapsed="<<omp_get_wtime()-begin<<endl;return fails?1:0;
}

```
