# Concrete accepted central chains and exact compressed replay

Refs #1, #162, #177, #178, #252, #257, #312, #313, #315, #320, #321, #345. Claim 7300936702. Base #345 head da05c19cfd3a4e05ee7a177dda3ea3abb7798372.

## Executed external results

All 256 coarse rows M=256..511; all 33 prefixes per accepted tilt.
The #162 search was independently rerun with the exact block optimization below.
The number of trials and full index comparisons agrees exactly with #162.

| Metric | Count |
|---|---:|
| proposed tilts | 23508 |
| accepted tilts (persisted) | 6469 |
| adjacent overlaps | 6213 |
| accepted prefix/tilt pairs | 213477 |
| full proposed comparisons | 4948437054 |
| full accepted comparisons | 1349445669 |
| compressed accepted comparisons | 358035988 |
| compressed proposed comparisons | 1164682192 |
| failures/gaps/endpoint failures | 0 |

Independent uncompressed replay of the accepted witnesses, using exact
GMP coefficient generation, 62-bit directed mantissas and 60-bit
normalized floors, passed all 1349445669 signed inequalities; minimum
integer slack 0. Independent Fraction audit passed all scalar parameters,
radii, initial points, adjacent overlaps, exact final power tests, and
final rational shoulder comparisons. Minimum h8=85, B numerator=65536,
scaled overlap slack=412, scaled initial slack=573, final shoulder slack
>=8225/1000, last power-test slack>=5353/1000000. Raw CSV SHA256:
4e8d2da46a72c0ece38e947ce081e4ab9320e5faa1ba927fad8f78482b86edb4.

The Lean files store all 6469 accepted witnesses, all 33 centers each,
and the upward integer square-root witness su8. The per-row scalar
check is intended for kernel reduction. It tests the protected center
identity, tilt bounds, old radius, coefficient-center offsets, initial
endpoint, exact contiguous overlaps and the final power/shoulder tests.
No numerical data is treated as a proof of actual coefficient curvature.

## Why the block compression is exact

For each block of 32 consecutive coefficients, let e_c be the maximum
exponent of any nonzero 62-bit downward coefficient mantissa. A true
coefficient is strictly less than 2^(e_c+62). For block start L, the
computed downward power mantissa of y^L has exponent e_p; the exact
power is less than 2^(e_p+63) since the accumulated relative loss is
less than one half (D<=9198). Because y<=1, every exact tilted weight
in that block is strictly less than 2^(e_c+e_p+125).
If this is <=2^E for the exponent E of a known nonzero lower anchor,
all those aligned mantissas are zero, even if the eventual maximum
exponent increases. No skipped weight could change that maximum.
This reproduces the original aligned array, mass and normalized floors.
The full array is used outside the optimization in the independent
verifier. The rounded curvature bound on any omitted zero triple is
exactly -4(4D+16); the quadratic RHS decreases as distance from the
chosen center increases. Checking the nearest omitted zero triple on
each side covers all farther triples. See zero_tail_window in the Lean
contribution.

## Reproduction

Save the two C++ blocks below as replay.cpp and verify.cpp (same
directory). Use a 64-bit GMP build with 64-bit limbs, no nails, and a
C++17 compiler supporting 128-bit integers.

    g++ -O3 -std=c++17 replay.cpp -lgmpxx -lgmp -o replay
    ./replay 256 511 1 accepted.csv
    g++ -O3 -std=c++17 verify.cpp -lgmpxx -lgmp -o verify
    ./verify 256 511

The executed search used four disjoint row ranges and concatenated the
accepted CSV in ascending row order. Replace the absolute CSV path in
verify.cpp and audit.py with your local accepted.csv and run audit.py
from the directory containing the four run_*.log files if desired.
The CSV fields are M, n, gamma, h8, R2, B numerator, Dplus, Dminus,
xi_(M-32), ..., xi_M. y=n/4096, h=h8/8, B_real=B/2^60.
The Lean data additionally stores the integer ceil(sqrt(16*s4)).

## Verification boundary

No local Lean/Lake/gh executable and no direct GitHub DNS access in
this session. The external computations above were executed locally;
the new Lean declarations are proof candidates until Research CI passes.
The missing kernel obligation is source-linked coefficient curvature
replay for these exact witnesses, plus conversion into CoarseEnvelope
and application of actual_central_band_turan. Do not close #178 or #1.


### replay.cpp

```cpp
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <fstream>
#include <cmath>
#include <algorithm>
#include <cstdint>
#include <limits>
#include <cassert>
#include <cstdlib>
#include <climits>
#include <chrono>
using Z=mpz_class; using V=std::vector<Z>; using U=uint64_t; using W=__uint128_t; using I=__int128_t;
constexpr int Q=4096, BLOCK=32; constexpr U SCALE=U(1)<<60, BMIN=U(1)<<16;
V jump(V const &p,int m){int L=2*(m&-m);V q(p.size()+2*(L-1));for(int k=0;k<(int)q.size();k++){if(k>=2)q[k]=q[k-2];if(k<(int)p.size())q[k]+=p[k];if(k>=2*L && k-2*L<(int)p.size())q[k]-=p[k-2*L];}return q;}
V conv(V const&p,V const&q){Z a=0,b=0,A=0,B=0;for(auto&x:p)A+=x;for(auto&x:q)B+=x;A*=B;int bits=mpz_sizeinbase(A.get_mpz_t(),2)+1;int limbs=(bits+GMP_NUMB_BITS-1)/GMP_NUMB_BITS;std::vector<mp_limb_t>pa(p.size()*limbs),pb(q.size()*limbs),pc((p.size()+q.size()-1)*limbs);size_t count;for(size_t i=0;i<p.size();i++)mpz_export(pa.data()+i*limbs,&count,-1,sizeof(mp_limb_t),0,0,p[i].get_mpz_t());for(size_t i=0;i<q.size();i++)mpz_export(pb.data()+i*limbs,&count,-1,sizeof(mp_limb_t),0,0,q[i].get_mpz_t());mpz_import(a.get_mpz_t(),pa.size(),-1,sizeof(mp_limb_t),0,0,pa.data());mpz_import(b.get_mpz_t(),pb.size(),-1,sizeof(mp_limb_t),0,0,pb.data());a*=b;mpz_export(pc.data(),&count,-1,sizeof(mp_limb_t),0,0,a.get_mpz_t());V r(p.size()+q.size()-1);for(size_t i=0;i<r.size();i++)mpz_import(r[i].get_mpz_t(),limbs,-1,sizeof(mp_limb_t),0,0,pc.data()+i*limbs);return r;}
std::vector<V> rows(int n){std::vector<V>P(1,V(1,1));for(int m=1;m<=n;m++){auto A=jump(P.back(),m);V B(2*P[m/2].size()-1);for(size_t j=0;j<P[m/2].size();j++)B[2*j]=P[m/2][j];V C(2*m+1);C[0]=1;for(int k=1;k<=2*m;k++){C[k]=C[k-1]*(2*m-k+1);C[k]/=k;}B=conv(B,C);assert(A.size()==B.size());for(size_t k=0;k<A.size();k++)A[k]+=B[k];P.push_back(std::move(A));}return P;}
struct F{U m;int e;};
int bits(W a){U h=(U)(a>>64);if(h)return 128-__builtin_clzll(h);U l=(U)a;return l?64-__builtin_clzll(l):0;}
F normal(W a,int e){int k=bits(a)-62;if(!a)return {0,0};return {(U)(k>=0?a>>k:a<<(-k)),e+k};}
F exact(Z const&a){if(a==0)return{0,0};int k=mpz_sizeinbase(a.get_mpz_t(),2)-62;Z b;if(k>0)mpz_fdiv_q_2exp(b.get_mpz_t(),a.get_mpz_t(),k);else mpz_mul_2exp(b.get_mpz_t(),a.get_mpz_t(),-k);return{b.get_ui(),k};}
F mul(F a,F b){return normal(W(a.m)*b.m,a.e+b.e);}
std::vector<F> powers(int D,int num){std::vector<F>r(D+1);r[0]={U(1)<<61,-61};for(int j=1;j<=D;j++)r[j]=normal(W(r[j-1].m)*num,r[j-1].e-12);return r;}
struct Prefix{std::vector<F>c;std::vector<int>maxe;};
std::vector<Prefix> pref(std::vector<V>const&P,int m){std::vector<Prefix>out;for(int a=m-32;a<=m;a++){V q=P[a];for(int l=a+1;l<=m;l++)q=jump(q,l);Prefix r;for(auto&v:q)r.c.push_back(exact(v));for(int j=0;j<(int)r.c.size();j+=BLOCK){int e=-1000000;for(int i=j;i<std::min(j+BLOCK,(int)r.c.size());i++)if(r.c[i].m)e=std::max(e,r.c[i].e);r.maxe.push_back(e);}out.push_back(std::move(r));}return out;}
bool larger(F v,F mx){return v.m&&(!mx.m||v.e>mx.e||(v.e==mx.e&&v.m>mx.m));}
int mode(Prefix const&q,std::vector<F>const&p){F mx{0,-100000};int mode=0;for(int j=0;j<(int)p.size();j++){auto v=mul(q.c[j],p[j]);if(larger(v,mx)){mx=v;mode=j;}}return mode;}
int isqrt(int64_t a){assert(a>=0);int v=(int)std::sqrt((long double)a);while((int64_t)(v+1)*(v+1)<=a)v++;while((int64_t)v*v>a)v--;return v;}
struct Cert{int mode=0,gamma=0,h8=0,R2=0;U B=0;int dplus=0,dminus=0;long long checks=0,weights=0,full=0;std::vector<int>modes;};
// Every skipped block has all exact tilted weights < 2^mx.e, hence its
// aligned mantissas are identically zero. The bound uses exact exponent caps.
// The lower power mantissa differs from the exact power by < 1/2 in relative terms.
// For j >= block start, c_j y^j < 2^(maxe + p[start].e + 125).
Cert cert(std::vector<Prefix>const&ps,int m,int num,bool compressed){int D=ps.back().c.size()-1;auto pow=powers(D,num);std::vector<int>modes;std::vector<int64_t> minD(D+2,LLONG_MAX);std::vector<F>w(D+1);std::vector<U>r(D+3);long long checks=0,weights=0,full=0;
 for(auto&q:ps){int imax=0;F mx{0,-100000};std::fill(w.begin(),w.end(),F{0,0});std::fill(r.begin(),r.end(),0);int l=D+1,hi=-1;
  // Pick the strongest block cap, scan it to find a positive lower anchor.
  int best=0;for(int b=1;b<(int)q.maxe.size();b++)if(q.maxe[b]+pow[b*BLOCK].e>q.maxe[best]+pow[best*BLOCK].e)best=b;
  auto scan=[&](int b){int L=b*BLOCK,R=std::min(D+1,L+BLOCK);l=std::min(l,L);hi=std::max(hi,R-1);for(int j=L;j<R;j++){w[j]=mul(q.c[j],pow[j]);weights++;if(larger(w[j],mx)||(w[j].m&&w[j].e==mx.e&&w[j].m==mx.m&&j<imax)){mx=w[j];imax=j;}}};
  scan(best);for(int b=0;b<(int)q.maxe.size();b++){if(b==best)continue;if(compressed&&mx.m&&q.maxe[b]+pow[b*BLOCK].e+125<=mx.e)continue;scan(b);}assert(mx.m);modes.push_back(imax);
  W sum=0;for(int j=l;j<=hi;j++){int sh=mx.e-w[j].e;assert(!w[j].m||sh>=0);r[j+1]=w[j].m&&sh<64?w[j].m>>sh:0;sum+=r[j+1];}assert(sum>0);for(int j=l;j<=hi;j++)if(r[j+1])r[j+1]=(U)((W(r[j+1])<<60)/sum);
  int64_t err=4LL*(4LL*D+16);auto check=[&](int j){int64_t d=2*(int64_t)r[j+1]-(j>=0?(int64_t)r[j]:0)-(j<=D?(int64_t)r[j+2]:0)-err;int x=abs(j-imax);minD[x]=std::min(minD[x],d);checks++;};
  if(compressed){for(int j=l-1;j<=hi+1;j++)check(j);if(l>=1)check(l-2);if(hi<D)check(hi+2);}else for(int j=-1;j<=D+1;j++)check(j);full+=D+3;
 }
 int dplus=0,dminus=0;for(int a=0;a<=32;a++){int loss=modes.back()-modes[a];dplus=std::max(dplus,loss-(32-a));dminus=std::max(dminus,-loss);}int s4=INT32_MAX,gamma=0;for(int g=0;g<=dplus+3;g++){int n=std::max(0,2*dplus+1-2*g)+7;int s=2*(m+1)+8+4*(dminus+g)*(dminus+g)+n*n;if(s<s4){s4=s;gamma=g;}}int su8=isqrt(16LL*s4);if(1LL*su8*su8<16LL*s4)su8++;const U bmin=10*num>=9*Q?BMIN:(U(1)<<22);
 auto test=[&](int R2)->U{U lb=bmin,ub=SCALE;for(int x=0;x<(int)minD.size();x++){if(minD[x]==LLONG_MAX)continue;int64_t d=minD[x],q=R2-1LL*x*x;if(q>0){if(d<0)return 0;ub=std::min(ub,(U)(d/q));}else if(q==0){if(d<0)return 0;}else if(d<0)lb=std::max(lb,(U)((-d-q-1)/(-q)));if(lb>ub)return 0;}return ub;};
 int lo=0,hi=1;while(hi<D*D&&test(hi))hi*=2;while(hi-lo>1){int mid=(hi+lo)/2;if(test(mid))lo=mid;else hi=mid;}U b=test(lo);int h8=lo>=2?isqrt(64LL*(lo-2))-su8-4:-100000;return{modes.back(),gamma,h8,lo,b,dplus,dminus,checks,weights,full,modes};}
void record(std::ostream&o,int m,int y,Cert const&c){o<<m<<','<<y<<','<<c.gamma<<','<<c.h8<<','<<c.R2<<','<<c.B<<','<<c.dplus<<','<<c.dminus;for(auto i:c.modes)o<<','<<i;o<<'\n';}
int main(int argc,char**argv){int lo=argc>1?atoi(argv[1]):256,hi=argc>2?atoi(argv[2]):511;bool compress=argc<4||atoi(argv[3])!=0;std::ofstream out(argc>4?argv[4]:"accepted.csv");auto P=rows(hi);long long total=0,full=0,weights=0,certs=0,accepted=0,acceptedChecks=0,acceptedFull=0;int minh=100000;long long gaps=0,lowfail=0,highfail=0;U minB=SCALE;int fail=0;for(int m=lo;m<=hi;m++){auto ps=pref(P,m);int D=P[m].size()-1;int start=Q,end=std::max(3*Q/8,(int)std::floor(Q*std::exp(-132.0/m)));int y=start;auto tally=[&](Cert const&c){total+=c.checks;full+=c.full;weights+=c.weights;certs++;};auto accept=[&](int y,Cert const&c){record(out,m,y,c);accepted++;acceptedChecks+=c.checks;acceptedFull+=c.full;minB=std::min(minB,c.B);};auto c=cert(ps,m,y,compress);tally(c);int ncert=1,ac=0,mh=c.h8;bool ok=c.B>=BMIN&&c.h8>=4;int firstMode=c.mode,firstG=c.gamma,firstH=c.h8;if(8LL*(abs(D/2-c.mode+c.gamma)+1)>c.h8){lowfail++;ok=false;}if(ok){accept(y,c);ac++;}
 while(y>end&&ok){int step=std::min(y-end,std::max(1,(int)((1.3*std::max(c.h8,4)/8.0)*y/(2.0*m))));auto rough=[&](int s){int yy=y-s;int mm=mode(ps.back(),powers(D,yy));return std::abs(c.mode-mm)+(m+1)*double(s)/(2*yy);};while(step<y-end&&rough(std::min(y-end,step*2))<1.5*c.h8/8.0)step=std::min(y-end,step*2);Cert n;while(true){int yy=y-step;n=cert(ps,m,yy,compress);tally(n);ncert++;int diff=abs(c.mode-c.gamma-n.mode+n.gamma);bool overlap=8LL*diff*yy+4LL*(m+1)*step<=1LL*(c.h8+n.h8)*yy;if(n.B>=BMIN&&n.h8>=4&&overlap){y=yy;c=std::move(n);mh=std::min(mh,c.h8);accept(y,c);ac++;break;}if(step<=1){ok=false;gaps++;break;}step=std::max(1,step/2);}}
 if(!ok)fail++;else{minh=std::min(minh,mh);mpq_class x(Q-y,Q),t=0,p=1;x.canonicalize();for(int j=1;j<=12;j++){p*=x;t+=p/j;}bool tilt=t>=mpq_class(128,m);mpq_class mu=0,zz(y,Q);zz.canonicalize();for(int w=1;w<=m;w*=2){mu+=2*(m/w)*w*zz/(1+zz);zz*=zz;}bool shoulder=mpq_class(8*(c.mode-c.gamma)-c.h8,8)<=mu-mpq_class(5*(m+1),128);if(!tilt||!shoulder)highfail++;}std::cout<<"ROW "<<m<<" ok="<<ok<<" end="<<y<<" trials="<<ncert<<" accepted="<<ac<<" minh8="<<mh<<" first="<<firstMode<<','<<firstG<<','<<firstH<<" last="<<c.mode<<','<<c.gamma<<','<<c.h8<<" B="<<c.B<<std::endl;out.flush();}
 std::cout<<"TOTAL trials="<<certs<<" accepted="<<accepted<<" full="<<full<<" checked="<<total<<" weights="<<weights<<" acceptedFull="<<acceptedFull<<" acceptedChecked="<<acceptedChecks<<" fail="<<fail<<" gap="<<gaps<<" lowfail="<<lowfail<<" highfail="<<highfail<<" minh8="<<minh<<" minB="<<minB<<std::endl;return fail||gaps||lowfail||highfail;}

```

### verify.cpp

```cpp
#define main search_main
#include "replay.cpp"
#undef main
#include <sstream>
int main(int argc,char**argv){int lo=atoi(argv[1]),hi=atoi(argv[2]);auto P=rows(hi);std::ifstream in("/mnt/data/bbfm7_accepted_chains.csv");std::string line;int last=0;std::vector<Prefix>ps;long long certs=0,checks=0;I minslack=I(1)<<125;while(std::getline(in,line)){std::replace(line.begin(),line.end(),',',' ');std::istringstream is(line);int m,num,g,h8,R2,dp,dm;U B;is>>m>>num>>g>>h8>>R2>>B>>dp>>dm;if(m<lo||m>hi)continue;if(m!=last){ps=pref(P,m);last=m;}int D=P[m].size()-1;auto p=powers(D,num);std::vector<F>w(D+1);std::vector<U>r(D+3);for(int a=0;a<=32;a++){int xi;is>>xi;assert(is&&xi>=0&&xi<=D);F mx{0,0};for(int j=0;j<=D;j++){w[j]=mul(ps[a].c[j],p[j]);if(larger(w[j],mx))mx=w[j];}assert(mx.m);W sum=0;for(int j=0;j<=D;j++){int sh=mx.e-w[j].e;r[j+1]=w[j].m&&sh<64?w[j].m>>sh:0;sum+=r[j+1];}assert(sum>0);for(int j=0;j<=D;j++)r[j+1]=U((W(r[j+1])<<60)/sum);for(int j=-1;j<=D+1;j++){I delta=2*I(r[j+1])-(j>=0?I(r[j]):0)-(j<=D?I(r[j+2]):0)-4LL*(4LL*D+16);I rhs=I(B)*(I(R2)-I(j-xi)*(j-xi));if(delta<rhs){std::cerr<<"FAIL "<<m<<' '<<num<<' '<<a<<' '<<j<<std::endl;return 1;}minslack=std::min(minslack,delta-rhs);checks++;}}certs++;}std::cout<<"VERIFIED "<<lo<<' '<<hi<<" certs="<<certs<<" checks="<<checks<<" minslack="<<(long long)minslack<<std::endl;}

```

### audit.py

```python
from fractions import Fraction as F
from collections import defaultdict
from csv import reader
from pathlib import Path
from math import isqrt
import re,hashlib
rows=defaultdict(list)
for s in reader(open('/mnt/data/bbfm7_accepted_chains.csv')):
    vals=list(map(int,s)); assert len(vals)==41
    m,y,g,h8,R2,B,dp,dm,*xi=vals
    assert 256<=m<=511 and 1536<=y<=4096 and 4<=h8 and 0<=g and 0<=dp and 0<=dm and 2<=R2<10**9 and 2**16<=B<=2**60
    D=sum(2*(m//(2**i))*2**i for i in range(9))
    assert all(0<=z<=D for z in xi)
    assert all(-dm<=xi[-1]-v<=32-i+dp for i,v in enumerate(xi))
    S=F(m+1,2)+2+(dm+g)**2+(F(7,2)+max(0,F(dp)+F(1,2)-g))**2
    v=F(h8,8)+F(1,2)
    # sqrt(S)+v <= sqrt(R2-2), checked by removing both radicals.
    A=F(R2-2)-S-v*v
    assert A>=0 and A*A>=4*S*v*v
    rows[m].append((y,xi[-1]-g,h8))
assert set(rows)==set(range(256,512))
minh8=min(h for s in rows.values() for _,_,h in s)
mingap=None; minends=None; mininit=None; minpow=None
for m,s in rows.items():
    D=sum(2*(m//(2**i))*2**i for i in range(9))
    y,c,h=s[0]; assert y==4096
    init=h-8*(abs(D//2-c)+1); assert init>=0; mininit=init if mininit is None else min(mininit,init)
    for (y,c,h),(yy,cc,hh) in zip(s,s[1:]):
        assert yy<y
        gap=(h+hh)*yy-8*abs(c-cc)*yy-4*(m+1)*(y-yy); assert gap>=0
        mingap=gap if mingap is None else min(mingap,gap)
    y,c,h=s[-1]; yy=F(y,4096)
    assert y*m**32<=4096*(m-4)**32
    mu=sum(2*(m//(2**i))*2**i*yy**(2**i)/(1+yy**(2**i)) for i in range(9))
    end=mu-F(5*(m+1),128)-c+F(h,8); assert end>=0
    minends=end if minends is None else min(minends,end)
    powgap=F(m-4,m)**32-yy; minpow=powgap if minpow is None else min(minpow,powgap)
print('rows',len(rows),'accepted',sum(map(len,rows.values())),'adjacent',sum(map(len,rows.values()))-len(rows),'prefixes',33*sum(map(len,rows.values())))
print('minh8',minh8,'min overlap integer slack',mingap,'min initial scaled slack',mininit,'min endpoint slack (floor / 1000)',int(minends*1000),'min power slack (floor / 1e6)',int(minpow*10**6))
tot=defaultdict(int)
for path in sorted(Path('.').glob('run_*.log')):
    for k,v in re.findall(r'(\w+)=(\d+)',path.read_text().splitlines()[-1]):
        if k not in ('minh8','minB'): tot[k]+=int(v)
print(dict(tot)); print('sha256',hashlib.sha256(Path('/mnt/data/bbfm7_accepted_chains.csv').read_bytes()).hexdigest())

```
