# Full accepted central chains and generating-function tail replay

Refs #1, #162, #177, #178, #252, #312, #313, #315, #320, #321, #345.
Claim 7300938279. Parent #345 da05c19cfd3a4e05ee7a177dda3ea3abb7798372
(Research run 46572460832 success); source identity #252 head
2c6e36231a7a633b706602d71b1c9baed9d3da07 (run 46554998914 success).

## Concrete external result

Regenerated all 256 coarse rows, all 33 prefixes per accepted tilt, starting
at y=1 and ending with the exact logarithmic and shoulder tests. Using the
uniform B>=2^-44 permitted by #345, 6469 accepted certificates (22..31 per
row), 1270 distinct tilt numerators, minimum h8=85, minimum B integer=65536.
No row failures. All actual witness fields, including the 33 centers, are
exported by the generator. The CSV generated locally had 1,217,433 bytes and
SHA256 9ef21ff6846b3275556f00362fb04da98f32da8ce7860332f67f69dbfeb88641.

Independent Python Fraction/integer verification of all scalar metadata,
radius slack, 6213 adjacent cross products (minimum slack 412), and all
256 initial/final endpoints passed. The executable generator below is
a direct adaptation of #162's reproducer using its original exact
128-bit quotient (the executed version used an exact-corrected quotient
guess and OpenMP, which do not change accepted inequalities).

Independent outward-rounded interval replay of the accepted certificates:

    TOTAL certs=6469 points=195261469 full=1349445669 tails=426954 maxwin=2967 fail=0

The 426954 scalar tail checks equal two per 6469*33 prefix/tilt pairs.
Compared to replaying all accepted locations, 85.53% fewer individual
point comparisons; compared with #162's 4,948,437,054 proposed checks,
96.05% fewer. These figures count curvature positions, not total kernel
reductions or elapsed kernel time. This is a complete external computation
over the finite witnesses, not a kernel acceptance claim.

## Mathematical reduction

Let A be the actual y-tilted prefix, T=A(1), nonnegative coefficients w_j
with signed zero extension, and let H(j)=B(R2-(j-xi)^2).
For r in (0,1] and all j<=L<=xi, the two distinct neighbor indices
with nonzero mass are <=L+1. Hence
r^(L+1)(w_(j-1)+w_(j+1)) <= A(r).
The single inequality A(r) <= r^(L+1) T B((L-xi)^2-R2)
proves T H(j) <= 2w_j-w_(j-1)-w_(j+1) for every j<=L.
For r>=1 and j>=U>=xi, the corresponding bound uses r^(U-1).
This requires neither coefficient monotonicity nor LC. The signed
zero tails also follow. Since A(r)=P(yr), exact scalar evaluation of
the original polynomial recurrence supplies both tails without
traversing tail coefficient arrays.

For middle points use raw weight/mass intervals. With H>=0, check
T_upper H+wprev_upper+wnext_upper <= 2wcurrent_lower; for H<0,
check wprev_upper+wnext_upper <= 2wcurrent_lower+T_lower*(-H).
No normalized division, and no probability-array mass sum required.
The new Lean module proves these mathematical implications and the
actual-prefix window bridge. Its CI is required; local Lean/Lake/gh
are unavailable and git DNS is blocked. The external arithmetic
operations themselves have not been ported to a kernel-checked
executable interval evaluator; all concrete boolean replay and
CoarseEnvelope/actual_central_band_turan instantiation remain open.

## Interval arithmetic contract

Each nonnegative value is enclosed by dyadic endpoints mantissa*2^e.
Normalize nonzero mantissas to [2^61,2^62), with floor/ceil for lower/upper.
Adding endpoints aligns the smaller exponent downward/upward, retaining
a sticky discarded-bit flag for the upper endpoint. Products use exact
128-bit multiplication. Exact coefficient upper endpoint adds one
truncation unit when truncation is possible. All recurrence quantities
are nonnegative, so monotone interval operations enclose the exact
polynomial mass. The original numerator recurrence and its jump product
are exactly those in #162. The independent verifier uses directed
arithmetic in scalar evaluations at y, and at y times 31/32,15/16,7/8,
33/32,17/16,9/8. Products of mantissas fit 124 bits; the maximum
coarse degree is 8194. The binary searches select only successful
tail endpoints; no floating decision is trusted and no monotonicity of
rounded tests is required. The verifier deliberately regenerates the
literal prefix coefficients rather than accepting an externally supplied
array. It currently generates full prefix arrays once per coarse row;
only the middle-window tilted weights are compared in the replay.
For a Lean port use #252's exact digit theorem to retrieve just the
window from a shared packed value or #257's rounded source stream,
and evaluate positive scalar recurrence once per slope/prefix family.
Block these finite checks before kernel reduction; do not use native
decision or an unchecked C++ result.

## Reproducer

Extract the following blocks to generate.cpp, replay.cpp, metadata.py.
Compile with a 64-bit limb GMP build and assertions enabled.

    g++ -O3 -std=c++17 generate.cpp -lgmpxx -lgmp -o generate
    ./generate 256 511
    python3 metadata.py
    g++ -O3 -fopenmp -std=c++17 replay.cpp -lgmpxx -lgmp -o replay
    OMP_NUM_THREADS=4 ./replay 256 511

```cpp
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <fstream>
#include <sstream>
#include <cmath>
#include <algorithm>
using Z=mpz_class; using V=std::vector<Z>;
V jump(V const &p,int m){int L=2*(m&-m);V q(p.size()+2*(L-1));for(int k=0;k<(int)q.size();k++){if(k>=2)q[k]=q[k-2];if(k<(int)p.size())q[k]+=p[k];if(k>=2*L && k-2*L<(int)p.size())q[k]-=p[k-2*L];}return q;}
V conv(V const &p,V const &q){Z a=0,b=0,A=0,B=0;for(auto &x:p)A+=x;for(auto &x:q)B+=x;A*=B;int bits=mpz_sizeinbase(A.get_mpz_t(),2)+1;int limbs=(bits+GMP_NUMB_BITS-1)/GMP_NUMB_BITS;int shift=limbs*GMP_NUMB_BITS;std::vector<mp_limb_t> pa(p.size()*limbs),pb(q.size()*limbs),pc((p.size()+q.size()-1)*limbs);size_t count;for(size_t i=0;i<p.size();i++)mpz_export(pa.data()+i*limbs,&count,-1,sizeof(mp_limb_t),0,0,p[i].get_mpz_t());for(size_t i=0;i<q.size();i++)mpz_export(pb.data()+i*limbs,&count,-1,sizeof(mp_limb_t),0,0,q[i].get_mpz_t());mpz_import(a.get_mpz_t(),pa.size(),-1,sizeof(mp_limb_t),0,0,pa.data());mpz_import(b.get_mpz_t(),pb.size(),-1,sizeof(mp_limb_t),0,0,pb.data());a*=b;mpz_export(pc.data(),&count,-1,sizeof(mp_limb_t),0,0,a.get_mpz_t());V r(p.size()+q.size()-1);for(size_t i=0;i<r.size();i++)mpz_import(r[i].get_mpz_t(),limbs,-1,sizeof(mp_limb_t),0,0,pc.data()+i*limbs);return r;}
std::vector<V> rows(int n){std::vector<V>P(1,V(1,1));for(int m=1;m<=n;m++){auto A=jump(P.back(),m);V B(2*P[m/2].size()-1);for(size_t j=0;j<P[m/2].size();j++)B[2*j]=P[m/2][j];V C(2*m+1);C[0]=1;for(int k=1;k<=2*m;k++){C[k]=C[k-1]*(2*m-k+1);C[k]/=k;} B=conv(B,C);if(A.size()!=B.size())abort();for(size_t k=0;k<A.size();k++)A[k]+=B[k];P.push_back(std::move(A));}return P;}
#include <cstdint>
#include <limits>
#include <cassert>
#include <cstdlib>
#include <tuple>
using U=uint64_t; using I=__int128_t; using W=__uint128_t;
constexpr int Q=4096; constexpr U SCALE=U(1)<<60, BMIN=U(1)<<16;
struct F{U m;int e;};
int bits(W a){U h=(U)(a>>64);if(h)return 128-__builtin_clzll(h);U l=(U)a;return l?64-__builtin_clzll(l):0;}
F normal(W a,int e){int k=bits(a)-62;if(!a)return {0,0};return {(U)(k>=0?a>>k:a<<(-k)),e+k};}
F exact(Z const& a){if(a==0)return {0,0};int k=mpz_sizeinbase(a.get_mpz_t(),2)-62; Z b;if(k>0)mpz_fdiv_q_2exp(b.get_mpz_t(),a.get_mpz_t(),k);else mpz_mul_2exp(b.get_mpz_t(),a.get_mpz_t(),-k);return {b.get_ui(),k};}
F mul(F a,F b){return normal(W(a.m)*b.m,a.e+b.e);}
std::vector<F> powers(int D,int num){std::vector<F> r(D+1);r[0]={U(1)<<61,-61};for(int j=1;j<=D;j++)r[j]=normal(W(r[j-1].m)*num,r[j-1].e-12);return r;}
struct Prefix{std::vector<F> c;};
std::vector<Prefix> pref(std::vector<V> const&P,int m){std::vector<Prefix> out;for(int a=m-32;a<=m;a++){V q=P[a];for(int l=a+1;l<=m;l++)q=jump(q,l);Prefix r;for(auto &v:q)r.c.push_back(exact(v));out.push_back(std::move(r));}return out;}
int mode(Prefix const& q,std::vector<F>const&p){F mx{0,-100000};int mode=0;for(int j=0;j<(int)p.size();j++){auto v=mul(q.c[j],p[j]);if(v.m&&(v.e>mx.e||(v.e==mx.e&&v.m>mx.m))){mx=v;mode=j;}}return mode;}
int isqrt(int64_t a){int v=(int)std::sqrt((long double)a);while((int64_t)(v+1)*(v+1)<=a)v++;while((int64_t)v*v>a)v--;return v;}
struct Cert{int mode=0,gamma=0,h8=0,R2=0;U B=0;int dplus=0,dminus=0;long long checks=0;std::vector<int> modes;};
Cert cert(std::vector<Prefix> const& ps,int m,int num){
 int D=ps.back().c.size()-1;auto pow=powers(D,num);std::vector<int> modes;std::vector<int64_t> minD(D+2,std::numeric_limits<int64_t>::max());
 std::vector<F>w(D+1);std::vector<U> r(D+3);long long checks=0;
 for(auto&q:ps){int imax=0;F mx{0,-100000};for(int j=0;j<=D;j++){w[j]=mul(q.c[j],pow[j]);auto v=w[j];if(v.m&&(v.e>mx.e||(v.e==mx.e&&v.m>mx.m))){mx=v;imax=j;}}
  modes.push_back(imax);W sum=0;for(int j=0;j<=D;j++){int sh=mx.e-w[j].e;r[j+1]=w[j].m&&sh<64?w[j].m>>sh:0;sum+=r[j+1];}r[0]=r[D+2]=0;assert(sum>0);for(int j=1;j<=D+1;j++)r[j]=(U)((W(r[j])<<60)/sum);
  // indices -1..D+1 (zero padded neighbors). Each probability error <= (4D+16)/SCALE.
  int64_t err=4LL*(4LL*D+16);for(int j=-1;j<=D+1;j++){int64_t d=2*(int64_t)r[j+1]-(j>=0?(int64_t)r[j]:0)-(j<=D?(int64_t)r[j+2]:0)-err;int x=abs(j-imax);minD[x]=std::min(minD[x],d);checks++;}
 }
 int dplus=0,dminus=0;for(int a=0;a<=32;a++){int loss=modes.back()-modes[a];dplus=std::max(dplus,loss-(32-a));dminus=std::max(dminus,-loss);}
 // s4 = 4 S0, with gamma selected by the exact integer minimum.
 int s4=INT32_MAX,gamma=0;for(int g=0;g<=dplus+3;g++){int n=std::max(0,2*dplus+1-2*g)+7;int s=2*(m+1)+8+4*(dminus+g)*(dminus+g)+n*n;if(s<s4){s4=s;gamma=g;}}
 int su8=isqrt(16LL*s4);if(1LL*su8*su8<16LL*s4)su8++;
 const U bmin=BMIN; // #345 permits this at all accepted tilts
 auto test=[&](int R2)->U{U lb=bmin,ub=SCALE;for(int x=0;x<(int)minD.size();x++){if(minD[x]==std::numeric_limits<int64_t>::max())continue;int64_t d=minD[x],q=R2-1LL*x*x;if(q>0){if(d<0)return 0;ub=std::min(ub,(U)(d/q));}else if(q==0){if(d<0)return 0;}else if(d<0)lb=std::max(lb,(U)((-d-q-1)/(-q)));if(lb>ub)return 0;}return ub;};
 int lo=0,hi=1;while(hi<D*D && test(hi))hi*=2;while(hi-lo>1){int mid=(hi+lo)/2;if(test(mid))lo=mid;else hi=mid;}U b=test(lo);int h8=lo>=2?isqrt(64LL*(lo-2))-su8-4:-100000;
 if(b){for(int x=0;x<(int)minD.size();x++){if(minD[x]==std::numeric_limits<int64_t>::max())continue;assert((I)b*(lo-1LL*x*x)<=minD[x]);}}
 return {modes.back(),gamma,h8,lo,b,dplus,dminus,checks,modes};
}
void emit(std::ostream& o,int y,Cert const&c){o<<y<<','<<c.B<<','<<c.R2<<','<<c.gamma<<','<<c.h8<<','<<c.dplus<<','<<c.dminus;for(int x:c.modes)o<<','<<x;o<<'\n';}
int main(int argc,char**argv){int lo=argc>1?atoi(argv[1]):128,hi=argc>2?atoi(argv[2]):255;auto P=rows(hi);long long total=0,certs=0;int minh=100000;long long gaps=0,lowfail=0,highfail=0;U minB=SCALE;int fail=0;for(int m=lo;m<=hi;m++){auto ps=pref(P,m);int D=P[m].size()-1;
 // Start at y=1. End near N=132. Choices can use floating point; verification does not.
 int start=Q,end=std::max(3*Q/8,(int)std::floor(Q*std::exp(-132.0/m)));int y=start;auto c=cert(ps,m,y);total+=c.checks;certs++;int ncert=1;int mh=c.h8;bool ok=c.B>=BMIN&&c.h8>=4;minB=std::min(minB,c.B);int firstMode=c.mode,firstG=c.gamma,firstH=c.h8;std::ostringstream data;emit(data,y,c);
 // The first interval contains the true center, including q=1,2.
 if(8LL*(abs(D/2-c.mode+c.gamma)+1)>c.h8)lowfail++;
 while(y>end && ok){
  int step=std::min(y-end, std::max(1,(int)((1.3*std::max(c.h8,4)/8.0)*y/(2.0*m))));
  auto rough=[&](int s){int yy=y-s;int mm=mode(ps.back(),powers(D,yy));return std::abs(c.mode-mm)+(m+1)*double(s)/(2*yy);};
  while(step<y-end && rough(std::min(y-end,step*2))<1.5*c.h8/8.0)step=std::min(y-end,step*2);
  Cert n;while(true){int yy=y-step;n=cert(ps,m,yy);total+=n.checks;certs++;ncert++;
   int diff=abs(c.mode-c.gamma-n.mode+n.gamma);bool overlap=8LL*diff*yy+4LL*(m+1)*step<=1LL*(c.h8+n.h8)*yy;
   if(n.B>=BMIN&&n.h8>=4&&n.R2<1000000000&&overlap){y=yy;c=n;emit(data,y,c);mh=std::min(mh,c.h8);minB=std::min(minB,c.B);break;}
   if(step<=1){ok=false;gaps++;std::cout<<"FAIL GAP m="<<m<<" y="<<y<<" next="<<yy<<" h8="<<c.h8<<","<<n.h8<<" d="<<diff<<" R2="<<n.R2<<" dp="<<n.dplus<<" dm="<<n.dminus<<std::endl;break;}step=std::max(1,step/2);
  }
 }
 if(!ok){fail++;}else {minh=std::min(minh,mh);
  mpq_class x(Q-y,Q),t=0,p=1;x.canonicalize();for(int j=1;j<=12;j++){p*=x;t+=p/j;}bool tilt=t>=mpq_class(128,m);
  mpq_class mu=0,zz(y,Q);zz.canonicalize();for(int w=1;w<=m;w*=2){mu+=2*(m/w)*w*zz/(1+zz);zz*=zz;}
  bool shoulder=mpq_class(8*(c.mode-c.gamma)-c.h8,8)<=mu-mpq_class(5*(m+1),128);
  if(tilt&&shoulder&&c.R2<1000000000){std::ofstream out("chain-"+std::to_string(m)+".csv");out<<data.str();}
  if(!tilt||!shoulder){highfail++;std::cout<<"END NO m="<<m<<" y="<<y<<" tilt="<<tilt<<" shoulder="<<shoulder<<" xi="<<c.mode<<" g="<<c.gamma<<" h8="<<c.h8<<" delta="<<mpq_class(mu-mpq_class(8*(c.mode-c.gamma)-c.h8,8)).get_d()<<std::endl;}
 }
 std::cout<<"ROW "<<m<<" ok="<<ok<<" start/end="<<start<<","<<y<<" certs="<<ncert<<" minh8="<<mh<<" first="<<firstMode<<","<<firstG<<","<<firstH<<" last="<<c.mode<<","<<c.gamma<<","<<c.h8<<" B="<<c.B<<std::endl;
 }
 std::cout<<"TOTAL checks="<<total<<" certs="<<certs<<" fail="<<fail<<" gap="<<gaps<<" lowfail="<<lowfail<<" highfail="<<highfail<<" minh8="<<minh<<" minB="<<minB<<std::endl;
}

```

```cpp
#define main generate_main
#include "generate.cpp"
#undef main
#include <omp.h>
struct IF{F l,u;};
F rn(W a,int e,bool up){if(!a)return {0,0};int k=bits(a)-62;W b;if(k>0){b=a>>k;if(up&&(a-(b<<k)))++b;}else b=a<<(-k);if(b==(W(1)<<62)){b>>=1;++k;}return {(U)b,e+k};}
F ad(F a,F b,bool up){if(!a.m)return b;if(!b.m)return a;if(a.e<b.e)std::swap(a,b);int sh=a.e-b.e;U x=sh>=64?0:b.m>>sh;bool rem=sh>=64?b.m!=0:sh>0&&(b.m-(x<<sh));return rn(W(a.m)+x+(up&&rem),a.e,up);}
F ml(F a,F b,bool up){return rn(W(a.m)*b.m,a.e+b.e,up);}
IF integer(W x,int e=0){return {rn(x,e,false),rn(x,e,true)};}
IF plus(IF a,IF b){return {ad(a.l,b.l,false),ad(a.u,b.u,true)};}
IF times(IF a,IF b){return {ml(a.l,b.l,false),ml(a.u,b.u,true)};}
bool le(F a,F b){if(!a.m)return true;if(!b.m)return false;return a.e<b.e||(a.e==b.e&&a.m<=b.m);}
IF exactI(Z const& a){F l=exact(a);if(!l.m)return {l,l};F u=l;if(l.e>0)u=rn(W(l.m)+1,l.e,true);return {l,u};}
std::vector<IF> powersI(int D,IF y){std::vector<IF> a(D+1);a[0]=integer(1);for(int j=1;j<=D;j++)a[j]=times(a[j-1],y);return a;}
std::vector<IF> rowMass(int m,IF t){std::vector<std::vector<IF>> levels;std::vector<IF> tt{t};for(int i=1;i<20;i++)tt.push_back(times(tt.back(),tt.back()));int top=0;while((m>>top)>0)++top;levels.resize(top+1);levels[top]={integer(1)};for(int i=top-1;i>=0;i--){int N=m>>i;auto& a=levels[i];a.resize(N+1);a[0]=integer(1);auto one=integer(1);IF b=plus(one,tt[i]);IF b2=times(b,b),bpow=one;std::vector<IF> js(20);js[0]=plus(one,tt[i+1]);for(int k=1;k<20-i-1;k++)js[k]=times(js[k-1],plus(one,tt[i+k+1]));for(int n=1;n<=N;n++){bpow=times(bpow,b2);a[n]=plus(times(js[__builtin_ctz((unsigned)n)],a[n-1]),times(bpow,levels[i+1][n/2]));}}return std::move(levels[0]);}
std::vector<IF> prefixMass(int m,IF t){auto a=rowMass(m,t);std::vector<IF> p(33);auto one=integer(1),suf=one,tt=times(t,t);std::vector<IF> js(10);js[0]=plus(one,tt);for(int k=1;k<10;k++){tt=times(tt,tt);js[k]=times(js[k-1],plus(one,tt));}for(int d=0;d<=32;d++){p[32-d]=times(a[m-d],suf);if(d<32)suf=times(suf,js[__builtin_ctz((unsigned)(m-d))]);}return p;}
struct ICoeff{std::vector<IF> c;};
std::vector<ICoeff> prefixes(std::vector<V>const& P,int m){std::vector<ICoeff> out;for(int a=m-32;a<=m;a++){V q=P[a];for(int l=a+1;l<=m;l++)q=jump(q,l);ICoeff r;for(auto& v:q)r.c.push_back(exactI(v));out.push_back(std::move(r));}return out;}
struct Entry{int y;U B;int R2,gamma,h8,dp,dm;std::vector<int> modes;};
std::vector<Entry> entries(int m){std::ifstream in("chain-"+std::to_string(m)+".csv");assert(in);std::vector<Entry> v;std::string s;while(std::getline(in,s)){std::replace(s.begin(),s.end(),',',' ');std::istringstream r(s);Entry e;r>>e.y>>e.B>>e.R2>>e.gamma>>e.h8>>e.dp>>e.dm;for(int i=0;i<33;i++){int x;r>>x;e.modes.push_back(x);}assert(r);v.push_back(e);}return v;}
bool tail_ok(int j,int xi,int R2,U B,IF mass,IF shifted,std::vector<IF>const&rp,bool left){int64_t d=j-xi,q=d*d-R2;if(q<=0)return false;int k=left?j+1:j-1;if(k<0||k>=(int)rp.size())return false;F rhs=times(times(mass,rp[k]),integer(W(B)*q,-60)).l;return le(shifted.u,rhs);}
bool point_ok(int j,int xi,int R2,U B,IF mass,IF prev,IF curr,IF next){int64_t d=j-xi,q=R2-d*d;F lhs=ml(curr.l,integer(2).l,false),rhs=ad(prev.u,next.u,true);IF h=times(mass,integer(W(B)*(q<0?-q:q),-60));if(q>=0)rhs=ad(rhs,h.u,true);else lhs=ad(lhs,h.l,false);return le(rhs,lhs);}
int main(int argc,char**argv){int lo=argc>1?atoi(argv[1]):256,hi=argc>2?atoi(argv[2]):511;auto P=rows(hi);long long points=0,old=0,certs=0,tails=0,fail=0;int maxwin=0;
 #pragma omp parallel for schedule(dynamic) reduction(+:points,old,certs,tails,fail) reduction(max:maxwin)
 for(int m=lo;m<=hi;m++){auto ps=prefixes(P,m);int D=P[m].size()-1;auto es=entries(m);long long rowpoints=0,rowold=0,rowtails=0,rowfail=0;int rowmax=0;
 std::vector<IF> rs{integer(31,-5),integer(15,-4),integer(7,-3),integer(33,-5),integer(17,-4),integer(9,-3)};std::vector<std::vector<IF>> rp;for(auto r:rs)rp.push_back(powersI(D+2,r));
 for(auto& e:es){certs++;auto y=integer(e.y,-12);auto w=powersI(D,y);auto mass=prefixMass(m,y);std::vector<std::vector<IF>> shifted;for(auto r:rs)shifted.push_back(prefixMass(m,times(y,r)));
 for(int a=0;a<33;a++){int xi=e.modes[a],L=-2,Ux=D+2;assert(xi>=0&&xi<=D);assert(1LL*(xi+1)*(xi+1)>=e.R2&&1LL*(D+1-xi)*(D+1-xi)>=e.R2);
 for(int z=0;z<3;z++){int l=-2,h=xi;while(h-l>1){int mid=(l+h)/2;if(tail_ok(mid,xi,e.R2,e.B,mass[a],shifted[z][a],rp[z],true))l=mid;else h=mid;}L=std::max(L,l);}
 for(int z=3;z<6;z++){int l=xi,h=D+2;while(h-l>1){int mid=(l+h)/2;if(tail_ok(mid,xi,e.R2,e.B,mass[a],shifted[z][a],rp[z],false))h=mid;else l=mid;}Ux=std::min(Ux,h);}
 int first=L+1,last=Ux-1;rowpoints+=last-first+1;rowold+=D+3;rowtails+=(L>=-1)+(Ux<=D+1);rowmax=std::max(rowmax,last-first+1);auto weight=[&](int k){return k<0||k>D?integer(0):times(ps[a].c[k],w[k]);};auto p=weight(first-1),c=weight(first);for(int j=first;j<=last;j++){auto n=weight(j+1);if(!point_ok(j,xi,e.R2,e.B,mass[a],p,c,n)){rowfail++;if(rowfail<=3){
 #pragma omp critical
 std::cerr<<"FAIL M="<<m<<" y="<<e.y<<" a="<<a<<" j="<<j<<std::endl;}}p=c;c=n;}
 }
 }points+=rowpoints;old+=rowold;tails+=rowtails;fail+=rowfail;maxwin=std::max(maxwin,rowmax);
 #pragma omp critical
 std::cout<<"ROW "<<m<<" points="<<rowpoints<<" full="<<rowold<<" tails="<<rowtails<<" maxwin="<<rowmax<<" fail="<<rowfail<<std::endl;
 }
 std::cout<<"TOTAL certs="<<certs<<" points="<<points<<" full="<<old<<" tails="<<tails<<" maxwin="<<maxwin<<" fail="<<fail<<std::endl;return fail!=0;
}
```

```python
import csv, math, collections, hashlib
from fractions import Fraction as F
rows=collections.defaultdict(list)
D=[0]
for m in range(1,512): D.append(2*m+2*D[m//2])
for m in range(256,512):
    with open(f'chain-{m}.csv') as f:
        rows[m]=[tuple(map(int,x)) for x in csv.reader(f)]
count=0
minslack=None
for m,es in rows.items():
    assert es[0][0]==4096 and 8*(abs(D[m]//2-es[0][-1]+es[0][3])+1)<=es[0][4]
    for i,e in enumerate(es):
        y,b,r,g,h,dp,dm,*xi=e
        assert len(xi)==33 and 1536<=y<=4096 and 65536<=b<=2**60 and 2<=r<10**9 and h>=4 and g>=0 and dp>=0 and dm>=0
        for a,x in enumerate(xi):
            assert 0<=x<=D[m] and -dm<=xi[-1]-x<=32-a+dp
        s4=2*(m+1)+8+4*(dm+g)**2+(max(0,2*dp+1-2*g)+7)**2
        u=math.isqrt(16*s4); u+=u*u<16*s4
        assert (u+h+4)**2<=64*(r-2)
        if i:
            py,pb,pr,pg,ph,pdp,pdm,*px=es[i-1]
            assert py>y
            slack=(h+ph)*y-8*abs(xi[-1]-g-px[-1]+pg)*y-4*(m+1)*(py-y)
            assert slack>=0
            minslack=slack if minslack is None else min(minslack,slack)
        count+=1
    y,b,r,g,h,dp,dm,*xi=es[-1]
    z=F(y,4096); x=1-z
    assert sum(x**j/j for j in range(1,13))>=F(128,m)
    mu=F(0); w=1; t=z
    while w<=m:
        mu+=2*(m//w)*w*t/(1+t); w*=2; t*=t
    assert F(8*(xi[-1]-g)-h,8)<=mu-F(5*(m+1),128)
with open('accepted.csv','w') as f:
    w=csv.writer(f,lineterminator='\n')
    w.writerow(['M','y_num','B_int','R2','gamma','h8','Dplus','Dminus']+[f'xi_{i}' for i in range(33)])
    for m,es in rows.items():
        for e in es:w.writerow([m,*e])
print('rows',len(rows),'certs',count,'adjacent',count-len(rows),'minslack',minslack)
print('CSV SHA256',hashlib.sha256(open('accepted.csv','rb').read()).hexdigest())

```

## Remaining completion boundary

1. Recheck current PR head and base, and audit all new theorems.
2. Implement kernel-executable dyadic interval arithmetic and scalar
   recurrence using checked rounding and source coefficient identities;
   store or regenerate only accepted metadata and certified windows.
3. Prove actual finite acceptance in kernel-checked chunks and instantiate
   CoarseEnvelope.ofOldSlack and actual_central_band_turan using #315/#321
   for endpoint transport. The exact finite arithmetic must not be replaced
   with an external premise or a native proof shortcut.
4. Keep #178 and root #1 open until the unconditional theorem is verified.
