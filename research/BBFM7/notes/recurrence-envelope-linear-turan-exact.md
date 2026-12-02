# Reproducer: recurrence envelope and linear Turan certificate

Extract the three fenced blocks to temporary files envelope.cpp,
integrals.py, and cert.cpp. They implement the executed GMP/integer and
Python Fraction calculations, with final assertions added for the
reported margins and integer count. All decimals in the note are
display-only. Compile with:

    g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all envelope.cpp -lgmpxx -lgmp -o envelope
    g++ -std=c++17 -O2 -fsanitize=undefined -fno-sanitize-recover=all cert.cpp -lgmpxx -lgmp -o cert

Generate step envelopes and check rational scalar bounds:

    ./envelope 128 33 32 > env128t4.txt
    ./envelope 128 67 64 > env128t6.txt
    ./envelope 256 33 32 > env256t8.txt
    ./envelope 256 67 64 > env256t12.txt
    python3 integrals.py 128 4 env128t4.txt
    python3 integrals.py 128 6 env128t6.txt
    python3 integrals.py 256 8 env256t8.txt
    python3 integrals.py 256 12 env256t12.txt

Run the exact interval checks:

    for lo in 256 272 288 304; do ./cert 256 1248 "$lo" "$((lo+16))" 800000000 19300000000 33 32 1024; done
    ./cert 128 624 160 192 2400000000 65000000000 67 64 512
    ./cert 128 640 192 224 1330000000 31400000000 33 32 512
    ./cert 128 640 224 256 1330000000 31400000000 33 32 512
    ./cert 256 1340 256 272 1650000000 52100000000 67 64 1248
    ./cert 256 1358 272 288 1650000000 52100000000 67 64 1248
    ./cert 256 1408 288 304 1650000000 52100000000 67 64 1248
    ./cert 256 1420 304 320 1650000000 52100000000 67 64 1248

Total: 6,861,888 perturbed Bernstein control comparisons,
34,656 entire coarse-row/knot intervals. Minimum outward scaled
margin 13218271052 at M=295, knot 1407. Maximum outward scaled
second ratio 97366. The tested coverage and all scalar constants
are as in recurrence-envelope-linear-turan.md.

## Envelope code

```cpp
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <algorithm>
#include <cstdlib>
#include <cstdint>
using namespace std;using I=__int128_t;using U=__uint128_t;using Z=mpz_class;
const I Q=1000000000000000000LL;
I ceilq(I a,I b){return (a+b-1)/b;}
I toI(const Z& x){if(x<0||mpz_sizeinbase(x.get_mpz_t(),2)>126)abort();U v=0;size_t c;mpz_export(&v,&c,-1,16,0,0,x.get_mpz_t());if(c>1)abort();return I(v);}
Z powz(const Z& a,unsigned long n){Z z;mpz_pow_ui(z.get_mpz_t(),a.get_mpz_t(),n);return z;}
I ratio_up(const Z& a,const Z& b){Z z=(a*Z("1000000000000000000")+b-1)/b;return toI(z);}
I ratio_lo(const Z& a,const Z& b){Z z=a*Z("1000000000000000000")/b;return toI(z);}
int main(int argc,char**argv){int N=argc>1?atoi(argv[1]):256,num=argc>2?atoi(argv[2]):33,den=argc>3?atoi(argv[3]):32,mesh=argc>4?atoi(argv[4]):32;int M=2*N-1,depth=0;while((M>>depth)>0)depth++;
 vector<vector<Z>> mass(depth+1);vector<vector<I>> A(depth),B(depth);vector<I> p4(depth);
 mass[depth]={Z(1)};for(int i=depth-1;i>=0;i--){int w=1<<i,L=M>>i;Z u=powz(Z(den),w),v=powz(Z(num),w);Z u2=u*u,v2=v*v,uv=u+v,uv2=uv*uv;p4[i]=ratio_lo(4*u*v,uv2);mass[i].resize(L+1);mass[i][0]=1;A[i].resize(L+1);B[i].resize(L+1);Z bin=1;for(int m=1;m<=L;m++){int J=2*(m&-m);Z g=(powz(v2,J)-powz(u2,J))/(v2-u2);bin*=uv2;Z a=g*mass[i][m-1],b=bin*mass[i+1][m/2];mass[i][m]=a+b;A[i][m]=ratio_up(a,mass[i][m]);B[i][m]=ratio_up(b,mass[i][m]);}}
 const I piLo=3141592653589793238LL,piHi=3141592653589793239LL;
 vector<vector<I>> F(depth+1);F[depth]={Q};for(int i=0;i<depth;i++)F[i].resize((M>>i)+1);
 for(int t=0;t<2*N*mesh;t++){for(int i=depth-1;i>=0;i--){int w=1<<i,L=M>>i;I lo=I(t)*w*Q/(2*N*mesh),hi=ceilq(I(t+1)*w*Q,2*N*mesh);I j=lo/piHi;I d=max(I(0),min(lo-j*piHi,(j+1)*piLo-hi));I d2=ceilq(d*d,Q);I sinlo=max(I(0),d-ceilq(d2*d,6*Q));I sinsq=sinlo*sinlo/Q;I b=Q-p4[i]*sinsq/Q,powb=Q;F[i][0]=Q;for(int m=1;m<=L;m++){powb=ceilq(powb*b,Q);I right=ceilq(powb*F[i+1][m/2],Q);F[i][m]=min(Q,ceilq(A[i][m]*F[i][m-1]+B[i][m]*right,Q));}}
 I mx=0;for(int m=N-32;m<=M;m++)mx=max(mx,F[0][m]);cout<<(long long)mx<<'\n';}
}

```

## Rational integrals

```python
from fractions import Fraction as F
from math import factorial,comb
import sys
N=int(sys.argv[1]); H=2**18; T=2*N; tau=F(sys.argv[2]); mesh=32; D=F(1,N); Q=10**18
path=sys.argv[3]
E=[int(s) for s in open(path)];assert len(E)==T*mesh
assert all(0<=e<=Q for e in E)
# Machin's identity and alternating arctangent series enclose pi.
def atan_bounds(a,n):
    s=sum(((-1)**j*a**(2*j+1)/F(2*j+1) for j in range(n)),F(0))
    t=s+(-1)**n*a**(2*n+1)/F(2*n+1)
    return min(s,t),max(s,t)
al,au=atan_bounds(F(1,5),40); bl,bu=atan_bounds(F(1,239),16)
assert F(3141592653589793238,Q)<16*al-4*bu
assert 16*au-4*bl<F(3141592653589793239,Q)
alpha=F(501,1000); G=lambda r:(1-alpha)/(1-alpha*r)
assert G(F(19,10))**3*F(10,19)**65<F(1,10**15)
assert 3*G(F(81,49))**3<100
scale=10**16
sums=[0,0,0]; moments=[0]*9
for i,e in enumerate(E):
 a=F(i,mesh);b=F(i+1,mesh);x=a*a/(12*N)
 damp=1/sum(x**j/factorial(j) for j in range(13))
 L=D**2*(F(26,100)*b*b+F(52,100)*tau*b)+(tau*b/2+b*b/4)*(D*D+F(2,H))+F(3,10)*b*b*D*D+b*b/(4*H*H)+tau*b/(2*H*H)+F(3,28)*D**3*((tau+b)**4-tau**4)
 for r in range(3):
  y=F(e,Q)*b**r*L*damp/mesh
  sums[r]+=-(-y.numerator*scale//y.denominator)
 for r in range(9):
  y=F(e,Q)*b**r/mesh
  moments[r]+=-(-y.numerator*scale//y.denominator)
def expup(x):return 1/sum(F(x)**j/factorial(j) for j in range(200))
def tail(T,c,r):return sum(F(comb(r,j)*T**(r-j)*factorial(j))*c**(j+1) for j in range(r+1))
refExp=expup(F(4*N,11)); actExp=expup(F(T,8)); ref6=refExp*tail(T,3,6)
limits={(128,4):(F('0.00133'),F('0.0314')),(128,6):(F('0.0024'),F('0.065')),(256,8):(F('0.0008'),F('0.0193')),(256,12):(F('0.00165'),F('0.0521'))}
for r in (0,2):
 alias=F(6, (3*N)**(6-r))*(F(moments[6],scale)+ref6)
 high=100*actExp*tail(T,8,r)+refExp*tail(T,3,r)
 mult=F(moments[2],scale)/(6*H*H) if r==0 else F(moments[4],scale)/(4*H*H)
 err=(F(sums[r],scale)+2*F(1,10**15)*F(T**(r+1),r+1)+high+alias+mult)/3+F(2,10**12)
 assert err<limits[N,tau][r//2]
 print('order',r,'error upper',float(err),'alias',float(alias/3))

```

## Coarse interval certificate

```cpp
#include <gmpxx.h>
#include <vector>
#include <array>
#include <iostream>
#include <algorithm>
#include <cstdlib>
using namespace std;using I=__int128_t;using U=__uint128_t;using Z=mpz_class;
string str(I x){if(x==0)return "0";bool n=x<0;if(n)x=-x;string s;while(x){s+=char('0'+x%10);x/=10;}if(n)s+='-';reverse(s.begin(),s.end());return s;}
I iabs(I x){return x<0?-x:x;} I floorq(I a,I b){return a>=0?a/b:-((-a+b-1)/b);} I ceilq(I a,I b){return -floorq(-a,b);} I toI(const Z& x){if(x<0||mpz_sizeinbase(x.get_mpz_t(),2)>126)abort();U v=0;size_t c;mpz_export(&v,&c,-1,16,0,0,x.get_mpz_t());return I(v);}
long long binom(int n,int k){if(k<0||k>n)return 0;long long a=1;for(int i=1;i<=k;i++)a=a*(n-i+1)/i;return a;} long long ipow(long long a,int n){long long b=1;for(int i=0;i<n;i++)b*=a;return b;}
vector<Z> binrow(int n){vector<Z> a(n+1);a[0]=1;for(int i=1;i<=n;i++)a[i]=a[i-1]*(n-i+1)/i;return a;}
Z pack(const vector<Z>& a,int w,int step=1){vector<unsigned char> buf((size_t)a.size()*w*step);for(int i=0;i<(int)a.size();i++){if(mpz_sizeinbase(a[i].get_mpz_t(),2)>8ULL*w)abort();size_t c;mpz_export(buf.data()+(size_t)i*w*step,&c,-1,1,0,0,a[i].get_mpz_t());if(c>(size_t)w)abort();} Z z;mpz_import(z.get_mpz_t(),buf.size(),-1,1,0,0,buf.data());return z;}
vector<Z> unpack(const Z& a,int w,int n){vector<unsigned char> buf((size_t)w*n);if(mpz_sizeinbase(a.get_mpz_t(),2)>8ULL*buf.size())abort();size_t c;mpz_export(buf.data(),&c,-1,1,0,0,a.get_mpz_t());if(c>buf.size())abort();vector<Z> z(n);for(int i=0;i<n;i++)mpz_import(z[i].get_mpz_t(),w,-1,1,0,0,buf.data()+(size_t)i*w);return z;}
Z jump(Z a,int L,int bits){for(int j=1;j<L;j*=2)a+=a<<(2*bits*j);return a;}
int main(int argc,char**argv){int N=argc>1?atoi(argv[1]):128, end=argc>2?atoi(argv[2]):5*N;int startM=argc>3?atoi(argv[3]):N, stopM=argc>4?atoi(argv[4]):2*N;
 I e0=argc>5?atoll(argv[5]):3000000000LL, e2=argc>6?atoll(argv[6]):60000000000LL;
 int num=argc>7?atoi(argv[7]):17,den=argc>8?atoi(argv[8]):16;
 int begin=argc>9?atoi(argv[9]):4*N;
 I S=1;for(int i=0;i<23;i++)S*=10;I DEN=120*S,Q=100000;
 Z SZ("100000000000000000000000");
 vector<vector<Z>> P(2*N);vector<Z> mass(2*N);P[0]={Z(1)};mass[0]=1;
 for(int m=1;m<stopM;m++){int L=2*(m&-m),h=m/2;mass[m]=L*mass[m-1]+(mass[h]<<(2*m));int w=(mpz_sizeinbase(mass[m].get_mpz_t(),2)+7)/8;Z a=jump(pack(P[m-1],w),L,8*w),b=pack(binrow(2*m),w)*pack(P[h],w,2);P[m]=unpack(a+b,w,2*m+2*(P[h].size()-1)+1);Z check=0;for(auto &c:P[m])check+=c;if(check!=mass[m])abort();}
 long long W[6][3][6]={};for(int d=-3;d<=2;d++){long long a[6]={},b[6]={},c3[4]={};for(int i=0;i<6;i++)for(int j=0;j<=d+3;j++)a[i]+=(j%2?-1:1)*binom(6,j)*ipow(d+3-j,5-i)*ipow(d+4-j,i);for(int i=0;i<6;i++)b[i]=(i?i*(a[i]-a[i-1]):0)+(i<5?(5-i)*(a[i+1]-a[i]):0);for(int i=0;i<4;i++)c3[i]=20*(a[i+2]-2*a[i+1]+a[i]);for(int i=0;i<6;i++){long long c=0;for(int j=0;j<4;j++)c+=binom(3,j)*binom(2,i-j)*c3[j];if(c%binom(5,i))abort();c/=binom(5,i);int col=2-d;W[i][0][col]=a[i]*N;W[i][1][col]=b[i]*N*N;W[i][2][col]=c*N*N*N;}}
 // Each coordinate rounding error <= 2/10^23 times sum|W|/120.
 for(int i=0;i<6;i++)for(int r=0;r<3;r++){I total=0;for(int j=0;j<6;j++)total+=iabs(W[i][r][j]);if(2*total*1000000000000000LL>=DEN)abort();}
 int maxall=end,maxall_m=-1;long long controls=0;I minmarg=I(1)<<120;int worstM=0,worstI=0;long long maxR=0;I maxT=0;int normfails=0;
 vector<Z> weights(P[stopM-1].size()+2*stopM+10);weights[0]=Z("1000000000000000000000000000000000000000000000000000000000000");
 for(int j=1;j<(int)weights.size();j++)weights[j]=weights[j-1]*num/den;
 Z znum(num),zden(den),v2=znum*znum,u2=zden*zden;vector<Z> zm(stopM),zg(stopM);zm[0]=1;zg[0]=1;
 auto powz=[](const Z&a,unsigned long b){Z z;mpz_pow_ui(z.get_mpz_t(),a.get_mpz_t(),b);return z;};
 int depth=0;while(((stopM-1)>>depth)>0)depth++;
 vector<vector<Z>> mz(depth+1);mz[depth]={Z(1)};
 for(int i=depth-1;i>=0;i--){int wi=1<<i,L=(stopM-1)>>i;Z u=powz(zden,wi),v=powz(znum,wi),u2=u*u,v2=v*v,uv2=(u+v)*(u+v),bin=1;mz[i].resize(L+1);mz[i][0]=1;for(int m=1;m<=L;m++){int J=2*(m&-m);Z g=(powz(v2,J)-powz(u2,J))/(v2-u2);bin*=uv2;mz[i][m]=g*mz[i][m-1]+bin*mz[i+1][m/2];if(i==0)zg[m]=g;}}
 zm=mz[0];
 for(int m=startM;m<stopM;m++){int D=P[m].size(),center=D/2+m;Z total=mass[m]<<(2*m);int w=(mpz_sizeinbase(total.get_mpz_t(),2)+7)/8,bits=8*w;Z bp=pack(binrow(2*m),w),p;vector<I> tilt(end);vector<I> margin(end,I(1)<<120);vector<long long> maxr(end,0);vector<bool> pass(end,true);for(int lag=0;lag<=32;lag++){int a=m-lag;p=pack(P[a],w);for(int i=a+1;i<=m;i++)p=jump(p,2*(i&-i),bits);Z massq=zm[a]*powz(znum+zden,2*m);for(int i=a+1;i<=m;i++)massq*=zg[i];
 Z norm=massq*weights[0]/powz(zden,D+2*m-1);if(norm<weights[0])abort();
 Z packedq=p*bp;vector<unsigned char> buf((size_t)w*(D+2*m));if(mpz_sizeinbase(packedq.get_mpz_t(),2)>8ULL*buf.size())abort();size_t actual;mpz_export(buf.data(),&actual,-1,1,0,0,packedq.get_mpz_t());if(actual>buf.size())abort();vector<I> ar(end+5);Z raw;
 for(int j=begin;j<end+5;j++){int ix=center-2+j;if(ix>=0&&ix<D+2*m){mpz_import(raw.get_mpz_t(),w,-1,1,0,0,buf.data()+(size_t)ix*w);Z z=raw*weights[ix]*SZ/norm;if(z>SZ)abort();ar[j]=toI(z);}}
 I errB=ceilq(DEN*e0,1000000000000LL),err2=ceilq(DEN*e2,1000000000000LL);
 for(int j=begin;j<end;j++){if(!pass[j])continue;for(int i=0;i<6;i++){I b=0,d=0,s=0;for(int l=0;l<6;l++){I x=ar[j+l];b+=x*W[i][0][l];d+=x*W[i][1][l];s+=x*W[i][2][l];}if(lag==0&&i==0){if(b<=0){pass[j]=false;break;}tilt[j]=floorq(Q*d,b);}I t=tilt[j];if(iabs(t)>10*Q){pass[j]=false;break;}if(b<=errB){pass[j]=false;break;}I slack=2*t*Q*d-t*t*b-Q*Q*s-(Q*Q*err2+t*t*errB);I bh=b+errB;if(slack<ceilq(bh*Q*Q,100)){pass[j]=false;break;}margin[j]=min(margin[j],floorq(slack,bh));I rr=ceilq(1000*(iabs(s)+err2),b-errB);if(rr>1000000){pass[j]=false;break;}maxr[j]=max(maxr[j],(long long)rr);maxT=max(maxT,iabs(t));controls++;}}}
 int good=begin;while(good<end&&pass[good])good++;if(good<maxall){maxall=good;maxall_m=m;cerr<<"new min "<<m<<" "<<good<<" / "<<N<<" = "<<double(good)/N<<" normfails "<<normfails<<endl;}for(int j=begin;j<good;j++){if(margin[j]<minmarg){minmarg=margin[j];worstM=m;worstI=j;}maxR=max(maxR,maxr[j]);}if(m%16==0)cerr<<"progress "<<m<<" good "<<good<<" controls "<<controls<<" normfails "<<normfails<<endl;
 }
 if(maxall!=end||controls!=1LL*(stopM-startM)*(end-begin)*198||minmarg<13*Q*Q/10||maxR>100000) return 2;
 cout<<"N "<<N<<" maxall "<<maxall<<" worst_m "<<maxall_m<<" controls "<<controls<<" normfails "<<normfails<<" min_marg "<<str(minmarg)<<" worstM "<<worstM<<" worstI "<<worstI<<" maxR "<<maxR<<" maxT "<<str(maxT)<<endl;
}

```

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3243 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
