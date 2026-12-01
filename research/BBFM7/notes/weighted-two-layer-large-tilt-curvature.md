# Full large-tilt curvature via an angular change of measure

Root #1; task #263; claim 7305209912. Refs #158, #228, #292, #308,
#347, #353, #397, #406, #410. Base #347 head
716c4f51ba91b9bd7808d10e0b680da4a2af3753, Research run 46575259112
success. No protected or pre-existing source edits relative to this
base. The new proof replaces the stratified good/bad path argument
rather than further refining its numerical cutoffs. #308 controls the
whole unweighted Fourier modulus; it does not control the weighted
signed phase error. The two-layer change of measure below is the
essential difference.

## 1. Full mathematical candidate, not a verified Lean endpoint

Let P=numB(2m), 0<z<=1/3, N=m*z, m>=2048, N>=49.
With w_i=2^i, m_i=floor(m/w_i), x_i=z^w_i,
p_i=x_i/(1+x_i), v_i=p_i*(1-p_i), define

    mu = sum 2*m_i*w_i*p_i
    V  = sum 2*m_i*w_i^2*v_i
    h_j = P[j]*z^j/P(z).

For every integer k>=1 with k=mu-1, the new mathematical bound is

    pi*V*sqrt(V)*(2*h_k-h_(k-1)-h_(k+1))
      >= 2029937791779841521/20000000000000000000 > 1/10.

In particular strict log-concavity of the literal source follows by
AM-GM and cancellation of the tilt factors. This covers the ENTIRE
large-tilt domain required by #397, including the bounded bands
previously covered by #158/#353 and the entire unbounded band of
#397. There are only 80 continuous cells (10 count slabs x 8 z
intervals), no upper cutoff in m and no assumptions on prior LC/PC.
This is a mathematical argument with a fully reproduced external
rational certificate. It is NOT an accepted Lean source theorem:
the new Lean candidates formalize the change of measure and actual
root/normalizer payments and attempt the closed scalar replay.
The all-depth transport, retained damping and integration soundness
must still be connected in Lean. See section 8.

## 2. Exact dependent path law and change of measure

Use the literal dyadic path expansion of #176/#240/#347 and the
source Fourier identity of #410. Write l_i=m_i-j_i, where
0<=j_i<=m_i and j_(i+1)<=floor(j_i/2). The path polynomial has
2(m_i-l_i) independent Bernoulli factors at stride w_i and l_i
at stride 2*w_i. Conditional on a path the bits are independent;
the lags are NOT independent. The normalized path law has weights

    prod_i r_i^l_i,   r_i=(1+x_i^2)/(1+x_i)^2=1-2*v_i.

For any positive s_i, reweight the actual law by W=prod_i s_i^l_i.
Its new normalizer is Z=E W, and its new probability law is exactly
the same finite constrained path set with ratios R_i=r_i*s_i.
For every arbitrary payoff F, not just an additive lag statistic,

    E[W F]/Z = sum_{paths} F prod_i R_i^l_i /
                             sum_{paths} prod_i R_i^l_i.

This is a literal identity, proved by multiplying the existing
path weights, or by the recursive pathPay_reweight theorem.
At each conditional step with the previous prefix fixed, increasing
the current lag restricts the remaining allowed prefixes. All
suffix weights are positive. Thus the modified excess law above
its minimum lag still satisfies W(e+1)<=R_i W(e), with zero
padding. This argument is valid even when the reweighting depends
on the remaining levels; it is NOT the assertion that the old
conditional distribution is simply multiplied by s_i^e with its
old completion factor. The new suffix completion factor is used.
The new Lean declarations actual_reweighted_payoff,
actual_reweighted_normalizer, modifiedExcess_step and pathPay_root
express these exact facts.

Let a be the low-arc cutoff (selected below), and let the first
one or two levels be eligible for weighting, only if w_i*a<=1.
At the eligible levels put

    c_i=(1-(w_i*a/2)^2/6)^2,
    c'_i=(1-(w_i*a)^2/6)^2,
    B_i=w_i^2*max(0,v_i*c_i-2*v_(i+1)*c'_i),
    u_i >= a^2*B_i/(2*v_i),  0<=u_i<1,
    s_i=1/(1-u_i*(1-r_i)),   K_i=1/(1-u_i).

Use s_i=K_i=1 at unweighted levels. The u_i are chosen once for
the full cell. For every 0<=theta<=a, exp(B_i*theta^2)<=s_i:
exp(t)<=1/(1-t) for 0<=t<1 follows from the exp tangent inequality.
The actual angular loss is therefore paid by W. This is a positive
weight on the actual path law, not a new Fourier phase.

## 3. Actual normalization and signed moments

The conditional excess e_i has geometric ratio r_i before the
change of measure and ratio R_i after it. For ratio r and s>=1,
rs<1, the finite affine geometric test gives

    E[s^e | prefix] <= (1-r)/(1-r*s).

The minimum lag of the first child is at most l_0+1
(in fact at most (l_0+1)/2). Hence, with only s0,s1 possibly >1,

    Z=E[s0^l0*s1^l1]
       <= s1 * (1-r1)/(1-r1*s1) * (1-r0)/(1-r0*s0*s1).

No independence or independent root/child Jensen estimate was
used. This is the Lean candidate actual_two_layer_mgf on the
literal jointExpect, with the child cap loss included.

If R=r/(1-u*(1-r)), K=1/(1-u), then

    R/(1-R) = K*r/(1-r),
    (1+R)/(1-R) <= K*(1+r)/(1-r),
    R*(1+R)/(1-R)^2 <= K^2*r*(1+r)/(1-r)^2.

The finite geometric moments satisfy
E e <= R/(1-R), E e^2 <= R(1+R)/(1-R)^2, and the crucial
relative bound (1-R)E e^2 <= (1+R)E e. These follow from
the affine test of #207/#292 (apply the shift to e and e(e-1)).
For alpha=2(p_0-p_1), exact algebra gives

    alpha*r0=(1-r0)*(1-2*p0),
    alpha*(1+r0)<=2*(1-r0).

The second inequality follows from
(1-2*p0)*(1+r0)-2*r0=-2*p0*(p0+r0)<=0.
Keeping the negative linear term rather than separately bounding
all terms of the square yields under the REWEIGHTED law

    E_*[alpha*l0] <= K0,
    E_*[(alpha*l0-1)^2]
       <= 1+2*(K0-1)*K0 = 1+2*u0*K0^2.

This is actual_weighted_root_square, whose statement is on the
original jointExpect with W on both sides; the modified completion
factor has been connected by pathPay_root.

For all z<=1/3 one has p_i<=1/4. The algebraic identity
2(1-p)^2-r(1+r)=2p*(1-2p*(1+(1-p)^2))>=0 and r<=1-p
give sharper uniform scaled-excess bounds than #158:

    E_*[p_i e_i | past] <= K_i/2,
    ||p_i e_i||_(2,*) <= (3/4)*K_i

(the square is <=K_i^2/2). By l_i<=(l_(i-1)+1)/2+e_i,
the actual normalized first and second norm bounds obey

    L1_0=K0/2, L2_0=3*K0/4,
    L1_i=K_i/2+p_i/2+A_i L1_(i-1),
    L2_i=3*K_i/4+p_i/2+A_i L2_(i-1),
    A_i=p_i/(2*p_(i-1)).

These recurrences use conditional expectations and Minkowski on
one reweighted law. A_i<=1/5, p_i/2<=1/20 for i>=1;
after the two weighted levels K_i=1. The explicit first six
computed L1<=3/2, L2<=7/4 bounds propagate to all later levels:
1/2+1/20+(1/5)*(3/2)<=3/2 and
3/4+1/20+(1/5)*(7/4)<=7/4. For any cell lower N0,
the deterministic cap p_i*l_i<=m*z^w_i/w_i gives

    ||p_i*l_i||_(2,*)/sqrt(N)
       <= min(L2_i/sqrt(N0), sqrt(L2_i*z^(w_i-1)/w_i)).

Here E_* X^2<=cap*E_* X and E_* X<=L2_i. This is the same
law after angular reweighting, not an unweighted estimate
incorrectly substituted into a weighted integral.

Let delta=mu_J-k=1-sum_i 2*w_i*(p_i-p_(i+1))*l_i and
V_J-V=sum_i w_i^2*(4*v_(i+1)-2*v_i)*l_i. The above estimates
give D>=||delta||_(2,*)/sqrt(N), DV>=E_*|V_J-V|/N, using

    D <= bound sqrt(1+2*u0*K0^2)/sqrt(N0)
           + sum_{i>=1} 2*w_i*(1-p_(i+1)/p_i)*
             min(L2_i/sqrt(N0),sqrt(L2_i*z^(w_i-1)/w_i)),
    DV <= bound sum_i w_i^2*abs(2*(1-p_i)-4*v_(i+1)/p_i)*
             min(L1_i/N0,z^(w_i-1)/w_i).

The displayed right sides are upper budgets for D and DV;
the checker rounds each toward the safe side. The normalization
Z is bounded by K1/den0/den1, where
den0=1-u0-u1*upper(v1/v0), den1=1-2*u1*upper(v1).
Indeed (1-r0)/(1-r0*s0*s1)<=1/den0 from
(1-u0*(1-r0))*(1-u1*(1-r1))-r0 >= (1-r0)*den0.
Both denominators are explicitly positive in each accepted cell.

## 4. Retained damping and Gaussian comparison

For each actual group of two unit-stride-w bits or one merged
stride-2w bit, the product of the relevant actual, real-part,
or Gaussian factors has damping at least the corresponding
exponent

    v_i*w_i^2*c_i*theta^2    or    2*v_(i+1)*w_i^2*c'_i*theta^2

in the sense that the modulus is at most exp(-exponent), whenever
w_i*a<=2. This follows from
|phi|<=exp(-v*(1-cos(w*theta))) and sin(t)>=t*(1-t^2/6)
for 0<=t<=2. The Gaussian factors satisfy the same bound because
1-cos(t)<=t^2/2. At most two omitted factors destroy at most
two groups at any level, so subtract at most two full groups
per retained level. At an eligible weighted level, keep the full
unmerged reference reward and pay the difference B_i*l_i*theta^2
by the change of measure. At an unweighted retained level, use the
minimum of the two group rewards. Discard all levels w_i*a>2.
With m_i>=m/w_i-1 and m>=M=max(2048,N0/z_upper), the retained
reserve is at least

    N*theta^2 * sum_retained w_i*(1-3*w_i/M)_+
      * (v_i/z*c_i)                         [weighted]
    or  * min(v_i/z*c_i,2*v_(i+1)/z*c'_i)     [unweighted].

Use its interval lower bound Rlo, and V<=vu*N. Thus the actual
retained product with up to two omissions is at most
exp(-d*V*theta^2)*W with d=Rlo/vu (rounded down).
The reference Gaussian itself satisfies this bound: d*V<=
N*Rlo<=V/2 because every reward is at most its unmerged
reference variance contribution. The conditional Gaussian product
also satisfies it by the retained zero-omission bound.

Use the already verified finite product comparison
common_damping_centered_error/bernoulli_centered_error in #410
(with B3=sum v(1-2v)w^3, B4=sum v*w^4 for actual bits).
For every supported path the absolute difference from the
unshifted conditional Gaussian is bounded by

    exp(-d*V*theta^2)*W *
      [B4*theta^4/24+(|delta*theta|+B3*theta^3/6)^2/2].

For variance replacement, use |exp(-x)-exp(-y)|<=
|x-y|*max(exp(-x),exp(-y)) for nonnegative x,y (exp tangent).
Both Gaussian ends have the same W-weighted reserve, so the
additional term is |V_J-V|*theta^2/2 inside the bracket.
Average the entire bound under the original law by E[W F]=Z E_*F.
With J3>=B3/N, J4>=B4/N, Cauchy-Schwarz for E_*|delta|,
and vl*N<=V<=vu*N, the normalized integrated low-arc curvature
error after s=theta*sqrt(V) is at most

    Z*[ (D^2+DV)/(2*vl)*I(d,4)
       +(D*J3/(6*sqrt(N0))+J4/(24*N0))/vl^2*I(d,6)
       +J3^2/(72*vl^3*N0)*I(d,8) ],

where I(d,r)=integral_0^infty s^r exp(-d*s^2) ds.
This comparison never uses any good/bad event or independent-lag
premise. In particular there is no additive bad-path tail to
transport or finite row-specific sampling premise.

For B3,B4, use group maxima divided by N:
sum w_i^2*max(2*(v_i/z)*(1-2*v_i),8*(v_(i+1)/z)*(1-2*v_(i+1)))
and sum w_i^3*max(2*v_i/z,16*v_(i+1)/z).
The reference variance is bounded between
sum 2*w_i*(v_i/z)*(1-w_i/M) and sum 2*w_i*(v_i/z).
Only the first six strides 1,2,4,8,16,32 are computed. Omitted
strides w>=64 contribute at most 16*2*64^3*3^-63 to each of
J3,J4,DV,vu; the ratios of consecutive dyadic terms are <1/2.
The norm tail for D is <=4*sqrt((7/4)*64*3^-63).
All these are <10^-12, checked exactly in the reproducer.
For DV use |2(1-p_i)-4*v_(i+1)/p_i|<=6 and the deterministic cap.

## 5. High arc without a path split

For theta in [a,pi] put Mtheta=min(3/2,2*(1-cos(theta))).
The modulus of each root pair is <=1-v0*Mtheta. All other
factors have modulus <=1. Thus from the same literal root MGF
with t=1/(1-v0*Mtheta) and r0=1-2*v0,

    |normalized Fourier| <= (1-v0*Mtheta)^m *
       (1-r0)/(1-r0*t)
      <= 4*exp(-m*v0*Mtheta).

This holds also when root lag=m. It is a full-family bound,
not a bound for a restricted bad-event transform. Since a<=1,
Mtheta>=a^2*(1-a^2/12) by monotonicity of cos on [0,pi]
and its fourth-order bound. Hence the high-arc curvature
integral after rescaling costs at most
4*exp(-c*N)*(pi*sqrt(vu*N))^3/3,
where c=a^2*(1-a^2/12)/(1+z_upper)^2, rounded down.
If c*N0>=2, the expression N^(3/2)*exp(-c*N) is bounded by
its value at N0: (N/N0)^2<=exp(2*(N-N0)/N0) by the exp
tangent. There is no upper N endpoint in this argument.

The reference Gaussian curvature integral on the half-line is
g=sqrt(pi/2)>6/5. Its omitted tail from
s0=a*sqrt(vl*N0) is bounded by
TG(1/2,s0,2) using s^2>=s0^2+2*s0*(s-s0).
The lattice multiplier error follows from
0<=theta^2-2*(1-cos(theta))<=theta^4/12; the normalized
reference charge is I(1/2,4)/(12*V)=g/(4*V)<1/(2*vl*N0).
Thus the final lower bound is precisely 6/5 minus the low error,
high volume, Gaussian tail and lattice charge implemented below.
Fourier inversion gives pi*V*sqrt(V)*Delta h(k). Since h_j>=0,
a positive signed second difference implies strict source Turan.

## 6. Continuous coverage and exact rational certificate

Count bands are [49,64],[64,96],[96,128],[128,192],[192,256],
[256,384],[384,512],[512,768],[768,1024],[1024,infinity).
For each finite band upper U, z<=min(1/3,U/2048) by m>=2048.
The unbounded band uses z<=1/3. Eight equal CLOSED z intervals
cover each range, including all endpoints (the actual parameter
z is positive; z=0 is only a safe interval endpoint).
Each bound uses N>=N0 and the z interval, not a discrete sample.
For every accepted interval, all arithmetic is outward rational.
The selectors choose cutoffs and whether to reweight the second
level; they do not supply external acceptance values.

For completeness, for x=z^w the ratios p_(i+1)/p_i =
x*(1+x)/(1+x*x) are monotone on [0,1] (derivative numerator
1+2*x-x*x>=0). The ratio v_(i+1)/v_i equals
x*(1+x)^2/(1+x*x)^2. The ratio v_(i+1)/p_i is
x*(1+x)/(1+x*x)^2. The checker takes numerator and denominator
endpoints in the proper directions, not monotonicity assumptions
about those last two ratios. It likewise bounds v/z by
z^(w-1)/(1+z^w)^2. The absolute variance coefficient is bounded
at the two extreme corners; p and v bounds are valid because
p<=1/4, and p*(1-p) is increasing there.

Independent exact Python output (lower margins by count band):

    49:   11880736311912455653/10^20
    64:   32062368667276553187/10^20
    96:   54390608705373804271/10^20
    128:  47338781501882089799/10^20
    192:  46430752707582131261/10^20
    256:  13859781459555316361/50000000000000000000
    384:  9587799107884002971/50000000000000000000
    512:  2029937791779841521/20000000000000000000
    768:  44296888263410380971/10^20
    1024: 32822316890233758441/50000000000000000000

All 80 accepted, minimum >1/10. These are normalized mathematical
curvature lower budgets, not observed coefficient samples.

## 7. Reproducer (executed)

All acceptance is exact Fraction and integer square-root arithmetic.
Floor/ceil to grid 10^20, pi<22/7, reciprocal Taylor lower sums
for exp with nonnegative argument, and outward repeated squaring.
The x>=64 bound uses exp(1)>27/10. Float is used only in printing.

```python
from fractions import Fraction as F
from math import isqrt, comb, factorial
from functools import lru_cache
Q=10**20
pad=F(1,10**12)
def lo(x):
 x=F(x);return F(x.numerator*Q//x.denominator,Q)
def hi(x):return -lo(-x)
def sl(x):
 x=F(x);assert x>=0;return F(isqrt(x.numerator*Q*Q//x.denominator),Q)
def su(x):return sl(x)+F(1,Q)
@lru_cache(None)
def ex(x):
 x=F(x);assert x>=0
 if x>=64:return hi(F(10,27)**min(100,int(x)))
 k=0
 while x>1:x/=2;k+=1
 v=t=F(1)
 for j in range(1,25):t*=x/j;v+=t
 v=hi(1/v)
 for _ in range(k):v=hi(v*v)
 return v
@lru_cache(None)
def I(d,r):
 assert d>0 and r%2==0
 v=su(F(22,7)/(4*d))
 for j in range(2,r+1,2):v=hi(v*(j-1)/(2*d))
 return v
@lru_cache(None)
def TG(d,a,r):
 assert d>0 and a>0
 return hi(ex(d*a*a)*sum(comb(r,j)*factorial(j)*a**(r-j)/(2*d*a)**(j+1) for j in range(r+1)))
def volume(c,N,vu):
 assert c*N>=2
 return hi(4*ex(c*N)*(F(22,7)*su(vu*N))**3/3)
def rows(zl,zu):
 out=[]
 for w in [1,2,4,8,16,32]:
  x,y=zl**w,zu**w
  p,P=lo(x/(1+x)),hi(y/(1+y));q,Q=lo(x*x/(1+x*x)),hi(y*y/(1+y*y))
  v,V=lo(p*(1-p)),hi(P*(1-P));u,U=lo(q*(1-q)),hi(Q*(1-Q))
  a,A=lo(zl**(w-1)/(1+y)**2),hi(zu**(w-1)/(1+x)**2)
  b,B=lo(zl**(2*w-1)/(1+y*y)**2),hi(zu**(2*w-1)/(1+x*x)**2)
  Rlo,Rhi=lo(x*(1+x)**2/(1+y*y)**2),hi(y*(1+y)**2/(1+x*x)**2)
  out.append((w,p,P,q,Q,v,V,u,U,a,A,b,B,Rlo,Rhi))
 return out
def cell(N,zl,zu,a,weighted):
 M=max(F(2048),N/zu);rs=rows(zl,zu)
 vl=lo(sum(2*w*al*(1-w/M) for w,p,P,q,Q,v,V,u,U,al,A,bl,B,Rlo,Rhi in rs))
 vu=hi(sum(2*w*A for w,p,P,q,Q,v,V,u,U,al,A,bl,B,Rlo,Rhi in rs)+pad)
 assert vl>0
 Us=[]
 for i,row in enumerate(rs):
  w=row[0];Rlo=row[-2]
  if i<weighted and w*a<=1:
   Us.append(hi((w*a)**2/2*max(0,(1-(w*a/2)**2/6)**2-2*Rlo*(1-(w*a)**2/6)**2)))
  else:Us.append(F(0))
 u0,u1=Us[:2];K0=hi(1/(1-u0));K1=hi(1/(1-u1))
 den0=1-u0-u1*rs[0][-1];den1=1-2*u1*rs[1][6]
 if min(den0,den1)<=0:return F(-1)
 K=hi(K1/den0/den1)
 D=hi(su(1+2*u0*K0*K0)/sl(N));DV=F(0);J3=J4=pad
 L1=hi(K0/2);L2=hi(F(3,4)*K0)
 for i,(w,p,P,q,Q,v,V,u,U,al,A,bl,B,Rlo,Rhi) in enumerate(rs):
  if i:
   x=zu**(w//2);rho=hi(x*(1+x)/(2*(1+x*x)));ki=hi(1/(1-Us[i]));L1=hi(ki/2+P/2+rho*L1);L2=hi(F(3,4)*ki+P/2+rho*L2)
   rat=lo(zl**w*(1+zl**w)/(1+zl**(2*w)))
   D+=hi(2*w*(1-rat)*min(hi(L2/sl(N)),su(L2*zu**(w-1)/w)))
  assert L1<=F(3,2) and L2<=F(7,4)
  rrlo=lo(zl**w*(1+zl**w)/(1+zu**(2*w))**2)
  rrhi=hi(zu**w*(1+zu**w)/(1+zl**(2*w))**2)
  DV+=hi(w*w*max(abs(2*(1-P)-4*rrhi),abs(2*(1-p)-4*rrlo))*min(L1/N,zu**(w-1)/w))
  J3+=hi(w*w*max(2*A*(1-2*v),8*B*(1-2*u)))
  J4+=hi(w**3*max(2*A,16*B))
 D+=pad;DV+=pad
 damp=F(0)
 for i,(w,p,P,q,Q,v,V,u,U,al,A,bl,B,Rlo,Rhi) in enumerate(rs):
  if w*a<=2:
   base=al*(1-(w*a/2)**2/6)**2
   if not(i<weighted and w*a<=1):base=min(base,2*bl*(1-(w*a)**2/6)**2)
   damp+=w*max(0,1-3*w/M)*base
 d=lo(damp/vu);s0=lo(a*sl(vl*N));assert d>0 and s0>0
 err=hi(K*((D*D+DV)/(2*vl)*I(d,4)+(D*J3/(6*sl(N))+J4/(24*N))/(vl*vl)*I(d,6)+J3*J3/(72*vl**3*N)*I(d,8)))
 c=lo(a*a*(1-a*a/12)/(1+zu)**2)
 if c*N<2:return F(-1)
 tail=volume(c,N,vu)+TG(F(1,2),s0,2)+hi(1/(2*vl*N))
 return lo(F(6,5)-err-tail)
def main():
 assert 16*F(7,4)*64*F(1,3)**63<pad**2
 assert 16*2*64**3*F(1,3)**63<pad
 assert 2*F(1,3)**64<F(1,4)
 ns=[49,64,96,128,192,256,384,512,768,1024]
 aa=[F(3,16),F(1,4),F(5,16),F(3,8),F(7,16),F(1,2),F(5,8),F(3,4),F(7,8),F(1)]
 worst=F(10);sel=[]
 for i,N in enumerate(ns):
  zmax=min(F(1,3),F(ns[i+1],2048)) if i+1<len(ns) else F(1,3)
  margins=[];chosen=[]
  for j in range(8):
   zl,zu=j*zmax/8,(j+1)*zmax/8
   e,a,w=max((cell(F(N),zl,zu,a,w),a,w) for a in aa for w in [1,2])
   assert e>0,(i,j,e,a,w)
   margins.append(e);chosen.append((int(16*a),w))
  e=min(margins);worst=min(e,worst);sel.append(chosen)
  print(N,'min',e,float(e),'choices',chosen,flush=True)
 print('cells',len(ns)*8,'minimum',worst,float(worst))
 print('selectors',sel)
 assert worst>F(1,10)
if __name__=='__main__':main()
```


## 8. Verification boundary and next exact goal

Local environment has no Lean/Lake/gh and direct git DNS fails.
The required local check_research.py --base origin/main could not
run. The GitHub connector was used for the board, branch and commits.
The new Lean files are UNCOMPILED candidates, including the
80 closed decide +kernel replay attempts. No external Python
acceptance result is used as an axiom or proof shortcut.
Do not treat helper/replay-only green CI as proof of the full
large-tilt source curvature theorem.

New Lean candidate declarations:
- BBFM7WeightedRootCurvature.lean: actual_pathPay,
  actual_reweighted_payoff, actual_reweighted_normalizer,
  modifiedExcess_step, conditional_excess_mgf, actual_two_layer_mgf,
  modified_centered_square.
- BBFM7WeightedRootMoment.lean: pathPay_root, ratio_inflation,
  actual_weighted_root_square.
- BBFM7WeightedLargeTiltReplay.lean: actual rational evaluator
  and all_cells_accepted (closed proof attempt).

Next: exact-head Research CI, independent review. Complete the
normalized modified-law all-depth L1/L2 recurrence, literal
two-layer retained damping and variance comparison of sections
3--4 using the verified #410 bit list and finite product theorems,
prove all directed scalar enclosures and continuous slab
soundness, and invoke exact Fourier integration to obtain the
unconditional source theorem in section 1. In particular do not
assume the pointwise weighted damping or the new weighted
moments in a purported final theorem. This eliminates the old
stratification route at the mathematical level, not the need
for a kernel-verified literal analytic endpoint. Do not merge
before exact-head audit, and keep #263/#228 and root #1 open.
