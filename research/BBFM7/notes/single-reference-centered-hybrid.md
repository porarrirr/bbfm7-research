# Single-reference centered merge telescope: a cell-free large-tilt proof

Refs #1, #228, #397, #410, #442–#445. Claim 7305444748.
Base exact verified #410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6
(Research run 46587606637). This is an independent alternative to the
conditional-Gaussian-mixture, signed-error and discrete binomial routes.
It does not require their unverified interval or all-cell hypotheses.

## Mathematical result (paper proof, not yet full Lean acceptance)

For the literal P = numB(2m), put z in (0,1/3], N=mz, and let
mu=refMean and V=refVariance at the exhausting depth d=log2(m)+1.
If N>=8192 and integer k>=1 satisfies k=mu-1, then
\[
 N^{3/2}\int_0^\pi 2(1-\cos\theta)\,
       \operatorname{phase}(P,z,k,\theta)\,d\theta > 1/100.
\]
Thus the coefficient inequality is strict, by exact Fourier inversion,
AM-GM on the three nonnegative tilted coefficients, and detilting.
This replaces the unbounded N>=8192 part of the 32-cell #397 large-tilt
certificate by **one analytic argument, no parameter mesh, no floating
point, no independent actual lags, and no pathwise variance reserve**.
The remaining 49<=N<8192 strip and moderate region are not covered.

The key new ingredient is a centered hybrid telescope, not a sharper
conditional Gaussian estimate. All actual paths compare to one
deterministic zero-lag reference product. The random Gaussian variance
and the difficult mixed conditional phase/third-moment term disappear.

## 1. Exact centered merge

Write w_i=2^i, M_i=floor(m/w_i), u_i=z^{w_i}, p_i=u_i/(1+u_i),
v_i=p_i(1-p_i), and L_i for the actual supported path's lag at level i.
Use the literal jointExpect, with L_i<=M_i. Conditional on the full path,
the normalized characteristic function is the product of the actual
original and merged Bernoulli bits (BBFM7ActualCenteredBits), NOT a
product of the lag marginals.

For p in [0,1] let
b_p(t)=(1-p)e^{-ipt}+pe^{i(1-p)t}. Then |b_p(t)|<=exp(-p(1-p)(1-cos t))<=1.
Also
\[
 |b_p(t)-1|\le p(1-p)t^2 .
\]
Indeed the real part of 1-b is between 0 and v*t²/2 by the cosine
quadratic bound; the imaginary part is at most v*t²/2 in absolute
value, because the linear terms cancel exactly and
|sin x-x|<=x²/2 for all real x. For |x|<=3 use |x|³/6; for
|x|>=3 use 1+|x|<=x²/2. Sum the two component bounds.

At tilt u the two-original-bit centered factor is A=b_p(t)^2 and
the merged factor is B=b_q(2t), q=u²/(1+u²). Both contract.
As already observed independently in #445, 4v(u²)<=2v(u) for
u<=1/3, where v(u)=u/(1+u)^2: cross multiply
2u(1+u)^2 <= (1+u²)^2, using
1-2u-2u²-2u³+u⁴ >= 1-2/3-2/9-2/27>0.
Consequently
\[
 |B-A| \le |B-1|+|A-1|\le 4v(u)t^2.
\]
(The proof deliberately uses the easy component norm bound rather
than requiring a sharp complex Taylor integral.)

## 2. Root-retained hybrid comparison

Let C_L be the product over levels of
A_i^{M_i-L_i} B_i^{L_i}, where t_i=w_i theta; let C_0 be the same
centered product with all L_i=0. Telescoping contractive factors
gives
\[
 |C_L-C_0| \le |A_0|^{m-L_0}
       4\theta^2 \sum_i w_i^2 v_i L_i .
\]
To see this, first extract A_0^{m-L_0} from BOTH products; the
remaining root factors are B_0^{L_0} and A_0^{L_0}. For contractions
|a^n-b^n|<=n|a-b|. The deeper levels use the same telescope,
without a root prefactor. The difference is also at most 2.
The centered-to-original phase is exact:
\[
 \operatorname{phase}(P,z,k,\theta)=
 E\Re(e^{i\Delta_L\theta}C_L),\qquad
 \Delta_L=1-\sum_i 2w_i(p_i-p_{i+1})L_i.
\]
This follows from actual_mean and the literal jointPhase identity;
there is no distributional approximation in Delta.

Now approximate C_0 (only this one fixed product) by
G=exp(-V theta²/2). For a single reference bit, the existing signed
real fourth and imaginary cubic inequalities give
\[
 |b_p(t)-e^{-v t^2/2}|\le v(|t|^3/6+t^4/24).
\]
Every hybrid between these two reference products retains all
but at most ONE of the 2m root bit dampers, since the Gaussian
substitute has the same damping upper bound. Thus
\[
 |C_0-G|\le
 e^{-(2m-1)v_0(1-\cos\theta)}
 (B_3|\theta|^3/6+B_4\theta^4/24),\quad
 B_j=2\sum_i M_i w_i^j v_i .
\]
Crucially the Taylor error is not multiplied by a conditional phase
norm. Multiplying by exp(i Delta theta) does not change the norm.
Using cos x>=1-x²/2 and taking the expectation on the actual law
gives the unconditional pointwise bound
\[
 \operatorname{phase}\ge G(1-\theta^2 E\Delta_L^2/2)
 - E\min(2,e^{-2(m-L_0)v_0(1-\cos\theta)}
                   4\theta^2\sum_i w_i^2v_i L_i)
 - |C_0-G|_{\mathrm{bound}}.
\]
No lower bound on the conditional variance, no signed Gaussian
mixture, and no numerical soundness premise is present.

## 3. Uniform literal lag moments (all depths, unbounded m)

The existing literal laws give E[p_i L_i]<=3/2 and
||p_i L_i||_2<=7/4 (AllTiltDisplacement.actual_scaled_lag_moments,
joint_marginal). The exact capacity bound gives
p_i L_i<=m z^{w_i}/w_i; hence for any C>=||p_i L_i||_2,
\[
 ||p_i L_i||_2/\sqrt N \le
 \min(C/\sqrt N,\sqrt{C\,3^{-(w_i-1)}/w_i}).
\]
This uses E[X²]<=capacity E[X]<=capacity ||X||_2.
No independence of lags.

For the first moments use tighter scalars. At the root the normalized
excess law has adjacent ratio rho=1-2v_0, so E[p_0 L_0]<=1/2:
p*rho/(1-rho)=(1-2p+2p²)/(2(1-p))<=1/2 for p<=1/2.
For i=1 the existing child payment has A=p(u²)/(2p(u))<=2/9
and B=p(u²)/2<=1/20. Applying it with the preceding E<=3/2 gives
E[p_1 L_1]<=9/10. For i>=2 the parent tilt is <=1/9; A<=5/81,
B<=1/162, giving E[p_i L_i]<=5/8.

For the second moments, actual_large_stride_square gives the
norm upper 7/8+(45/32)u+u²/2 with parent tilt u.
Thus C_0=7/4, C_1=3/2, C_i=9/8 for i>=2 are valid
(here C_i denotes a norm bound, not a characteristic product).

By Minkowski on the actual finite probability law, p_i>=p_{i+1}
and N>=8192 (sqrt N>=90),
\[
 \frac{||\Delta_L||_2}{\sqrt N}
 \le \frac{1+2(7/4)+4(3/2)+8(9/8)}{90}
      +2\sqrt{(9/8)8/3^7}
      +\sum_{w=16,32,\dots}2\sqrt{(7/4)w3^{-(w-1)}}
 < 9/25 .
\]
The w=8 term is <13/100. The terms starting at w=16 have
successive ratio sqrt(2/3^w)<1/2; their sum is <3/500
(by squaring the first term bound). Terms absent from a finite
depth only improve the bound. This proves E Delta²/N < (9/25)².

The normalized merge charge satisfies
\[
 J=\frac4N E\sum_i w_i^2 v_i L_i
 \le \frac{4(1/2+4(9/10)+16(5/8))}{8192}
       +\frac{32}{3^7}+\frac{128}{3^{15}}
 < 11/500 .
\]
For w>=8 use v_i<=p_i and the capacity bound; sum w>=16
by the ratio 2/3^w<1/2. All statements cover the *entire*
unbounded count half-line rather than an upper row cutoff.

## 4. Reference moment and root damping constants

The reference variance satisfies 9N/8<=V<=3N. The lower bound
is just the original root 2m*v_0. For the upper bound use
(1+z)^(-2)<=1-(21/16)z on [0,1/3] (multiply by (1+z)^2,
then the difference is z*(11/16-13z/8-21z²/16)>=0).
The w=2 contribution to V/(2N) is <=2z; w=4 is <=4/27;
sum w>=8 by ratio <=1/2, at most 16/3^7. Thus the upper
is <=2*(1+11/48+4/27+16/3^7)<3.

Using M_i<=m/w_i and v_i<=z^{w_i},
B_3/N<=2*(1+4/3+16/27+128/3^7)<6 and
B_4/N<=2*(1+8/3+64/27+1024/3^7)<14.
The ratios in the two tail sums are 4/3^w and 8/3^w,
both <=1/2 for w>=8.

Call L_0<=m/8 good. The literal geometric root tail gives
Pr(bad)<=rho^{floor(m/8)+1}<=exp(-m v_0/4)<=exp(-9N/64).
For 0<=theta<=1/2, 1-cos theta>=47 theta²/96
by cos_fourth_upper. On good paths the root hybrid
damping is <=exp(-(12/25)N theta²), since
(7/4)*(9/16)*(47/96)>12/25.
The reference Taylor damping is <=exp(-(27/50)N theta²):
m>=24576 implies 2m-1>=(199/100)m and
(199/100)*(9/16)*(47/96)>27/50.
For theta in [1/2,pi], monotonicity of cos gives
1-cos theta>=47/384; the good-path characteristic
modulus is <=exp(-N/10); adding the bad mass yields
|phase|<=2exp(-N/10). This bound needs no separate
high-arc certificate.

## 5. Exact integrated positive margin

Use 0<=2(1-cos theta)<=theta² and
2(1-cos theta)>=theta²-theta^4/12 for the positive
Gaussian main term. For the negative terms use theta².
Set s=sqrt(N)*theta and I_r(a)=int_0^infinity s^r exp(-a s²)ds.
The full positive Gaussian integral minus the full phase-square
payment, in N^(3/2) units, is exactly
\[
 \sqrt{\pi/2}(N/V)^{3/2}
 \big(1-3E\Delta_L^2/(2V)\big)
 \ge (8/35)\big(1-(4/3)(9/25)^2\big).
\]
Use sqrt(pi/2)>6/5, sqrt(3)<7/4, and the variance bounds.
The merge error is <= (11/500) I_4(12/25) <= (11/500)*(43/10).
The reference Taylor error is <=
I_5(27/50)/sqrt(N)+(14/24)*I_6(27/50)/N
<= (32/5)/90+(14/24)*15/8192.
The I_r inequalities follow from I_0(a)=sqrt(pi)/(2sqrt(a)),
I_1(a)=1/(2a) and I_(r+2)=(r+1)I_r/(2a).
Use sqrt(pi)<=9/5, sqrt(12/25)>=69/100,
sqrt(27/50)>=73/100.

All other losses total <1/200:
* high-frequency and low-frequency bad mass together are
  <=27 N^(3/2) exp(-N/10) <1/1000, using
  exp(x)>=x^6/6!, N^(3/2)<=N².
* the omitted positive Gaussian tail s>=sqrt(N)/2
  is <= exp(-9N/128) I_2(9/32) <=4 exp(-9N/128)
  <1/1000 by the same sixth Taylor term.
* lattice multiplier loss <= I_4(9/16)/(12N) <
  3/(12*8192) <1/1000.

The resulting rational lower bound is
111573887/6451200000 > 1/100. It is positive without any
parameter cells, external numerical curvature assertion or
asymptotic o(1) term.

By joint_curvature_integral the unscaled integral is pi times
2h_k-h_(k-1)-h_(k+1), for literal tilted normalized coefficients h.
Positive second difference implies 2h_k>h_(k-1)+h_(k+1)>=
2sqrt(h_(k-1)h_(k+1)). The source coefficients are nonnegative and
z>0, so their strict Turan inequality follows by cancellation.

## 6. Exact scalar reproduction (executed)

~~~python
from fractions import Fraction as F
V=2*(1+F(11,48)+F(4,27)+F(16,3**7))
B3=2*(1+F(4,3)+F(16,27)+F(128,3**7))
B4=2*(1+F(8,3)+F(64,27)+F(1024,3**7))
J=4*(F(1,2)+4*F(9,10)+16*F(5,8))/8192+F(32,3**7)+F(128,3**15)
D=F(39,2)/90+F(13,100)+F(3,500)
assert V<3 and B3<6 and B4<14 and J<F(11,500) and D<F(9,25)
assert 4*F(9,8)*8/3**7 < F(13,100)**2
assert 16*F(7,4)*16/3**15 < F(3,500)**2
assert F(7,4)*F(9,16)*F(47,96)>F(12,25)
assert F(199,100)*F(9,16)*F(47,96)>F(27,50)
assert F(9,5)*3/(8*F(12,25)**2*F(69,100))<F(43,10)
assert F(9,5)*15/(16*F(27,50)**3*F(73,100))<15
assert 1/F(27,50)**3<F(32,5)
assert F(9,5)*3/(8*F(9,16)**2*F(3,4))<3
assert F(9,5)/(4*F(9,32)*F(1,2))<4
base=F(8,35)*(1-F(4,3)*F(9,25)**2)
err=F(11,500)*F(43,10)+F(32,5)/90+F(14,24)*15/8192+F(1,200)
assert base-err>F(1,100)
assert 27*720*F(10**6,8192**4)<F(1,1000)
assert 4*720*F(128,9)**6/8192**6<F(1,1000)
assert F(3,12*8192)<F(1,1000)
print(base-err)
~~~

## 7. Formalization and evidence boundary

New modules BBFM7SingleReferenceHybrid and BBFM7SingleReferenceGaussian
contain proof candidates for the global centered merge bound,
root-retained centered hybrid telescope, literal source comparison,
one-bit Taylor error, retained reference-Gaussian comparison, exact
reference Gaussian identity and actual_source_single_gaussian.
The endpoint is an unconditional pointwise lower bound directly on
ExactFourier.phase(numB(2*m)); it does not assume a moment estimate,
a variance reserve, or a numerical certificate. The scalar guard is
a closed rational proposition. Sections 3–5 give the analytic
completion of the paper proof; their uniform source moment sum
transport and real integral endpoint are not yet fully implemented.

Local lean/lake/gh were not found; git ls-remote failed DNS.
The required check_research.py and axiom audit could not run locally.
No assertion of successful Lean elaboration, kernel acceptance, or
a terminal theorem. Draft for exact-head Research verification,
review, and completion of the analytic transport. All changes relative
to #410 are additions; no existing/protected files changed.
Keep #1/#228/#442 open.
