# Exact conditional suffix: the remaining small-tilt shoulder down to N=4

Independent continuation of modulus-reweighted-phase-48.md. Mathematical proof candidate plus directed interval computation, not a Lean source theorem. The concurrent #162 now supplies a separate center-to-N=128 candidate; this is an independent direct check of the intervening shoulder, with reduced row threshold.

## Claim

m>=8192, 4<=N=m lambda<=48, k=mu-s(N)/lambda integral, where
s(N)=2+min(1,(N-4)/4). For F=P_m,(1+X)C_m,C_m the candidate
establishes strict relative Turan margin >=1/(100 m^2), using conservative scaled curvature >.015 and density <2. At N=48 it has exactly the shift of the previous phase certificate.

## Exact coarse suffix instead of a moment bound on its phase

Use the same actual path law and definitions as the previous note.
Set u=lambda w_* in [1/2,1], cut relative level j=-2, t_c=u/4,
M=floor(N/t_c). At fixed M, all coarse counts n_j=floor(M/2^(j+2))
are exact; the fine counts at j<-2 lie in
[M 2^(-2-j),(M+1)2^(-2-j)-1]. If a fine level is not guaranteed
present (t_lower<lambda_upper), use lower count zero.
This covers all mantissa bits, not just one choice of the fine path.

Condition on the actual fine path. If l is its last lag, the
coarse minimum lag a=max(0,ceil((l-b)/2)), b in {0,1}.
The exact real coarse suffix law has weight prod r_j^l_j.
The complex numerator relative to the zero-lag reference mean
in each group uses
    G1=exp(L1-2i alpha), G2=exp(L2-i(2alpha+b)),
    group(l)=G1^(n-l) G2^l,
where b here denotes the signed phase increment of the first note.
The backward suffix sums are
    R_j(n,a)=sum_(l=a..n) r_j^l R_(j+1)(floor(n/2),g(l)),
    C_j(n,a)=sum_(l=a..n) r_j^l group(l) C_(j+1)(floor(n/2),g(l)),
    g(l)=max(0,ceil((l-(n mod 2))/2)).
The terminal empty suffix is 1. The exact conditional characteristic
function is C/R. The program shares suffix calculations across M,
and sums backward over a. It evaluates the actual signed complex
products, not a Gaussian replacement.

For the coarse calculation retain only l<=64. On l_last<=16,
a<=8, so at the first violation l>64 the conditional excess is
>=32. A violation can occur only when n>64, hence t<=48/65
and r<.6. There are <=10 coarse levels. Conditional on each
a<=8 the discarded probability is at most 10*(.6)^32<1e-6.
The truncated law is exactly represented by the same suffix sums
with upper endpoint min(n,64). This introduces a fixed probability
error, not a frequency-dependent conditioning.

## Fine replacement, preserving the actual mixing weights

The real fine ratios r<=.51 because t<=1/8. The antitone-completion
geometric comparison yields E l<=4 and E (7/4)^l<=37: for the
second use conditional E (7/4)^excess<=.49/(1-.51*7/4),
then Cauchy-Schwarz in l<=(l_prev+1)/2+excess. The invariant
37 is preserved since (7/4)*(.49/(1-.51*7/4))^2<37.
Thus P(l_last>16)<=37*(4/7)^17; twice this is <.0055.
Replace the exceptional high conditional law by the truncated a=0
law. After truncating, the weights on a=0..8 are still independent
of beta (real tilt and fixed path truncation).

In the main frequency range beta<=8, fine x=beta t<=1.
Let f=1-p+p exp(ix), f2=1-p2+p2 exp(2ix).
The exact difference of group characteristic functions satisfies
    |f2-f^2| <= |p-p2| |exp(2ix)-1|+v|exp(ix)-1|^2
              <= t*x/2+x^2/4.
Let B be the product of the maximum of the two group moduli
at each level, raised to its actual count. For each fine replacement,
the omitted group max is >=cos^2(x/2)>=3/4; all other factors
are bounded by their own max. Telescoping over lags, taking expectation,
and using sum fine t^2<=t_c^2/3 gives absolute replacement error
    B*(4/3)*(2 beta+beta^2)*t_c^2/3.
For q deletions the inverse unit-factor modulus is <=exp((lambda beta)^2)
and the cost of adding the deleted factors is <=2 lambda beta times
the full-path envelope. Define env as an upper bound for B with the
deletion correction, clamped at 1 (both full and deleted normalized
path products have modulus <=1). The error budget used is
    env*((4/3)*(2 beta+beta^2)*t_c^2/3
         +2 lambda_upper beta+.0055+.000002).
The last two terms pay the exceptional prior and coarse truncation
probabilities respectively.

The fine zero-lag factor is evaluated by exact log amplitude and
phase intervals, with the omitted levels j<-12 paid by the same
fine estimates as in the first note. Combine it with each C/R and
the phase exp(i s(N) beta). For every actual parameter there are
FIXED nonnegative weights w_a summing to 1 such that the real
characteristic function is bounded below by
    sum_a w_a Re(fine0 exp(i s beta) C_a/R_a) - err.
Do not take independent pointwise lower mixtures. Integrate each
conditional lower bound with the common error subtracted, then
take the minimum of the resulting integrals; the fixed w_a make
this valid. In the code each ref_a has modulus <=env, so its
interval lower endpoint can first be raised to -env, and ONLY
THEN subtract err. Clipping after subtracting err would not in
general justify the mixture inequality.

## Tails and the row cutoff 8192

For beta in [8,32] use the deterministic envelope integrated on
the interval grid. Beyond 32 and theta=lambda beta<=1/4, the
first note's 4 exp(-3N beta/20) bound remains valid (m theta>=128
at beta>=32, and t<=1/8 at the selected x<=1).
For theta>=1/4, now lambda<=512/8192=1/16 (also covers the
48..512 extension). v(lambda)>=6/25, sin^2(theta/2)>=1/65,
so on l0<=m/2 the remaining >=m-2 unit bits give modulus
<=exp(-(m-2)*12/1625)<=exp(-m/150).
The real exceptional probability is <=(5/8)^floor(m/2)<=exp(-m/8).
Hence |psi|<=2exp(-m/150). Since N>=4, pi/lambda<=m;
both the scaled beta^2 and unweighted integrals over this high
theta range are <1e-11 (m^3 exp(-m/150) decreases for m>=8192,
and at 8192 exp(-m/150)<2^-78 using log 2<.7).
For beta<=8 the finite-difference multiplier is at least
beta^2 (1-(lambda beta)^2/12); the code uses an interval lower
bound for this factor, and beta^2 upper for negative real bounds.

The exact same tail and presence correction extends the previous
modulus-phase 48..512 method to m>=8192. See the companion
reproducer for the changes. No hypothesis of lower-row LC is used.

## Coverage

The shifted saddle is continuous in lambda on the compact interval
[4/m,48/m]. At N=4,
c_m-k <=m(sum_(j>=0) tanh(2/2^j)+1/2)<3.3m,
using first term<=1, second<.8, remaining<=1.
It therefore overlaps the center-side candidate #141 at its row
threshold; #162 independently covers this region already at m>=2048.
The endpoint at N=48 joins the larger effective-count certificate
without a change in shift. #162's endpoint at N=128 uses shift 5,
so it also overlaps the larger certificate's shift 3 at N=128.
At N=512 the overlap with #149 is as in the first note.

The computation uses directed MPFR interval arithmetic over full
continuous parameter boxes. Run results and the finite bridge status
will be recorded separately. A combined mathematical argument still
requires review of the independent #158/#162/#149 etc. proofs, and
full source-level Lean formalization; no terminal theorem is asserted.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3358 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
