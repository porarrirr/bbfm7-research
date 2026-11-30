# Centered lag variance (auxiliary saddle investigation)

This is a mathematical argument, not a new source-level Lean theorem.
For the actual tilted path law in #126/#149/#151, write l_i=L_i+E_i,
with L_i the smallest allowed lag given the preceding lags and E_i
the excess. Let p_i=z^(2^i)/(1+z^(2^i)), r_i=1-2p_i(1-p_i).
The conditional completion factor is nonincreasing in the lag.
Consequently its probability mass has consecutive ratio <=r_i,
including truncated support, and its tail T(s) satisfies
T(s+t)<=r_i^t T(s), conditionally on the preceding path.

Put a_i=r_i/(1-r_i). By summing tails,
E[E_i | past]<=a_i and
E[E_i(E_i-1)|past] <= 2 a_i E[E_i|past].
Indeed the latter factorial moment equals
2 sum_(s>=1) sum_(t>=1) T(s+t).
If mu is the conditional excess mean, its variance is therefore
<= (1+2a_i)mu-mu^2 <= a_i(a_i+1).
The scaled conditional variance is
p_i^2 a_i(a_i+1)= r_i/[4(1-p_i)^2] <= 1/2.
The last bound holds for p_i in (0,1/2].

Set X_i=p_i l_i. The exact dyadic lower limit is
L_i=m_i-floor((m_(i-1)-l_(i-1))/2).
Since m_i=floor(m_(i-1)/2), L_i-l_(i-1)/2 lies in an interval
of width 1/2 (determined by the fixed parity of m_(i-1)).
Hence the conditional mean of X_i equals
rho_i X_(i-1) + a rounding term + E[p_i E_i|past],
where rho_i=p_i/(2p_(i-1))<=1/2. The rounding term has standard
deviation <=p_i/4 by the range bound; the conditional excess mean
lies in [0,1/2] because p_i a_i <= 1/2, so its standard deviation
is <=1/4. By total variance and the L2 triangle inequality,

    sigma_i^2 <= r_i/[4(1-p_i)^2] +
        (rho_i sigma_(i-1) + p_i/4 + 1/4)^2,

where sigma_i is the unconditional standard deviation of X_i.
At the top, sigma_0^2<=1/2. Induction gives sigma_i<=5/4,
since 1/2+(5/8+1/8+1/4)^2=3/2<25/16.
The deterministic bound sigma_i<=p_i m_i/2 can also be imposed.

This estimates centered fluctuations rather than the raw second
moment of each lag. In particular, if mu_path is the conditional
Bernoulli mean of a path, its centered standard deviation is bounded by

    ||mu_path-E mu_path||_2 <=
        2 sum_i 2^i (1-p_(i+1)/p_i) sigma_i.

The deterministic deletion of q unit factors makes no contribution.
This is applicable at the actual tilted mean, not just a prescribed
reference saddle. The scalar algebra is in the candidate
BBFM7QuadraticEdgePayment.lean. It does not on its own close the
remaining shoulder; #149 already gives a better published small-tilt
cutoff than the preliminary centered-mean numerical investigation.
No independent all-domain saddle claim or new terminal theorem is made.
