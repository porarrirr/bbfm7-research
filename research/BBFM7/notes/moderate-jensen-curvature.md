# Certificate-free signed moderate-tilt curvature via actual joint Jensen

Root #1, task #446. Dependencies: #410 exact Research-successful head ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6 (run 46587606637) and byte-identical root damping module from #308 e0c0408a41f17df96bd1f883d49ccec53a914ff9 (run 46570322607). No dependence on unverified #443 or #444. New modules: BBFM7ModerateJensen and BBFM7ModerateJensenEndpoint. The full source endpoint is a Lean candidate, not kernel verification.

## Result and limitations

For m>=10^12, z=exp(-lambda) in [1/3,8/9], integral k>=1 at k=mu-4/(1-z), where mu is the literal dyadic reference mean, put r=sqrt(m). The signed rescaled curvature satisfies

    integral_(0..r*pi) 2m(1-cos(s/r)) phase(numB(2m),z,k,s/r) ds
       >= 3/1280 - 2/1000 = 11/32000 > 1/10000.

Thus the exact coefficient second-difference identity and AM-GM give the original integer coefficient log-concavity inequality. This is a mathematical proof of an explicit unbounded subdomain of the already proposed #397 moderate region, without any external certificate cells. It does not extend the paper-level coverage, and the threshold is much worse than #397's external certificate (8192). The remaining moderate range 2048<=m<10^12 is NOT closed. Neither large tilt, small tilt, central replay nor the finite base is settled by this work.

## 1. Actual Gaussian mixture: use expected variance, not worst-path variance

Write E for jointExpect on the literal finite dependent lag law, v_j for the conditional bit variance, and delta_j for conditional bit mean minus k. The existing actual variance identity gives E v_j <= V + 9/lambda^2. This uses #410's all-tilt joint_varShift_le, not an independence assumption. In the moderate domain 1/9<=lambda<=2: the lower inequality follows from exp(-lambda)>=1-lambda, and the upper from exp(-2)<1/3. Hence V<=2m/lambda<=18m and E v_j<=18m+729<=19m.

For arbitrary real f on actual paths the exponential tangent gives exp(E f)(1+f-E f)<=exp(f). Averaging exactly gives exp(E f)<=E exp(f), without any abstract independent comparison law. In particular

    E exp(-v_j theta^2/2) >= exp(-19m theta^2/2).

The root group is always either two original Bernoullis or one double-stride Bernoulli. v(z)>=3/16 and v(z^2)>=9/100, so every supported path has v_j>=m*min(2v(z),4v(z^2))>=9m/25. Since 1-cos x<=x^2/2, the *signed* actual Gaussian mixture is therefore bounded below by

    G(theta)>=exp(-19m theta^2/2)
                  -(theta^2/2) exp(-m theta^2/7) E delta_j^2.

This directly avoids the pathwise upper-variance and Gaussian ratio/rescaling premises that appear in the earlier moderate certificate.

## 2. Actual phase and Taylor errors

The existing all-tilt theorem joint_meanLoss_L2_le yields
||meanLoss||_2 <= (11/(2lambda))*log(m lambda) <= 50 log(2m).
For m>=M=10^12 let r=sqrt(m), u=r/10^6>=1. Because exp(30)>=(8/3)^30>2M and log u<=u-1,
log(2m)=log(2M)+2log u<=30u.
Also 0<=S=4/(1-z)<=36. Both S and meanLoss are nonnegative so (S-meanLoss)^2<=S^2+meanLoss^2, using exactly the actual mean identity. Thus ||delta_j||_2 <= (1536/10^6)r.

For 0<=theta<=1/2, the root pair/group angular loss is at least
min((9/20)*2*(3/16), (9/20)*4*(9/100))*theta^2 >= theta^2/7
by the cubic sine/cosine inequality; clipping at 1/6 is inactive on both root choices. Every deeper group contributes nonnegative damping. The actual retained-two estimate of #410/#304 then gives retained 2 <= (7/5)exp(-m theta^2/7).

Existing all-depth small_tilt_costs is valid for all nonnegative lambda (despite the name). Since lambda>=1/9 it yields cubicBudget<=66m theta^3 and fourthBudget<=330m theta^4. Substitute theta=s/r. These budgets are bounded by T=(66/10^6)s^3 and U=(330/10^12)s^4, and ||delta_j theta||_2<=A=(1536/10^6)s. Apply actual_mixture_error with these concrete values; no free damping, moment, or phase premise remains.

Combining with the signed Gaussian lower bound proves on 0<=s<=r/2:

    phase(numB(2m),z,k,s/r) >= exp(-19s^2/2) - exp(-s^2/7) P(s),
    P(s)=(1536^2/10^12)s^2+(154100/10^12)s^4+(3100/10^12)s^6.

The constant polynomial majorizes A^2/2+(7/5)(U+T^2/2+A*T).

## 3. Full signed integral, no finite-box replay

For theta=s/r<=1/2, 0.9s^2<=2m(1-cos theta)<=s^2. Because the positive and negative components of the comparison are nonnegative, the scaled signed curvature is at least

    (9/10)s^2 exp(-19s^2/2) - s^2 exp(-s^2/7) P(s).

The positive integral over [0,r/2] is at least its integral over [0,1/2]. On that interval exp(-19s^2/2)>=exp(-19/8)>=1/16 (exp(1)<=11/4, exp(1/2)<=2), hence the lower bound 3/1280.

The full half-line Gaussian moments at d=1/7 have upper bounds I4<=120, I6<=2100, I8<=52000, from I0=sqrt(7*pi)/2<=3 and I_(n+2)=(n+1)*7/2*I_n. Thus the negative integral is at most

    (1536^2*120 +154100*2100+3100*52000)/10^12
      =9599069/12500000000 < 1/1000.

For theta in [1/2,pi], use the literal source uncut root modulus #308 with M=2/9 and m v(z)>=36. Since (15/16)*(3/16)*(2/9)>=1/32, |phase|<=exp(-m/32) on the entire upper arc, with no exceptional-path term. The absolute scaled integral is <=16m sqrt(m) exp(-m/32)<=16m^2 exp(-m/32)<=1/1000, by the positive fourth Taylor term in exp(m/32).

This proves the claimed strictly positive signed margin. Change of variable s=r theta and source_lc_of_joint_integral yield the actual source coefficient theorem.

## 4. Executed exact constant checks

Executed with Python Fraction in the session, no floating comparisons used for acceptance:

    from fractions import Fraction as F
    M=10**12
    assert F(8,3)**30 > 2*M
    assert F(11,4)**2*2 <16
    assert F(916,189)*81/6 < 66
    assert F(3382,315)*729/24 <330
    assert F(9,20)*2*F(3,16)>F(1,7)
    assert F(9,20)*4*F(9,100)>F(1,7)
    assert F(9,25)/2>F(1,7)
    A=F(1536,10**6); T=F(66,10**6); U=F(330,10**12)
    assert F(7,5)*(U+A*T) < F(154100,M)
    assert F(7,5)*T*T/2 < F(3100,M)
    I0=F(3); I2=I0*F(7,2); I4=I2*F(21,2); I6=I4*F(35,2); I8=I6*F(49,2)
    assert I4<120 and I6<2100 and I8<52000
    cost=A*A*120+F(154100,M)*2100+F(3100,M)*52000
    assert cost<F(1,1000)
    assert F(15,16)*F(3,16)*F(2,9)>F(1,32)
    assert 16000*24*32**4 < M*M
    margin=F(3,1280)-F(1,1000)*2
    assert margin>F(1,10000)
    print(cost,margin)

Output: 9599069/12500000000 11/32000. This verifies scalar constants only, not Lean elaboration.

## 5. Evidence boundary

Local lean/lake/gh are absent and direct git DNS fails; required local check_research.py, kernel replay and axiom audit could not run. The connector board protocol and new-file-only branch are used. New complete endpoint scripts moderate_full_integral and moderate_lc_analytic are uncompiled candidates; do not claim standard-axiom-only until exact-head CI. No intended placeholders or added axioms. Keep #1/#446 open pending verification. The next mathematically important step is replacing the conservative root-only damping and all-tilt log moment bound by the sharp actual multi-layer reserve and shifted deficit payment to move the threshold toward 2048, or kernel-verify the existing #353/#397 cells for the remaining range.
