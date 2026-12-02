# Literal signed angular reserve transport for the fixed normalized small-tilt certificate

Root #1; task #314; claim 7302895623. Pinned base #410 ca819f5a3262ffa4bc08efcde35753ee5bc8b6c6, Research 46587606637 success. #415's 512-cell candidate is the intended consumer; #416 is a distinct displacement improvement. No changes to main, protected files or existing Lean modules on this branch.

## New analytic bridge

The previously verified all-path reserve only keeps the minimum angular group cost. The stronger #415 scalar budget keeps all positive original-group differences simultaneously; it needs an exact proof of this lower exponent on the actual signed factor list. We do not equate actual lags to independent random variables or multiply bounds on distinct marginal expectations.

Let z=exp(-lambda), lambda>0, w_i=2^i, t_i=lambda*w_i, M_i=floor(m/w_i), L_i the literal lag, p_i=z^w_i/(1+z^w_i), v(p)=p(1-p). Put beta=theta/lambda. Fix a slab with 0<=theta<=B*lambda. Let S(x)=1-x^2/6+x^4/120-x^6/5040.

1. The functions f_0=sin x-x+x^3/6-x^5/120+x^7/5040, f_1=cos x-1+x^2/2-x^4/24+x^6/720, ..., f_6=x-sin x, f_7=1-cos x satisfy f_j'=f_(j+1), f_j(0)=0 and f_7>=0. Repeated derivative monotonicity gives x*S(x)<=sin x on x>=0, even for large x. For 0<=x<=u<=2, S(u)>=0 and S(x)>=S(u): use the factor (u^2-x^2) in S(x)-S(u), whose remaining factor is 1/6-(u^2+x^2)/120+(u^4+u^2*x^2+x^4)/5040>=1/10. Consequently 1-cos(2x)>=2*x^2*S(u)^2. This proves the exact seventh-order sinc lower used by #354/#415, with no numerical trigonometric oracle.

2. The logistic bound p(t)<=exp(-t) and exp(t/2-1)>=t/2 give (16/9)t^2<=exp(t), since exp(2)>=(8/3)^2. Thus v(p(t))*t^2<=9/16 for every t>=0. Every actual bit (original or merged) has angular cost v(p)*(1-cos(w*theta))<=9*beta^2/32, by 1-cos y<=y^2/2. This applies at all dyadic depths, so deleting at most k factors costs at most k*9*beta^2/32. No clipping of the recovered angular reserve is needed: apply the existing retained_weight_payment and signed_retained_eq to the entire angular sum.

3. At levels with B*t_i<=2, put
   O_i=2*v(p_i)*S(B*t_i/2)^2,
   G_i=4*v(p(2*t_i))*S(B*t_i)^2.
   Otherwise put O_i=G_i=0. For any outward lower values o_i<=O_i, g_i<=G_i, the original group pays at least theta^2*w_i^2*o_i/2, and the merged group pays at least theta^2*w_i^2*g_i/2. Use the exact actual_bitSum identity and M_i>=L_i on CapOK:
   (M_i-L_i)o_i+L_i g_i >= M_i min(o_i,g_i)+(M_i-L_i)max(0,o_i-g_i).
   This retains all positive original-group differences at once. It is a deterministic pathwise inequality.

4. For V>0, s=theta*sqrt(V), scalar lower comparisons
   D*V+k*(9/32)/lambda^2 <= sum M_i*w_i^2*min(o_i,g_i)/2,
   c_i*V <= M_i*w_i^2*max(0,o_i-g_i)/2
   give retained_k <= R(s,L):=exp(-s^2*(D+sum c_i*(1-L_i/M_i))).
   If M_i=0 then L_i=0 and its actual extra payment vanishes; the formula uses Lean's total division (0/0=0). Choosing c_i=0 at omitted levels is valid. These are precisely the scalar comparisons the outward #415 group table must certify. The theorem does not assume the resulting damping inequality.

5. Define the exact signed cubic/fourth weights b3(p,w)=v(p)|1-2p||w|^3 and b4(p,w)=max(v(p)(1-3v(p)),3v(p)^2)w^4. For each weight f, the actual bit sum is bounded by sum M_i max(2*f(p_i,w_i), f(p(2*t_i),2*w_i)). No added prior-row LC premise. Given outward upper B3,B4 for these two scalar sums, set T=B3*theta^3/6, U=B4*theta^4/24. Since retained_1<=retained_2 and pairI<=sumI^2/2, the actual signed error of #354 is bounded pathwise by
   R(s,L)*(U+T^2/2+beta*(lambda*meanLoss(L)-4)_+*T).
   The adverse sine term and the recovered reserve remain multiplied INSIDE the same jointExpect. The verified actual_source_signed_lower transports this directly to the literal numB(2m) phase, not an arbitrary Fourier transform.

## 6. Outward table and middle-arc connection

The new `normalized_floor_payment` derives the scalar table's floor payment from the literal quotient identity, with no assumption on an upper m or N:
    N*t_lower*(1-t_upper/N0) <= lambda^2*M_i*w_i^2
for N>=N0>0 and 0<=t_lower<=lambda*w_i<=t_upper<=N0. Indeed N*(1-t_upper/N0)<=N-t_i, so multiplication by the nonnegative t_i and t_lower proves the comparison, using M_i*w_i>=m-w_i. At omitted levels choose zero. The `scalar_table_transport` then shows that the outward deterministic D and c_i in #415's normalized table are sufficient using lambda^2 V<=N*v_u; it accounts explicitly for k*9/32 omission cost and does not reverse an inequality by dividing a negative lower bound. Requires nonnegative D and c_i as in the checker. `angular_box_coeff` connects the outward upper t and lower v to both original and merged sinc coefficients. `source_abs_recovered` transports the recovered envelope to the absolute literal polynomial phase for any nonnegative frequency in the chosen angular slab (zero omissions). This is the actual mid-frequency transport with the same reserve; no assumption that the middle arc phase has positive sign.

## Lean contribution and exact evidence boundary

New module Swarm/Contributions/BBFM7LiteralAngularSinc.lean. Main candidates: sin_ge_sinc7, sinc7_antitone, cosine_sinc_box, logistic_variance_scaled, actual_retained_full_angular, angular_group_sinc, actual_group_reserve, joint_group_reserve, actual_normalized_reserve, actual_signed_recovered_error, source_signed_recovered_lower. They specify the actual path law and actual polynomial; their remaining hypotheses are scalar outward group/moment inequalities rather than pathwise damping or curvature hypotheses. This is a new transport step, not a claimed kernel replay of #415 or a new numerical cutoff.

Local Lean/Lake/gh are absent; git ls-remote fails DNS in the session container. Thus mandatory local check_research.py --base origin/main and axiom audit could not be run. All new proof code is an uncompiled candidate; the #410 base alone has verified CI. Submit a draft and require exact-head Research verification. No claim of kernel-accepted N>=128 curvature or LC. Further work: close scalar outward primitive soundness, actual pivot and floor/tail coefficient comparisons, integrate the joint quadratic payment and weighted cross term on fixed slabs, certify all cells and combine with the verified exact inversion. Keep #314/#1 open.
