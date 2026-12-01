# Literal coarse suffix truncation and envelope-scaled error

Refs #1, #152, #160 (exact-conditional-suffix-4 and reproducer), #180, #206. Stack on #206 verified head 8d33e3c350a3e6061b3ef2741125235354a78f71 (Research verification 46546323992). New mathematical derivation and Lean candidates; not a completed continuous certificate or terminal proof.

## Actual discarded mass

At a coarse layer write m for the full reference capacity, a for the allowed retained-index upper endpoint, j<=a for the choice, w for the stride, and l=m-j for the lag. The literal completion weight is r_w^l times the exact next completion mass at (floor(m/2),floor(j/2),2w). Use the already proved conditional tail of #180, not independent geometric variables. Truncate every lag to <=64, using a fixed frequency-independent selection. Suppose m-a<=32 at entry (the actual cutoff a_lag<=8 is stronger).

* If m<=64 there is no local violation. Otherwise a>=32, and l>64 implies j<=a-32. The total local rejected mass, with FULL downstream completion weights, is at most r_w^32 times the full completion mass.
* On a retained choice, floor(m/2)-floor(j/2)<=32. Thus the same minimum-lag invariant holds at the next layer. The capacity product cannot increase: floor(m/2)*2w<=mw.
* For m*w*lambda<=48 and m>64, t=lambda*w<=48/65<=3/4. Put x=exp(-t). The exponential tangent gives x >= (1-t/2)^2 >= 25/64, and x<=1. The literal ratio (1+x^2)/(1+x)^2<=3/5 follows from (x-25/64)(1-x)>=0 by exact rational algebra. This removes the numerical ratio assumption.

Let epsilon=(3/5)^32. By induction on depth, if R is full mass and S is retained mass, R-S<=d*epsilon*R. In the accepted branch charge the inductive error times its full weight; in the rejected branch charge the entire local mass. Summing with the local tail proves the bound. This does not multiply conditional probabilities as if the lag choices were independent. For d<=10, d*epsilon < 10^-6. In the actual #160 coarse count M=floor(N/t_c), t_c=u/4>=1/8, N<=48, so M<=384 and nine levels suffice to reach zero. All cutoffs are integer and the proof covers equality boundaries.

## Normalized characteristic function and the envelope

For arbitrary complex normalized group g(m,j,w) of modulus <=1, define C,D by the full and retained versions of the exact same recurrence. Termwise triangle inequalities and induction give |D|<=S and |C-D|<=R-S. Since R>0, S>=R(1-d*epsilon)>0. The exact difference identity is

    C/R - D/S = (C-D)/R - (D/S)*(R-S)/R.

Hence |C/R-D/S|<=2(R-S)/R<=2*d*epsilon<2*10^-6.

A bare absolute 2e-6 is insufficient for the #160 reproducer, which subtracts env*2e-6. Use the actual local normalized factors f_w=(1+t^w)/(1+z^w) and f_(2w), where |t|=z=exp(-lambda). The actual group is f_w^(2j)*f_(2w)^(m-j), and its modulus is bounded by b(m,w)=max(|f_w|^2,|f_(2w)|)^m. This remains true for all j by the bound |f_w|<=1. When lambda>0 the envelope is strictly positive (including w=0). Divide every group by b. The common product B of b(m,w) over the deterministic halving/doubling capacities factors out of BOTH C and D, but not the real masses R,S. Apply the normalized result to these divided groups, then multiply by B. The rigorous error is <= B/500000, not merely <=1/500000.

The local algebraic identity

    (1+z^w)^(2m)*r_w^(m-j)*g(m,j,w)
      = (1+t^w)^(2j)*(1+t^(2w))^(m-j)

identifies the full complex recursion with the literal protected polynomial evaluation divided by the positive real reference base, exactly as the real completion mass factors in #180. Thus C/R=evalC(t,paths)/evalR(z,paths), and at depth nine this is the actual scaled prefix polynomial when M<=384. The reference-centering phase in #160 is common to all choices at each level; multiplication by its unit complex value does not change the error or envelope. Equivalently the generic envelope theorem can be applied to the already rotated groups.

The corresponding Lean candidate endpoints are:
* CoarseSuffixTruncation.cut_loss, normalized_cut_error, literal_conditional_suffix_error;
* CoarseSuffixEnvelope.envelope_error, literal_suffix_envelope, prefix_suffix_envelope.

This addresses the coarse conditional truncation term only. The fine replacement term, exceptional fine-path event and fixed mixing weights, exact rational interval evaluation of the retained complex suffix, all quadrature and tail budgets, and complete replay remain separate obligations. In particular the full env used in the reproducer also includes the fine groups and deletion correction; the present theorem supplies the exact coarse factor, not an unconditional statement that the entire reproducer is certified.

## Independent exact diagnostics (not Lean proof)

Python Fraction computations verified 1001 rational x in [25/64,1] for the literal ratio inequality, 98 conditional complex dynamic programs with m in {0,1,8,32,63,64,65,66,75,96,127,128,129,175}, incoming lag in {0,8,16,32} clipped to capacity, r=1/2 or 3/5, and deterministic complex fourth-root-of-unity groups. In every case R>0, S>0, R-S<=d*epsilon*R, |D|^2<=S^2, |C-D|^2<=(R-S)^2, and the squared normalized difference is <=(2*(R-S)/R)^2, all by exact rational comparisons. In 64 cases the discarded mass was nonzero. Another 180 exact rational complex local identities using t=z*(3/5+4i/5) and random m,j,w pass the displayed factorization. 10*epsilon = 7.9586611099464e-7, 20*epsilon = 1.59173222198928e-6 (decimal display only). These are diagnostic samples, not the 40,555-cell certificate.

## Verification boundary

Local lean, lake, gh unavailable; git ls-remote fails DNS. The required local check_research.py could not run, so no kernel acceptance is claimed. Use pinned Research verification and independent review. No protected or existing main source changed, no new axioms or unchecked proof shortcut. Keep #152 and #1 open; do not merge overlapping dependencies twice.
