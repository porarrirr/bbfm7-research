# Joint quadratic edge: exact variance and parity budget

Root #1, task #235, predecessor #230/#232, mathematical route #158 section 2.
Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27.
Status: mathematical derivation and Lean candidates pending pinned Research CI.

## Result

Let M=m-1, w(s)=b(s+1), and H(s,l) be the coefficient at l of the actual
half block tailHalf(m,s+1)*numB(s+1) in #86. Its existing block bounds give
H(s,0)=w(s), 0<=H(s,l)<=(2m)^l w(s) for s<=M.
The core coefficient is the finite sum A_r=sum_{2l<=r,s<=M}
H(s,l) choose(2s,r-2l), by unrolling the positive-core recurrence.
This last source identification and the existing block bound still have to be
connected by Lean imports once #86 is available in the same dependency tree.

For k>=11 and M>=4(k+2)^2, the new assembly proves the mathematical bound

    (k+1) A_(k-1) A_(k+1) <= (k+1-eta) A_k^2,

where eta=1/32 at k=11 and eta=1/4 at k>=12.
No prior-row LC/PC, external moment law, or numerical finite-comparison
premise is used. The Lean endpoint still explicitly takes the block envelope;
do not claim a literal core theorem has compiled.

## Derivation

1. Put L_r=sum_s w(s) choose(2s,r). From #232's finite first gap moment,
   j(2M-j-1)L_j <= (j+1)^2 L_(j+1). Also M L_0<=L_1.
   For j<=k, k>=11, set R=51(k+2)/(100M). If j>=1, use
   (j+1)^2/j<=k+2+1/k<=101(k+2)/100,
   104(j+1)<=2M, and 2*(51/100)*(103/104)>=101/100.
   Thus L_j<=R L_(j+1) for all j<=k, including j=0.
   Moreover T=2(M+1), T R^2<= (51/100)^2*(677/676)/2 <2/15=Y.
   Iteration gives T^l L_(r-2l)<=Y^l L_r. Consequently
   L_r<=A_r<=L_r/(1-Y) for r<=k+1.

2. On the occupied slices at k-1 let h=k-2l>=1, r=h-1, and let
   a_(s,l)=H(s,l) choose(2s,r). Define S=2M/k and
   U=(k/h)(s/M-r/(2M)).
   Pascal's adjacent coefficient ratios give exact one-step contribution
   a_(s,l) S U and two-step upper bound
   a_(s,l) S^2 k/(k+1) U^2, also when the original binomial term vanishes.
   The only new slice at k+1 is l=floor((k+1)/2). Its weight is at most
   Y^l L_(k+1) <= S^2 A_(k-1) Y^l, because the leading forward step
   is bounded by 2M/(r+1). This is stronger than the boundary budget
   B=Y^floor((k+1)/2)/(1-Y).

3. Put D=(M-s)/M and a=1/(8k). Then r/(2M)<=a and
   U-1=(k/h)(2l/k-D-r/(2M)).
   Dropping the nonpositive cross term between 2l/k and D+r/(2M) gives
   (U-1)^2 <= (k/h)^2 (4l^2/k^2 + D^2 + 2aD + a^2).
   The literal first and second moment estimates of #232 at index h-1
   bound the sum against H(s,l) by T^l L_(h-1) times
   (k/h)^2(4l^2/k^2+2/[h(h+1)]+2a/h+a^2).
   Summation and geometric domination give E[(U-1)^2]<=W, where W is
   precisely the finite rational variance budget in #158. Thus Var(U)<=W.
   The zero slice yields E[U]>=(1-Y)(1-9/(8k))=:q, by the leading
   forward lower bound and A_(k-1)<=L_(k-1)/(1-Y).

4. Exact scalar comparison:
   k W +(k+1)B <= (1-eta)q^2.
   For 11<=k<128 this is a finite closed rational comparison, expressed
   by ordinary decide in Lean (not an external certificate). For k>=128,
   write w_l=k^2 times the variance summand without Y^l.
   If 4l<=k, w_l<=35+16l^2. The polynomial
      P(l)=(240/13)l^2+(960/169)l+96885/2197
   satisfies P(l)-Y P(l+1)=35+16l^2, so the finite weighted sum is <45.
   For the remaining occupied l, w_l<=3k^4; the first tail term pays
   the entire tail since 3(4(b+1))^4 Y^(b+1)<=1-Y for b>=32, proved
   inductively with ratio <=Y(5/4)^4<1.
   Hence k^2 W<=46, B<=1/k^2, q>=5/6, and
   kW+(k+1)B<=48/k<=3/8<(3/4)(5/6)^2.
   This proves the infinite scalar region.

5. The first- and second-moment inequalities imply the joint forward
   Turan bound after clearing denominators. The assembly uses
   unnormalized moments, so no division by a zero coefficient is required.

## Files and verification

- BBFM7JointEdgeBudget.lean: closed rational comparison and infinite tail.
- BBFM7JointEdgeSlices.lean: occupied ratios, variance, and parity split.
- BBFM7JointEdgeLeading.lean: derived leading ratio and geometric domination.
- BBFM7JointEdgeAssembly.lean: joint mean/error/boundary and margin endpoints.

Independent Python exact arithmetic passed 117 closed scalar comparisons,
the tail constants, and 297899 loop-counted checks including 70 literal
source triples for m=677,785,1025,2049,4097,8192. These are diagnostics,
not kernel evidence. Local Lean/Lake/gh unavailable and direct Git DNS
failed. The #232 first CI failed on the pinned order lemma names and sum
orientation; repairs were pushed to the parent and repeated identically
in this branch. New modules and parent repairs require CI and peer review.
No protected files changed. Keep #235 and #1 open.
