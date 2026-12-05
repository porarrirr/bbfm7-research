# Direct joint exponential reserve-loss payment

Root #1; task #238. Base main 076a1cd75734ec8b7b2f9411fd373035d2ce6d27. Stacked on #180 head 8175ea5d40258c4d2b2cabbd59107e4a5aa71bf8 (Research run 46468601877 success) for its literal path recurrence and layer_tail. Mathematical proof and Lean candidate, not a kernel-checked theorem until pinned CI passes.

## 1. Exact finite conditional exponential payment

The literal #180 path law has weight product_i r_i^(m_i-j_i) with j_i <= a_i, a_(i+1)=floor(j_i/2), m_(i+1)=floor(m_i/2); root a_0=m_0, lo=0 for P and lo=1 for both root-deleted core families. The normalized path law is unchanged by deleting one/two unit factors, which contributes a common multiplier. Let p_i=z^w/(1+z^w), r_i=(1+z^(2w))/(1+z^w)^2, w=2^i. For 0<=z<=1, p_i<=1/2, p_(i+1)<=p_i, and r_i<=1-p_i (equivalent to x^2<=x for x=z^w). No independence of lags is used.

Fix a single layer, with nonnegative monotone continuation N(j/2). Denote by Z_a its unnormalized mass up through j=a and T_a the same finite sum multiplied by exp(beta*(m-j)). If lo<=a, #180 gives Z_(a-1)<=r*Z_a whenever a>lo. Set q=exp(beta), K>=1 and suppose r*(q*K-1)<=K-1, beta>=0. Then

    T_a <= exp(beta*(m-a))*K*Z_a.

Proof: base a=lo is the single term. At the step let c be the newly added nonnegative term, Z_a=Z_(a-1)+c, E=exp(beta*(m-a)). By induction

    T_a <= E*q*K*Z_(a-1)+E*c
        = E*(Z_a+(q*K-1)*Z_(a-1))
        <= E*(1+(q*K-1)*r)*Z_a
        <= E*K*Z_a.

This is a finite recurrence, not an infinite geometric series or a normalized division by a possibly zero mass. The lo=1 case is identical.

Take beta=t*p, K=exp(2t), 0<=t<=1/2. From exp(-tp)>=1-tp obtain q*(1-tp)<=1. Since r<=1-p<=1-tp, r*q<=1. Thus r*(q-1)<=tp*r*q<=tp<=t*(1-r). Also exp(2t)>= (1+t)^2 and (1-t)*(1+t)^2>=1, so t*K<=K-1. Hence

    r*(q*K-1) = K*r*(q-1)+r*(K-1)
              <= t*K*(1-r)+r*(K-1) <= K-1.

This proves the local exponential payment for every literal finite conditional continuation.

## 2. Entire adaptive path, without Jensen or independent geometric variables

Let nonnegative u_i have sum U<=1/2 on a finite depth d. Define backward carries b_i=u_i+b_(i+1)/2, b_d=0, and B_i=sum_(j>=i) b_j. Then 0<=b_i<=sum_(j>=i)u_j and B_i+b_i<=2 sum_(j>=i)u_j by induction. At state (m_i,a_i), set ell_i=m_i-j_i. The literal next minimum lag satisfies

    floor(m_i/2)-floor(j_i/2) <= ell_i/2+1/2.
    p_(i+1)*(m_(i+1)-a_(i+1)) <= p_i*ell_i/2+1/4.

Let M_i be the exact remaining path mass, E_i the same mass weighted by exp(sum_(j>=i) u_j p_j ell_j). Backward induction establishes

    E_i <= exp(b_i*p_i*(m_i-a_i)+(9/4)*B_i-b_i/4) M_i.

At the terminal empty layer the equality is 1=1. At a nonterminal layer the inductive exponent for its continuation is at most b_(i+1)*p_i*ell_i/2+(9/4)*B_(i+1), since the +b_(i+1)/4 floor error exactly cancels its negative term. Adding the current score gives b_i*p_i*ell_i+(9/4)*B_(i+1). Apply section 1 with t=b_i to the actual continuation mass. Its payment is exp(b_i*p_i*(m_i-a_i)+2*b_i). Combine exponents to get the stated inequality.

At the full-capacity root the minimum-lag term vanishes, B_0<=1, b_0>=0. Therefore E_0<=exp(9/4) M_0 <10 M_0. The strict scalar bound follows, for example, from exp(1)<=11/4, exp(1/4)<=13/10 and (11/4)^2*(13/10)<10; the two small exponential bounds can be obtained from the Taylor series upper bound with four terms. The code uses Mathlib's exp_bound' for those inequalities, no external numeric certificate.

For every real threshold T, define the literal event weight by the same recursive path sum, with threshold reduced by the local score at each step and indicator at the terminal state. Since 1_{score>=T}<=exp(score-T) pointwise, or directly by finite induction on that recurrence,

    event_mass(score>=T) <= 10*exp(-T)*M_0.

The Lean module defines scoreMass, cutMass and eventScore with precisely the original #180 local weights and child capacity; cutMass at lo=0 equals #180 mass, and at lo=1 is its root-deleted normalizer. No stochastic coupling, marginal MGF, Jensen, unproved numerical comparisons, or preceding-row PC/LC is used.

## 3. Actual aggregate variance-loss bound in #143

For L>=1 let S=sum_(w_i<=8L) w_i^2 over the actual finite dyadic depth. The elementary finite geometric bound 3*S+w_0^2<=4*(8L)^2 follows by induction over dyadic strides, as 3*w_i^2+(4*(8L)^2-(2*w_i)^2)+w_i^2=4*(8L)^2. If the next stride exceeds the cutoff all remaining terms vanish. At w_0=1 and positive depth S>0.

Choose u_i=w_i^2/(2*S) on retained strides and zero otherwise; their sum is exactly 1/2. For R=2 sum_(w_i<=8L) w_i^2 p_i ell_i, the score is R/(4S). Thus the bad event R>V/8 is contained in the event score>=V/(32*S). For N>=0 and the separate reference variance lower bound V>=N*L^2/2 (task #234), S<=256*L^2/3 gives

    V/(32*S) >= 3*N/16384,
    event_mass(R>=V/8) <= 10*exp(-3*N/16384)*M_0.

This discharges the probabilistic step of #143 equation (A) at mathematical level, including the actual root restriction. It does not discharge the separate reference variance inequality in #234, nor the subsequent retained Fourier product, integration and global coverage.

## 4. Verification and limitations

New module Swarm/Contributions/BBFM7JointAggregateReserve.lean: expLayer_bound, geometric_pay, score_bound, markov_score, joint_tail, literal_reserve_tail. The Lean candidate is uncompiled locally. The available shell has no lean, lake or gh; git ls-remote failed DNS. Thus the mandated board.py and check_research.py local commands could not be run; connector-equivalent board/branch operations and draft PR are used. No protected or existing main file is modified; no axiom, placeholder or native proof shortcut is introduced. Need pinned Research CI and independent code review; do not close #238 or #1 pending verification. Dependency: #180's verified module; #234 separately handles the literal V bounds. This is not a terminal theorem.

Concurrent update: #240 appeared after this attempt's claim and independently proposes the same aggregate event with the stronger constant 3, using source-linked marginal MGF and finite Jensen. Do not count the aggregate event as two distinct discharged obligations. This attempt's independently derived contribution is the direct finite conditional exponential payoff and explicit backward-carry joint bound for arbitrary nonnegative stride weights, with arbitrary initial minimum lag, without marginal reconstruction or Jensen. Both routes require pinned CI; prefer whichever verifies first and is easier to integrate.

## Kernel verification update

Local pinned verification now passes: `python3 scripts/check_research.py
--base origin/main` completed successfully (3244 jobs; `leanchecker`
replayed every contribution and endpoints audit to only `propext`,
`Classical.choice`, and `Quot.sound`). The Lean theorems above are
kernel-verified components, not merely candidates.
