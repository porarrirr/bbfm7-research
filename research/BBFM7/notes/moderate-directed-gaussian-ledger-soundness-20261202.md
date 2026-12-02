# Moderate signed Fourier curvature: directed Gaussian ledger soundness

References: #446, #454, #541, #556, #562, #563, #566, #567, #568, #569.

This is a partial mathematical contribution, not a proof of moderate log-concavity. It is based on the exact #567 head ab59e928e5f688d56a38aab5b45a1f4f5c0d0709 to reuse the original single-geometric ledger and rounding declarations without modifying them.

## Results

Two new modules in namespace Swarm.BBFM7.SingleGeometricLedger:

- BBFM7ModerateGaussianLedgerArithmetic: expUpper_sound proves that the original rational 32-step rounded repeated-squaring evaluator bounds the real exp(-x) for every nonnegative rational x. The initial reciprocal upper bound follows from 1+y <= exp(y); squaring preserves the inequality for nonnegative factors, and each up rounding is directed. gaussianTail_arithmetic bounds the tangent exponential tail majorant exp(-d*b^2)*(b^2/(2*d*b)+2*b/(2*d*b)^2+2/(2*d*b)^3) by the original gaussianTail d b, for d,b>0. volume_arithmetic bounds exp(-c*M)*(pi*sqrt(vu*M))^3/3 by the original volume c vu M for c,vu>=0 and every natural M. These use the original rounding and square-root enclosure; no upper bound on M is introduced.
- BBFM7ModerateGaussianLedgerMoments: gaussianMoment_recurrence proves the exact half-line integral recurrence I(d,n+2)=(n+1)/(2*d)*I(d,n) for d>0 via integration by parts and Gaussian decay. gaussianI_sound bounds I(d,r) by the unchanged rational evaluator gaussianI d r for every even natural r and positive rational d. The original rational list coercion and directed fold are preserved. main_reference_mass proves I(1/2,2)>5/4, using the exact Gaussian integral and pi>3.14.

## Verification

Independent Lean Compile Queue full-module tests included the verbatim relevant original evaluator definitions and rounding proofs, with a reduced maxHeartbeats setting for the extracted test. Both exited zero:
- 12ade795-406c-4307-805f-c67966c3bf6c: expUpper_sound, gaussianTail_arithmetic, volume_arithmetic.
- 70a3e020-b847-4334-8f31-1a68f95807d8: gaussianMoment_recurrence, gaussianI_sound, main_reference_mass.

All six #print axioms outputs list only propext, Classical.choice, Quot.sound; no sorryAx or project-specific axiom. No external numerical oracle is used. The earlier memory-heavy approaches were replaced by parametric directed folds.

The repository pins Lean v4.34.0-rc2. Local lean, lake and gh were unavailable and GitHub DNS lookup failed, so scripts/check_research.py could not be run locally. These standalone results do not substitute for Research CI at the exact PR head.

## Remaining proof obligations

The exact source phase lower envelope required by #566 remains to be established using the actual dependent law and #542/#563/#567/#568/#569. In particular, identify pathPayment with literalPayment and the reference and phase cost lists with their directed budgets; prove all positivity conditions used in multiplying signed expressions. Then transport the normalized integral estimates to the original per-cell arithmetic, including recursive slabTail and high arcs, and certify all 460 cells and continuous coverage (including the unbounded final m band). Close the saddle/Fourier inversion chain only after these obligations are discharged. The present results remove the Gaussian evaluator soundness obligation, not those remaining source and assembly obligations. No independence of actual paths is assumed.
