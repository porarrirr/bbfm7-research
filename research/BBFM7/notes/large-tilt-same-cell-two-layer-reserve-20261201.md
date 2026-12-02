# Same ten-cell variance and two-layer damping transport

Refs #1, #228, #442, #476, #507, #508, #511, #512, #516.
No new partition, count cap, weight, or source-law approximation.

In the existing ten cells [L/288,Z/288] and N=m*z, the verified #508 reserve is
R2=(191/192)*m*v(z)+(22/3)*floor(m/2)*v(z^4). For m>=2048,
floor(m/2)>=m*(1-2/2048)/2. Thus
R2/N >= (191/192)/(1+(Z/288))^2+
(11/3)*(1-2/2048)*(L/288)^3/(1+(Z/288)^4)^2.
Use the actual #476 continuous upper variance bound with the same cell;
the 6 retained stride upper ratios are rounded upward on the unchanged
10^6 grid and the uniform omitted tail is <=10^-12. The integer variance
numerator is sum(2*w*upperRow[w])+1. Verify each ratio separately rather
than computing a large rational sum. The literal normalized rate table
is directed downward. This proves the paper-level actual d*V<=R2
transport with the same physical cell as the moments. The new Lean
candidate actual_same_cell_damping has only those physical hypotheses,
and actual_same_cell_variance_upper targets literal refVariance.

Independent exact Python Fraction replay of #507 note, reproducing the
original ten margins before changing ONLY G/(2*vu) to
((191/192)*rs[0]['Vlo']+(11/3)*(1-2/2048)*rs[1]['Wlo'])/vu
with the same down rounding. Original minimum 100327/500000 is reproduced;
new d numerator table (den 10^6): 470752, 451699, 407924, 325127, 302633, 291630, 278417, 269359, 263668, 260600.
New margins (den 10^6): 450998,200654,220191,222141,206330,216620,207919,202066,206116,220150.
10/10 >1/5, unchanged exact minimum 100327/500000.
No scalar acceptance theorem claimed: the quartic/cubic transport, Gaussian
and tail rounding soundness, scalar kernel replay and #479 integral endpoint
remain. No external diagnostic is used as an assumption in the Lean source.

Ported the generic #476 PolarDyadicBudget with the two directly reported
CI fixes (run 46623763306: unnecessary sequencing; malformed real cast).
No 32-cell proof imported. New AdaptiveTwoLayerReserveData and bridge
reuse the same integer cell endpoints from the #516 repair. Local Lean
unavailable; this is an uncompiled candidate pending exact-head CI.
