import Swarm.Contributions.BBFM7AdaptiveScalarCert0
import Swarm.Contributions.BBFM7AdaptiveScalarCert1
import Swarm.Contributions.BBFM7AdaptiveScalarCert2
import Swarm.Contributions.BBFM7AdaptiveScalarCert3
import Swarm.Contributions.BBFM7AdaptiveScalarCert4
import Swarm.Contributions.BBFM7AdaptiveScalarCert5
import Swarm.Contributions.BBFM7AdaptiveScalarCert6
import Swarm.Contributions.BBFM7AdaptiveScalarCert7
import Swarm.Contributions.BBFM7AdaptiveScalarCert8
import Swarm.Contributions.BBFM7AdaptiveScalarCert9

namespace Swarm.BBFM7.AdaptiveScalar

theorem physical_checked (j : Fin 10) : PhysicalCert (data j) (count j) (normWitness j) := by
  fin_cases j
  · exact physical0
  · exact physical1
  · exact physical2
  · exact physical3
  · exact physical4
  · exact physical5
  · exact physical6
  · exact physical7
  · exact physical8
  · exact physical9

theorem scalar_checked (j : Fin 10) : ScalarCert (data j) := by
  fin_cases j
  · exact scalar0
  · exact scalar1
  · exact scalar2
  · exact scalar3
  · exact scalar4
  · exact scalar5
  · exact scalar6
  · exact scalar7
  · exact scalar8
  · exact scalar9

theorem caps_checked (j : Fin 10) : CapsCert j := by
  fin_cases j
  · exact caps0
  · exact caps1
  · exact caps2
  · exact caps3
  · exact caps4
  · exact caps5
  · exact caps6
  · exact caps7
  · exact caps8
  · exact caps9

theorem physical_real (j : Fin 10) : PhysicalCert (realData j) (realCount j) (realWitness j) := by
  have h := physical_checked j
  constructor
  · change 0 < (count j:ℝ)
    exact_mod_cast h.n_pos
  · change 0 ≤ (normWitness j:ℝ)
    exact_mod_cast h.D_nonneg
  · change 0 < ((data j).L:ℝ)
    exact_mod_cast h.L_pos
  · change ((data j).L:ℝ) ≤ ((data j).U:ℝ)
    exact_mod_cast h.LU
  · change ((data j).U:ℝ) ≤ 5
    exact_mod_cast h.U_cap
  · change 0 ≤ ((data j).J:ℝ)
    exact_mod_cast h.J_nonneg
  · change 0 ≤ ((data j).Q4:ℝ)
    exact_mod_cast h.Q_nonneg
  · change 0 ≤ ((data j).root:ℝ)
    exact_mod_cast h.root_nonneg
  · change 0 ≤ ((data j).child:ℝ)
    exact_mod_cast h.child_nonneg
  · change 0 ≤ ((data j).sn:ℝ)
    exact_mod_cast h.sn_nonneg
  · change ((data j).sn:ℝ)^2 ≤ (count j:ℝ)
    exact_mod_cast h.sn_sq
  · change 0 < ((data j).v0:ℝ)
    exact_mod_cast h.v0_pos
  · change ((data j).v0:ℝ) ≤ ((data j).L:ℝ)*(count j:ℝ)
    exact_mod_cast h.v0_bound
  · change 0 < ((data j).s0:ℝ)
    exact_mod_cast h.s0_pos
  · change 16*((data j).s0:ℝ)^2 ≤ ((data j).v0:ℝ)
    exact_mod_cast h.cutoff
  · change 0 < ((data j).d:ℝ)
    exact_mod_cast h.d_pos
  · change 0 < ((data j).dh:ℝ)
    exact_mod_cast h.dh_pos
  · change 0 ≤ ((data j).qq:ℝ)
    exact_mod_cast h.q_nonneg
  · change 0 ≤ ((data j).c2:ℝ)
    exact_mod_cast h.c2_nonneg
  · change 0 ≤ ((data j).c4:ℝ)
    exact_mod_cast h.c4_nonneg
  · change 0 ≤ ((data j).c6:ℝ)
    exact_mod_cast h.c6_nonneg
  · have hh := h.reserve
    unfold reserveRate at hh ⊢
    change ((data j).d:ℝ)*((data j).U:ℝ) ≤ (191/192)*((data j).root:ℝ)+(11/3)*(1-2/2048)*((data j).child:ℝ)
    have hr := (Rat.cast_le (K := ℝ)).mpr hh
    push_cast at hr
    exact hr
  · change ((data j).dh:ℝ)*((data j).U:ℝ) ≤ (9/10)*(((data j).root:ℝ)-2/(count j:ℝ))
    have hr := (Rat.cast_le (K := ℝ)).mpr h.high
    push_cast at hr
    exact hr
  · change ((data j).Q4:ℝ) ≤ ((data j).qq:ℝ)*((data j).L:ℝ)^2*(count j:ℝ)
    exact_mod_cast h.quartic
  · change (32/31)*(normWitness j:ℝ)^2 ≤ ((data j).c2:ℝ)*2*((data j).L:ℝ)
    have hr := (Rat.cast_le (K := ℝ)).mpr h.second
    push_cast at hr
    exact hr
  · change (32/31)*(normWitness j:ℝ)*((data j).J:ℝ) ≤ ((data j).c4:ℝ)*6*((data j).L:ℝ)^2*((data j).sn:ℝ)
    have hr := (Rat.cast_le (K := ℝ)).mpr h.fourth
    push_cast at hr
    exact hr
  · change (32/31)*((data j).J:ℝ)^2 ≤ ((data j).c6:ℝ)*72*((data j).L:ℝ)^3*(count j:ℝ)
    have hr := (Rat.cast_le (K := ℝ)).mpr h.sixth
    push_cast at hr
    exact hr

theorem scalar_real (j : Fin 10) : ScalarCert (realData j) := by
  have h := scalar_checked j
  constructor
  · change 0 ≤ ((data j).b0:ℝ)
    exact_mod_cast h.b0_nonneg
  · change 0 ≤ ((data j).bd:ℝ)
    exact_mod_cast h.bd_nonneg
  · change 22/7 ≤ 4*(1/2)*((data j).b0:ℝ)^2
    have hr := (Rat.cast_le (K := ℝ)).mpr h.b0_sq
    push_cast at hr
    exact hr
  · change 22/7 ≤ 4*((data j).d:ℝ)*((data j).bd:ℝ)^2
    have hr := (Rat.cast_le (K := ℝ)).mpr h.bd_sq
    push_cast at hr
    exact hr
  · change 0 ≤ ((data j).e0:ℝ)
    exact_mod_cast h.e0_nonneg
  · change 0 ≤ ((data j).eh:ℝ)
    exact_mod_cast h.eh_nonneg
  · have hh := h.e0_guard
    change 1 ≤ ((data j).e0:ℝ)*taylor6 ((1/2)*((data j).s0:ℝ)^2)
    unfold taylor6 at hh ⊢
    have hr := (Rat.cast_le (K := ℝ)).mpr hh
    push_cast at hr
    exact hr
  · have hh := h.eh_guard
    change 1 ≤ ((data j).eh:ℝ)*taylor6 (((data j).dh:ℝ)*((data j).s0:ℝ)^2)
    unfold taylor6 at hh ⊢
    exact_mod_cast hh
  · change ((data j).e0:ℝ)*(((data j).s0:ℝ)/(2*(1/2))+1/(4*(1/2)^2*((data j).s0:ℝ))) ≤ ((data j).t0:ℝ)
    have hr := (Rat.cast_le (K := ℝ)).mpr h.t0_guard
    push_cast at hr
    exact hr
  · change ((data j).eh:ℝ)*(((data j).s0:ℝ)/(2*((data j).dh:ℝ))+1/(4*((data j).dh:ℝ)^2*((data j).s0:ℝ))) ≤ ((data j).th:ℝ)
    exact_mod_cast h.th_guard
  · change (3/(4*(1/2)^2))*((data j).b0:ℝ) ≤ ((data j).i04:ℝ)
    have hr := (Rat.cast_le (K := ℝ)).mpr h.i04_guard
    push_cast at hr
    exact hr
  · change (15/(8*(1/2)^3))*((data j).b0:ℝ) ≤ ((data j).i06:ℝ)
    have hr := (Rat.cast_le (K := ℝ)).mpr h.i06_guard
    push_cast at hr
    exact hr
  · change (3/(4*((data j).d:ℝ)^2))*((data j).bd:ℝ) ≤ ((data j).id4:ℝ)
    exact_mod_cast h.id4_guard
  · change (15/(8*((data j).d:ℝ)^3))*((data j).bd:ℝ) ≤ ((data j).id6:ℝ)
    exact_mod_cast h.id6_guard
  · change (105/(16*((data j).d:ℝ)^4))*((data j).bd:ℝ) ≤ ((data j).id8:ℝ)
    exact_mod_cast h.id8_guard
  · change 0 ≤ ((data j).i04:ℝ)
    exact_mod_cast h.i04_nonneg
  · change ((data j).th:ℝ)+1/50000+1/5+((data j).t0:ℝ)+((data j).i04:ℝ)/(12*((data j).v0:ℝ))+((data j).qq:ℝ)*((data j).i06:ℝ)+((data j).c2:ℝ)*((data j).id4:ℝ)+((data j).c4:ℝ)*((data j).id6:ℝ)+((data j).c6:ℝ)*((data j).id8:ℝ) ≤ 5/4
    have hr := (Rat.cast_le (K := ℝ)).mpr h.margin
    push_cast at hr
    exact hr

end Swarm.BBFM7.AdaptiveScalar

#print axioms Swarm.BBFM7.AdaptiveScalar.physical_real
#print axioms Swarm.BBFM7.AdaptiveScalar.scalar_real
#print axioms Swarm.BBFM7.AdaptiveScalar.caps_checked
