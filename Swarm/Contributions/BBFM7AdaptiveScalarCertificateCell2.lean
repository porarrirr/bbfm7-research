import Swarm.Contributions.BBFM7AdaptiveScalarCertificateData

namespace Swarm.BBFM7.AdaptiveScalarCertificate.Cell2

set_option maxRecDepth 10000

private theorem check_vl_pos : 0 < (data 2).vl := by
  decide +kernel

private theorem check_vu_bound : (data 2).vu ≤ 5 := by
  decide +kernel

private theorem check_vl_vu : (data 2).vl ≤ (data 2).vu := by
  decide +kernel

private theorem check_n_pos : 0 < (data 2).n := by
  decide +kernel

private theorem check_nr_pos : 0 < (data 2).nr := by
  decide +kernel

private theorem check_nr_sq : (data 2).nr^2 ≤ (data 2).n := by
  decide +kernel

private theorem check_jc_nonneg : 0 ≤ (data 2).jc := by
  decide +kernel

private theorem check_qc_nonneg : 0 ≤ (data 2).qc := by
  decide +kernel

private theorem check_D_nonneg : 0 ≤ (data 2).D := by
  decide +kernel

private theorem check_v0_pos : 0 < (data 2).v0 := by
  decide +kernel

private theorem check_v0_lower : (data 2).v0 ≤ (data 2).vl*(data 2).n := by
  decide +kernel

private theorem check_q_nonneg : 0 ≤ (data 2).q := by
  decide +kernel

private theorem check_c2_nonneg : 0 ≤ (data 2).c2 := by
  decide +kernel

private theorem check_c4_nonneg : 0 ≤ (data 2).c4 := by
  decide +kernel

private theorem check_c6_nonneg : 0 ≤ (data 2).c6 := by
  decide +kernel

private theorem check_d_pos : 0 < (data 2).d := by
  decide +kernel

private theorem check_dh_pos : 0 < (data 2).dh := by
  decide +kernel

private theorem check_s0_pos : 0 < (data 2).s0 := by
  decide +kernel

private theorem check_cutoff : 16*(data 2).s0^2 ≤ (data 2).v0 := by
  decide +kernel

private theorem check_q_guard : (data 2).qc ≤ (data 2).q*((data 2).vl^2*(data 2).n) := by
  decide +kernel

private theorem check_c2_guard : (32/31:ℚ)*(data 2).D^2 ≤ (data 2).c2*(2*(data 2).vl) := by
  decide +kernel

private theorem check_c4_guard : (32/31:ℚ)*(data 2).D*(data 2).jc ≤ (data 2).c4*(6*(data 2).nr*(data 2).vl^2) := by
  decide +kernel

private theorem check_c6_guard : (32/31:ℚ)*(data 2).jc^2 ≤ (data 2).c6*(72*(data 2).n*(data 2).vl^3) := by
  decide +kernel

private theorem check_dh_guard : (data 2).dh*(data 2).vu ≤ (9/10:ℚ)*((data 2).root-2/(data 2).n) := by
  decide +kernel

private theorem check_b0_nonneg : 0 ≤ (data 2).b0 := by
  decide +kernel

private theorem check_bd_nonneg : 0 ≤ (data 2).bd := by
  decide +kernel

private theorem check_b0_sq : 1 ≤ (1/2:ℚ)*(data 2).b0^2 := by
  decide +kernel

private theorem check_bd_sq : 1 ≤ (data 2).d*(data 2).bd^2 := by
  decide +kernel

private theorem check_x0_nonneg : 0 ≤ (data 2).x0 := by
  decide +kernel

private theorem check_xh_nonneg : 0 ≤ (data 2).xh := by
  decide +kernel

private theorem check_x0_bound : (data 2).x0 ≤ (1/2:ℚ)*(data 2).s0^2 := by
  decide +kernel

private theorem check_xh_bound : (data 2).xh ≤ (data 2).dh*(data 2).s0^2 := by
  decide +kernel

private theorem check_e0_guard : 1 ≤ (data 2).e0*(1+(data 2).x0/16)^16 := by
  decide +kernel

private theorem check_eh_guard : 1 ≤ (data 2).eh*(1+(data 2).xh/16)^16 := by
  decide +kernel

private theorem check_t0_guard : (data 2).e0*((data 2).s0/(2*(1/2:ℚ))+1/(4*(1/2:ℚ)^2*(data 2).s0)) ≤ (data 2).t0 := by
  decide +kernel

private theorem check_th_guard : (data 2).eh*((data 2).s0/(2*(data 2).dh)+1/(4*(data 2).dh^2*(data 2).s0)) ≤ (data 2).th := by
  decide +kernel

private theorem check_i04_guard : (3/(4*(1/2:ℚ)^2))*(data 2).b0 ≤ (data 2).i04 := by
  decide +kernel

private theorem check_i06_guard : (15/(8*(1/2:ℚ)^3))*(data 2).b0 ≤ (data 2).i06 := by
  decide +kernel

private theorem check_id4_guard : (3/(4*(data 2).d^2))*(data 2).bd ≤ (data 2).id4 := by
  decide +kernel

private theorem check_id6_guard : (15/(8*(data 2).d^3))*(data 2).bd ≤ (data 2).id6 := by
  decide +kernel

private theorem check_id8_guard : (105/(16*(data 2).d^4))*(data 2).bd ≤ (data 2).id8 := by
  decide +kernel

private theorem check_i04_nonneg : 0 ≤ (data 2).i04 := by
  decide +kernel

private theorem check_margin : (data 2).th+1/50000+3/50+(data 2).t0+(data 2).i04/(12*(data 2).v0)+(data 2).q*(data 2).i06+(data 2).c2*(data 2).id4+(data 2).c4*(data 2).id6+(data 2).c6*(data 2).id8 ≤ 5/4 := by
  decide +kernel

theorem certified : Cert (data 2) :=
  ⟨check_vl_pos, check_vu_bound, check_vl_vu, check_n_pos, check_nr_pos, check_nr_sq, check_jc_nonneg, check_qc_nonneg, check_D_nonneg, check_v0_pos, check_v0_lower, check_q_nonneg, check_c2_nonneg, check_c4_nonneg, check_c6_nonneg, check_d_pos, check_dh_pos, check_s0_pos, check_cutoff, check_q_guard, check_c2_guard, check_c4_guard, check_c6_guard, check_dh_guard, check_b0_nonneg, check_bd_nonneg, check_b0_sq, check_bd_sq, check_x0_nonneg, check_xh_nonneg, check_x0_bound, check_xh_bound, check_e0_guard, check_eh_guard, check_t0_guard, check_th_guard, check_i04_guard, check_i06_guard, check_id4_guard, check_id6_guard, check_id8_guard, check_i04_nonneg, check_margin⟩

end Swarm.BBFM7.AdaptiveScalarCertificate.Cell2
