import Swarm.Contributions.BBFM7OuterUnconditionalCurvature

/-! Recovered damping: deterministic interpolation between the original
and worst-path reserves. The recovery variable is allowed to be dependent
on the Taylor error. No independence assumption is used. -/
namespace Swarm.BBFM7.ModerateRecoveredDamping
noncomputable section

theorem recovered_exp_linear (R H Y : ℝ) (hy : 0 ≤ Y) (hh : Y ≤ H) :
    Real.exp (-R + Y) ≤ Real.exp (-R) + Y * Real.exp (-R + H) := by
  have ht : 1 - Real.exp (-Y) ≤ Y := by
    linarith [Real.add_one_le_exp (-Y)]
  have he : Real.exp (-R + Y) ≤ Real.exp (-R + H) :=
    Real.exp_le_exp.mpr (by linarith)
  have hp := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-R + Y)).le
  have heq : Real.exp (-Y) * Real.exp (-R + Y) = Real.exp (-R) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-R + Y) ≤ Real.exp (-R) + Y * Real.exp (-R + Y) := by
      rw [sub_mul, one_mul, heq] at hp
      linarith
    _ ≤ Real.exp (-R) + Y * Real.exp (-R + H) :=
      add_le_add_right (mul_le_mul_of_nonneg_left he hy) (Real.exp (-R))

/-- Two independent deterministic reserves imply a clipped loss payment.
C is the number of groups surviving omissions, L the original merge count.
U and V are valid lower payments per original pair and merged singleton. -/
theorem clipped_group_payment (D C L U V : ℝ)
    (_hc : 0 ≤ C) (_hl : 0 ≤ L) (_hu : 0 ≤ U) (_hv : 0 ≤ V)
    (h₁ : D ≤ Real.exp (-(C * U - (U - min U V) * L)))
    (h₂ : D ≤ Real.exp (-(C * min U V))) :
    D ≤ Real.exp (-(C * U - (U - min U V) * min C L)) := by
  by_cases h : C ≤ L
  · rw [min_eq_left h]
    convert h₂ using 2
    ring
  · rw [min_eq_right (le_of_not_ge h)]
    exact h₁

theorem recovered_weighted (R H Y W : ℝ)
    (hy : 0 ≤ Y) (hh : Y ≤ H) (hw : 0 ≤ W) :
    W * Real.exp (-R + Y) ≤
      W * Real.exp (-R) + (W * Y) * Real.exp (-R + H) := by
  calc
    _ ≤ W * (Real.exp (-R) + Y * Real.exp (-R + H)) :=
      mul_le_mul_of_nonneg_left (recovered_exp_linear R H Y hy hh) hw
    _ = _ := by ring

/-- The clipped loss is bounded both by the number of surviving groups
and by the actual number of merged groups. -/
theorem clipped_loss_bounds (C L U V : ℝ)
    (hc : 0 ≤ C) (hl : 0 ≤ L) :
    0 ≤ (U - min U V) * min C L ∧
    (U - min U V) * min C L ≤ (U - min U V) * C ∧
    (U - min U V) * min C L ≤ (U - min U V) * L := by
  have h : 0 ≤ U - min U V := sub_nonneg.mpr (min_le_left _ _)
  exact ⟨mul_nonneg h (le_min hc hl),
    mul_le_mul_of_nonneg_left (min_le_left _ _) h,
    mul_le_mul_of_nonneg_left (min_le_right _ _) h⟩

end
end Swarm.BBFM7.ModerateRecoveredDamping
