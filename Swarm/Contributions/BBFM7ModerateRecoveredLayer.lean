import Swarm.Contributions.BBFM7ModerateRecoveredDamping

namespace Swarm.BBFM7.ModerateRecoveredDamping
open RetainedFourier RetainedFourier.GoodPath RetainedFourier.AllPathReserve
noncomputable section

private lemma map_replicate_sum (f : ℝ × ℝ → ℝ) (n : ℕ) (x : ℝ × ℝ) :
    ((List.replicate n x).map f).sum = (n : ℝ) * f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.map_cons, List.sum_cons, ih, Nat.cast_succ]
    ring

/-- Actual Bernoulli layer, with no root deletion. Each artificial payment
is a lower bound on its actual angular cost. -/
theorem layer_two_weights (a : Layer) (ha : LayerOK a)
    (hd : a.deleted = 0) (hw : 0 < a.stride)
    (theta U V B : ℝ) (hB : 0 ≤ B)
    (hUB : U/2 ≤ B) (hVB : V ≤ B)
    (hU : U/2 ≤ angular theta (probability a.tilt,a.stride))
    (hV : V ≤ angular theta (probability (a.tilt^2),2*a.stride))
    (k : ℕ) :
    retained k ((layerBits a).map (fun x => bernoulli x.1 (x.2*theta))) ≤
      Real.exp (-(((a.cap:ℝ)-(a.lag:ℝ))*U+(a.lag:ℝ)*V-(k:ℝ)*B)) := by
  let f : ℝ × ℝ → ℝ := fun x => if x.2 = a.stride then U/2 else V
  have hs : 2*a.stride ≠ a.stride := by linarith
  have hf : ∀ x ∈ layerBits a, f x ≤ B ∧
      (bernoulli x.1 (x.2*theta)).damp ≤ Real.exp (-1*f x) := by
    intro x hx
    unfold layerBits at hx
    rcases List.mem_append.mp hx with h | h
    · obtain rfl := eq_of_replicate_mem _ _ _ h
      refine ⟨by simpa [f] using hUB, ?_⟩
      change Real.exp (-(angular theta (probability a.tilt,a.stride))) ≤ _
      apply Real.exp_le_exp.mpr
      simp [f]
      linarith
    · obtain rfl := eq_of_replicate_mem _ _ _ h
      refine ⟨by simpa [f,hs] using hVB, ?_⟩
      change Real.exp (-(angular theta (probability (a.tilt^2),2*a.stride))) ≤ _
      apply Real.exp_le_exp.mpr
      simp [f,hs]
      linarith
  have hsum : ((layerBits a).map f).sum =
      ((a.cap:ℝ)-(a.lag:ℝ))*U+(a.lag:ℝ)*V := by
    rw [layerBits,hd,Nat.sub_zero,List.map_append,List.sum_append,
      map_replicate_sum,map_replicate_sum,Nat.cast_mul,Nat.cast_sub ha.1]
    simp [f,hs]
    ring
  have h := retained_weight_payment (layerBits a) theta 1 B zero_le_one hB
    f (layer_probs a ha) hf k
  rw [hsum] at h
  simpa only [neg_mul,one_mul] using h

/-- A clipped lag-dependent reserve for the literal layer. No free
retained-damping hypothesis remains. -/
theorem layer_recovered (a : Layer) (ha : LayerOK a)
    (hd : a.deleted = 0) (hw : 0 < a.stride)
    (theta U V : ℝ) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hU : U/2 ≤ angular theta (probability a.tilt,a.stride))
    (hV : V ≤ angular theta (probability (a.tilt^2),2*a.stride))
    (k : ℕ) (hk : k ≤ a.cap) :
    retained k ((layerBits a).map (fun x => bernoulli x.1 (x.2*theta))) ≤
      Real.exp (-(((a.cap-k:ℕ):ℝ)*U -
        (U-min U V)*min ((a.cap-k:ℕ):ℝ) (a.lag:ℝ))) := by
  let g := min U V
  have hg : 0 ≤ g := le_min hu hv
  have hgu : g ≤ U := min_le_left _ _
  have hgv : g ≤ V := min_le_right _ _
  have h₁ := layer_two_weights a ha hd hw theta U g U hu
    (by linarith) hgu hU (hgv.trans hV) k
  have h₂ := layer_two_weights a ha hd hw theta g g g hg
    (by linarith) le_rfl (by linarith) (hgv.trans hV) k
  apply clipped_group_payment _ _ _ U V (Nat.cast_nonneg _) (Nat.cast_nonneg _) hu hv
  · rw [Nat.cast_sub hk]
    convert h₁ using 2
    dsimp [g]
    ring
  · rw [Nat.cast_sub hk]
    convert h₂ using 2
    dsimp [g]
    ring

end
end Swarm.BBFM7.ModerateRecoveredDamping
