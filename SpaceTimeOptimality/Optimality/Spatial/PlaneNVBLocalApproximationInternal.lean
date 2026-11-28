module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalApproximationInputsInternal

/-! Pointwise control of the actual spatial mass projector by distance to
a fine energy-space function and its local best gradient approximations. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

theorem PlaneNVBMeshV2.localMassProjector_fixes_internal
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q})
    (v : planeNVBConformingFESubmoduleInternal p M) : M.massProjectorInternal p v.val=v := by
  letI := planeNVBConformingFESubmodule_finiteDimensional_internal p M
  exact heatEnergyLiftMassProjector_fixes_internal
    (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (spatialH10ValueContinuousInternal_injective _ _) _ v

private theorem error_le_best {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (W : Submodule ℝ V) [FiniteDimensional ℝ W] (P : V →L[ℝ] V) (C : ℝ) (hC : 0≤C)
    (stable : ∀ v,‖P v‖≤C*‖v‖) (fixed : ∀ v : W,P v.val=v.val) (w z : V) :
    ‖w-P w‖≤(1+C)*(‖w-z‖+Metric.infDist z (W : Set _)) := by
  let v := W.orthogonalProjectionOnto z
  have hfix : P v.val=v.val := fixed v
  have hr : w-P w=(w-v.val)-P (w-v.val) := by rw [map_sub,hfix,sub_sub_sub_cancel_right]
  have hz : ‖z-v.val‖=Metric.infDist z (W : Set _) := by
    exact (dist_eq_norm z v.val).symm.trans (W.dist_starProjection_eq_infDist z)
  have hp : ‖P (w-v.val)‖≤C*‖w-v.val‖ := stable (w-v.val)
  change ‖w-P w‖≤_
  rw [hr]
  calc
    _ ≤ ‖w-v.val‖+C*‖w-v.val‖ := (norm_sub_le _ _).trans (add_le_add (le_refl _) hp)
    _ = (1+C)*‖w-v.val‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((norm_sub_le_norm_sub_add_norm_sub w z v.val).trans_eq (congrArg (‖w-z‖+·) hz)) (by linarith)

theorem PlaneNVBMeshV2.localMassProjector_error_le_internal
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q})
    (C : ℝ) (hC : 0≤C) (hs : M.localMassProjectorStableInternal p C)
    (w z : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) :
    ‖w-(M.massProjectorInternal p w).val‖≤(1+C)*(‖w-z‖+
      Metric.infDist z (planeNVBConformingFESubmoduleInternal p M : Set _)) := by
  let W := planeNVBConformingFESubmoduleInternal p M
  letI : FiniteDimensional ℝ W := planeNVBConformingFESubmodule_finiteDimensional_internal p M
  let P := W.subtypeL.comp (M.massProjectorInternal p)
  exact error_le_best W P C hC hs (fun v => congrArg Subtype.val (M.localMassProjector_fixes_internal p v)) w z

theorem PlaneNVBMeshV2.localMassProjector_sq_le_internal
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q})
    (C L : ℝ) (hC : 0≤C) (hL : 1≤L) (hs : M.localMassProjectorStableInternal p C)
    (w z : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hl : (Metric.infDist z (planeNVBConformingFESubmoduleInternal p M : Set _))^2≤L*M.localGradientErrorSqInternal p z) :
    ‖w-(M.massProjectorInternal p w).val‖^2≤
      2*(1+C)^2*L*(‖w-z‖^2+M.localGradientErrorSqInternal p z) := by
  let b := Metric.infDist z (planeNVBConformingFESubmoduleInternal p M : Set _)
  have h := pow_le_pow_left₀ (norm_nonneg _) (M.localMassProjector_error_le_internal p C hC hs w z) 2
  change _≤((1+C)*(‖w-z‖+b))^2 at h
  rw [mul_pow] at h
  have h2 : (‖w-z‖+b)^2≤2*(‖w-z‖^2+b^2) := by nlinarith only [sq_nonneg (‖w-z‖-b)]
  have h3 : ‖w-z‖^2+b^2≤L*(‖w-z‖^2+M.localGradientErrorSqInternal p z) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) hL) hl
  calc
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    _ = 2*(1+C)^2*(‖w-z‖^2+b^2) := by ring
    _ ≤ 2*(1+C)^2*(L*(‖w-z‖^2+M.localGradientErrorSqInternal p z)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

end SpaceTimeOptimality.Optimality
