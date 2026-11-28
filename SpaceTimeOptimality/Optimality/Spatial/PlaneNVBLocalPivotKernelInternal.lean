module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalQuasiInterpolationInternal

/-! The physical H⁻¹ pivot on the kernel of the spatial mass projector
gains two powers of the core's maximum cell diameter. -/

public section

open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

private theorem inner_le_of_approx {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (K : V →L[ℝ] H) (W : Submodule ℝ V) (A : ℝ) (hA : 0≤A)
    (approx : ∀ z : V,∃ v : W,‖K z-K v.val‖≤A*‖z‖)
    (g : V) (orth : ∀ v : W,⟪K g,K v.val⟫_ℝ=0) (z : V) :
    ‖⟪K g,K z⟫_ℝ‖≤(A^2*‖g‖)*‖z‖ := by
  have he (u : V) (v : W) : ⟪K g,K u⟫_ℝ=⟪K g,K u-K v.val⟫_ℝ := by rw [inner_sub_right,orth v,sub_zero]
  obtain ⟨v,hv⟩ := approx g
  have hg : ‖K g‖≤A*‖g‖ := by
    by_cases h0 : ‖K g‖=0
    · rw [h0]; exact mul_nonneg hA (norm_nonneg _)
    have hb : ‖K g‖*‖K g‖≤‖K g‖*‖K g-K v.val‖ := by
      calc
        _ = ‖⟪K g,K g⟫_ℝ‖ := by rw [real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),pow_two]
        _ ≤ _ := (congrArg norm (he g v)).le.trans (norm_inner_le_norm _ _)
    exact (le_of_mul_le_mul_left hb (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).trans hv
  obtain ⟨v,hv⟩ := approx z
  rw [he z v]
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul hg hv (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).trans_eq (by ring))

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

theorem PlaneNVBMeshV2.localMassProjector_pair_internal
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q})
    (g : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) (v : planeNVBConformingFESubmoduleInternal p M) :
    let K := spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
    ⟪K v.val,K (M.massProjectorInternal p g).val⟫_ℝ=⟪K v.val,K g⟫_ℝ := by
  letI := planeNVBConformingFESubmodule_finiteDimensional_internal p M
  exact heatEnergyLiftMassProjector_pair_internal _ (spatialH10ValueContinuousInternal_injective _ _) _ g v

/-- Uniform second-order pivot gain, with the spatial approximation
constant fixed before choosing a mesh, diameter bound and kernel vector. -/
theorem planeNVBLocalPivot_twoPowers_internal
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q})
    (h : PlaneNVBLocalScottZhangFamilyInternal a p) :
    ∃ C : ℝ,0<C ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (H : ℝ),0≤H →
      (∀ l : Fin M.val.leafNodes.length,Metric.diam (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior≤H) →
      ∀ g : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω,M.massProjectorInternal p g=0 →
        ‖spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω g.value.val‖≤C*H^2*‖g‖ := by
  obtain ⟨A,hA,ha⟩ := planeNVBLocalScottZhang_firstOrder_internal a p h
  refine ⟨A^2,sq_pos_of_pos hA,?_⟩
  intro M H hH hd g hg
  let K := spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
  let W := planeNVBConformingFESubmoduleInternal p M
  have approx (z : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) : ∃ v : W,‖K z-K v.val‖≤(A*H)*‖z‖ := by
    obtain ⟨v,hv⟩ := ha M H hH hd z
    refine ⟨v,?_⟩
    simpa only [K,spatialH10ValueContinuousInternal_apply] using hv
  have orth (v : W) : ⟪K g,K v.val⟫_ℝ=0 := by
    have hpair := M.localMassProjector_pair_internal p g v
    change ⟪K v.val,K (M.massProjectorInternal p g).val⟫_ℝ=⟪K v.val,K g⟫_ℝ at hpair
    rw [hg,Submodule.coe_zero,map_zero,inner_zero_right] at hpair
    exact (real_inner_comm _ _).trans hpair.symm
  let D : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω →L[ℝ] ℝ := spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω g.value.val
  change ‖D‖≤_
  apply D.opNorm_le_bound (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (norm_nonneg _))
  intro z
  have he : D z=⟪K g,K z⟫_ℝ := by
    exact (spatialGelfandPivotCLMInternal_apply_apply ⟨2,Nat.zero_lt_succ 1⟩ Ω g.value.val z).trans
      (congrArg₂ (inner ℝ) (spatialH10ValueContinuousInternal_apply ⟨2,Nat.zero_lt_succ 1⟩ Ω g).symm
        (spatialH10ValueContinuousInternal_apply ⟨2,Nat.zero_lt_succ 1⟩ Ω z).symm)
  rw [he]
  simpa only [mul_pow] using inner_le_of_approx K W (A*H) (mul_nonneg hA.le hH) approx g orth z

end SpaceTimeOptimality.Optimality
