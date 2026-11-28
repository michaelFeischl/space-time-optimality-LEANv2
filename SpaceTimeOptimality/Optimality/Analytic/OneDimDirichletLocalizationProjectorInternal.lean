module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialH10ProjectionCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialL2ProjectionProperties
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotInternal

/-! Apply the literal spatial L² projector to the conforming local
approximation, using only its H¹ stability at this forest. -/

@[expose] public section

open MeasureTheory Set Classical

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0 < m}} [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]

/-- The actual lifted spatial L² projector as a linear map in the
gradient Hilbert space. -/
noncomputable def OneDimForestMesh.dirichletSpatialProjectorLinearInternal (M : OneDimForestMesh D roots)
    (p : {q : ℕ // 1 ≤ q}) : SpatialH10 n₁ D.openDomain →ₗ[ℝ] SpatialH10 n₁ D.openDomain := by
  let P := oneDimSpatialH10Projection D roots p M
  let S := oneDimConformingFESpaceL2Submodule D roots p M
  let K := spatialH10ValueContinuousInternal n₁ D.openDomain
  have h (v) : K (P v)=S.starProjection (K v) := by
    rw [spatialH10ValueContinuousInternal_apply,spatialH10ValueContinuousInternal_apply]
    exact ((oneDimSpatialH10Projection_iff D roots p M v (P v)).mpr rfl).2.trans (oneDimSpatialL2Projection_eq_starProjection D roots p M _)
  refine {toFun:=P,map_add':=?_,map_smul':=?_}
  · intro x y
    apply spatialH10ValueContinuousInternal_injective n₁ D.openDomain
    change K (P (x+y))=K (P x+P y)
    rw [h,map_add,map_add,map_add,h,h]
  · intro r x
    apply spatialH10ValueContinuousInternal_injective n₁ D.openDomain
    change K (P (r • x))=K (r • P x)
    rw [h,map_smul,map_smul,map_smul,h]

theorem OneDimForestMesh.dirichletSpatialProjectorLinear_apply_internal (M : OneDimForestMesh D roots)
    (p : {q : ℕ // 1 ≤ q}) (v : SpatialH10 n₁ D.openDomain) :
    M.dirichletSpatialProjectorLinearInternal p v=oneDimSpatialH10Projection D roots p M v := rfl

private theorem error_le_comparison (M : OneDimForestMesh D roots) (p : {q : ℕ // 1 ≤ q}) (C : ℝ)
    (hstab : ∀ u : SpatialH10 n₁ D.openDomain,‖oneDimSpatialH10Projection D roots p M u‖≤C*‖u‖)
    (w v : SpatialH10 n₁ D.openDomain) (hv : v∈oneDimConformingFESpace D roots p M) :
    ‖w-oneDimSpatialH10Projection D roots p M w‖≤(1+C)*‖w-v‖ := by
  let P := M.dirichletSpatialProjectorLinearInternal p
  have hval : v.value.val ∈ oneDimConformingFESpaceL2 D roots p M := ⟨v,hv,rfl⟩
  have hfix : P v=v := by
    rw [M.dirichletSpatialProjectorLinear_apply_internal]
    exact ((oneDimSpatialH10Projection_iff D roots p M v v).mp
      ⟨hv,(oneDimSpatialL2Projection_apply_of_mem D roots p M v.value.val hval).symm⟩).symm
  have hrew : w-P w=(w-v)-P (w-v) := by rw [map_sub,hfix,sub_sub_sub_cancel_right]
  have hb : ‖P (w-v)‖≤C*‖w-v‖ := hstab (w-v)
  rw [← M.dirichletSpatialProjectorLinear_apply_internal,hrew]
  rw [add_mul,one_mul]
  exact (norm_sub_le (w-v) (P (w-v))).trans (add_le_add (le_refl _) hb)

/-- For any fixed spatial forest with an H¹-stable L² projection,
the source projector error is bounded by distance to the fine field
plus its actual local derivative projection errors. -/
theorem OneDimForestMesh.dirichletProjectorError_le_localGradient_internal
    (M : OneDimForestMesh D roots) (p : {q : ℕ // 1 ≤ q}) (C : ℝ) (hC : 0≤C)
    (hstab : ∀ u : SpatialH10 n₁ D.openDomain,‖oneDimSpatialH10Projection D roots p M u‖≤C*‖u‖)
    (w z : SpatialH10 n₁ D.openDomain) :
    ‖w-oneDimSpatialH10Projection D roots p M w‖≤(1+C)*(‖w-z‖+
      Real.sqrt (∑ c : M.cells.toFinset,let r := oneDimSearchGradientRestrictionInternal M ⟨c.val,List.mem_toFinset.mp c.property⟩ z
        ‖r-c.val.searchCellProjectorInternal p.val true r‖^2)) := by
  obtain ⟨v,hv,he⟩ := M.exists_fe_eq_localGradientError_internal p z
  have hroot : Real.sqrt (‖z-v‖^2)=‖z-v‖ := Real.sqrt_sq (norm_nonneg _)
  rw [← he,hroot]
  exact (error_le_comparison M p C hstab w v hv).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub w z v) (by linarith))

end SpaceTimeOptimality.Optimality
