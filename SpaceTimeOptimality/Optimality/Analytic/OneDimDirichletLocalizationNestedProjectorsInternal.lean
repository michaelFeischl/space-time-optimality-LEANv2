module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationProjectorInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimInitialProjectionRefinementInternal

/-! The actual H¹ lifts of nested L² spatial projectors, as used for
the common adjacent-core endpoint value. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0 < m}} [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "H" => SpatialL2 n₁ D.openDomain

/-- Coarse/fine nested lifted L² projections commute to the coarse
projector in both orders. This includes an unchanged endpoint. -/
theorem OneDimForestMesh.dirichletProjector_comp_of_refines_internal
    {M N : OneDimForestMesh D roots} (h : M.Refines N) (p : {q : ℕ // 1 ≤ q}) (x : V) :
    let P := M.dirichletSpatialProjectorLinearInternal p
    let Q := N.dirichletSpatialProjectorLinearInternal p
    P (Q x)=P x ∧ Q (P x)=P x := by
  intro P Q
  let K := spatialH10ValueContinuousInternal n₁ D.openDomain
  let S := oneDimConformingFESpaceL2Submodule D roots p M
  let T := oneDimConformingFESpaceL2Submodule D roots p N
  have hf := oneDimConformingFESpace_subset_of_refines (domain:=D) (rootCount:=roots) p h
  have hST : S≤T := by
    intro v hv
    change v∈(S : Set H) at hv
    change v∈(T : Set H)
    rw [oneDimConformingFESpaceL2Submodule_coe] at hv ⊢
    obtain ⟨w,hw,rfl⟩ := hv
    exact ⟨w,hf hw,rfl⟩
  have hproj (R : OneDimForestMesh D roots) (z : V) :
      K (R.dirichletSpatialProjectorLinearInternal p z)=(oneDimConformingFESpaceL2Submodule D roots p R).starProjection (K z) :=
    ((oneDimSpatialH10Projection_iff D roots p R z _).mpr rfl).2.trans (oneDimSpatialL2Projection_eq_starProjection D roots p R _)
  constructor
  · apply spatialH10ValueContinuousInternal_injective n₁ D.openDomain
    change K (P (Q x))=K (P x)
    rw [hproj M,hproj N,hproj M]
    exact congrArg (fun B : H →L[ℝ] H => B (K x)) (Submodule.starProjection_comp_starProjection_of_le hST)
  · apply spatialH10ValueContinuousInternal_injective n₁ D.openDomain
    change K (Q (P x))=K (P x)
    rw [hproj N,hproj M]
    exact T.starProjection_eq_self_iff.mpr (hST (S.starProjection_apply_mem (K x)))

/-- An endpoint discrepancy belongs to the kernel of the core
projection. The norm uses H¹ stability only at the actual finer
endpoint join where the value was computed. -/
theorem OneDimForestMesh.dirichletEndpointDiscrepancy_internal {M N : OneDimForestMesh D roots}
    (h : M.Refines N) (p : {q : ℕ // 1 ≤ q}) (C : ℝ)
    (hs : ∀ z : V,‖oneDimSpatialH10Projection D roots p N z‖≤C*‖z‖) (x : V) :
    let P := M.dirichletSpatialProjectorLinearInternal p
    let Q := N.dirichletSpatialProjectorLinearInternal p
    P (Q x-P x)=0 ∧ ‖Q x-P x‖≤C*‖x-P x‖ := by
  intro P Q
  obtain ⟨hPQ,hQP⟩ := dirichletProjector_comp_of_refines_internal h p x
  have hPP := (dirichletProjector_comp_of_refines_internal M.refines_refl p x).1
  constructor
  · rw [map_sub,hPQ,hPP,sub_self]
  · have hq : Q (x-P x)=Q x-P x := by rw [map_sub,hQP]
    rw [← hq]
    exact hs _

end SpaceTimeOptimality.Optimality
