module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBVertexStarsConnectedInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFullMassProjectorInternal

/-! The source forms of Dirichlet localization and the Scott–Zhang estimate on the planar forest. -/

public section

open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1≤q})

/-- Veeser's Dirichlet localization on the fixed planar family. Shape and
connectivity follow from the initial polygon and its conforming refinement. -/
theorem planeNVB_localization_physical_iff_internal :
    (∃ L : ℝ,1≤L ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (z : SpatialH10 ⟨2,by decide⟩ Ω),
      (Metric.infDist z (planeNVBConformingFESubmoduleInternal p M : Set _))^2 ≤
        L * ∑ l : Fin M.val.leafNodes.length,
          let n := M.val.leafNodes.get l
          let g := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane
            (SpatialH10.gradient ⟨2,by decide⟩ Ω z)
          ‖g-(a.nodeTriangle n).searchGradientProjectorInternal p.val g‖^2) ↔
    PlaneNVBLocalVeeserFamilyInternal a p := by
  constructor
  · rintro ⟨L,hL,localBound⟩ σ hσ
    exact ⟨L,hL,fun M _ _ z => localBound M z⟩
  · exact planeNVBLocalVeeser_uniform_internal a p (planeNVBLocalLipschitzStars_internal a)

/-- The companion Scott–Zhang estimate, with the physical inverse-diameter
mass norm and one fixed coefficient before all descendant meshes. -/
theorem planeNVB_scottZhang_physical_iff_internal :
    (∃ C : ℝ,0<C ∧ ∀ M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      ∃ J : SpatialH10 ⟨2,by decide⟩ Ω →L[ℝ] planeNVBConformingFESubmoduleInternal p M,
      ∀ z, M.fullInvDiameterMassNormInternal (z.value.val-(J z).val.value.val)+‖J z‖≤C*‖z‖) ↔
    PlaneNVBLocalScottZhangFamilyInternal a p := by
  unfold PlaneNVBLocalScottZhangFamilyInternal
  simp only [PlaneNVBMeshV2.fullInvDiameterMassNorm_eq_internal]

end SpaceTimeOptimality.Optimality
