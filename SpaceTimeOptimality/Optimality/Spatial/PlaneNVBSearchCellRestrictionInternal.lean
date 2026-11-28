module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellRestrictLp
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellL2RestrictionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2InvariantInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2ExhaustiveInternal

/-! Physical scalar and vector restriction to every node in the planar
search forest, including internal nodes and descendants of fine leaves. -/

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem planeNVBSearchCellRestrictLp_ae_internal {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} (h : ν ≤ μ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Lp E 2 μ) : ⇑(planeNVBSearchCellRestrictLpInternal h E g)=ᵐ[ν] g :=
  ((Lp.memLp g).mono_measure h).coeFn_toLp

theorem PlaneNVBInitialV2.searchCellMeasure_le_domain_internal {Ω : Opens NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (n : PlaneNVBNode r) :
    volume.restrict (a.nodeTriangle n).triangle.closedInterior≤volume.restrict (Ω : Set NVBPlane) := by
  let M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a :=
    ⟨PlaneNVBRawForestMeshV2.fullGeneration a n.path.length,
      PlaneNVBRawForestMeshV2.fullGeneration_isConforming a n.path.length⟩
  exact M.leaf_volume_restrict_le_domain_internal n
    (PlaneNVBRawForestMeshV2.mem_fullGeneration_leafNodes_of_path_length a n)

end SpaceTimeOptimality.Optimality
