module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBVertexStarChainInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBVertexSectorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PolygonalConnectedNeighborhoodInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalApproximationInputsInternal

/-! Every vertex star in a conforming NVB triangulation of the given
Lipschitz polygon is connected by full edges containing that vertex. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The polygonal boundary charts discharge the geometric applicability
premise in the cited localization inequality on every descendant mesh. -/
theorem planeNVBLocalLipschitzStars_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) :
    PlaneNVBLocalLipschitzStarsInternal a := by
  intro M z
  dsimp only
  intro i j
  obtain ⟨ε, hε, chain⟩ := M.vertexStar_chain_of_connected_internal z
  have hzcl : z ∈ closure (Ω : Set NVBPlane) := by
    rw [← M.val.leafNodes_closed_cells_cover]
    apply mem_iUnion_of_mem (M.val.leafNodes.get i.val)
    apply mem_iUnion_of_mem (List.get_mem _ i.val)
    obtain ⟨k, hk⟩ := i.property
    exact (congrArg (fun x => x ∈ (a.nodeTriangle (M.val.leafNodes.get i.val)).triangle.closedInterior) hk).mp
      ((a.nodeTriangle (M.val.leafNodes.get i.val)).triangle.point_mem_closedInterior k)
  obtain ⟨C, δ, hδ, connected, sub, avoid, contains⟩ :=
    polygonal_connected_punctured_neighborhood_internal a.property.1 z hzcl ε hε
  apply chain C connected sub avoid _ i j
  intro l
  obtain ⟨x, hxΩ, hxδ, hxne, hxcell⟩ := M.vertex_sector_neighborhood_internal l.val z l.property δ hδ
  exact ⟨x, contains ⟨⟨hxΩ, hxδ⟩, fun h => hxne (mem_singleton_iff.mp h)⟩, interior_subset hxcell⟩

end SpaceTimeOptimality.Optimality
