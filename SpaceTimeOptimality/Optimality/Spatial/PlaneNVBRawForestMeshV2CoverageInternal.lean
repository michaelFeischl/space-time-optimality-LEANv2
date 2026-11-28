module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRootSplitTreeV2CoverageInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2LeafNodes
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2CellsAnchor
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInitialV2GeometryInternal
public import Mathlib.Data.List.FinRange

/-!
# Physical closed-cell coverage for corrected planar V2 forests

Every unrestricted finite V2 forest selection covers the closure of its
initial domain. Conformity is independent of this coverage theorem.
-/

public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- Every raw finite V2 forest selection covers the closed physical domain. -/
theorem leafNodes_closed_cells_cover {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBRawForestMeshV2 a) :
    (⋃ node ∈ M.leafNodes,
      (a.nodeTriangle node).triangle.closedInterior) = closure Ω := by
  calc
    (⋃ node ∈ M.leafNodes,
      (a.nodeTriangle node).triangle.closedInterior) =
        ⋃ i : Fin r, ⋃ node ∈ (M.rootTree i).leafNodes,
          (a.nodeTriangle node).triangle.closedInterior := by
            ext x
            have hmem (node : PlaneNVBNode r) :
                node ∈ M.leafNodes ↔
                  ∃ i : Fin r, node ∈ (M.rootTree i).leafNodes := by
              simp [leafNodes, List.mem_flatMap]
            simp only [Set.mem_iUnion]
            constructor
            · rintro ⟨node, hnode, hx⟩
              obtain ⟨i, hi⟩ := (hmem node).mp hnode
              exact ⟨i, node, hi, hx⟩
            · rintro ⟨i, node, hi, hx⟩
              exact ⟨node, (hmem node).mpr ⟨i, hi⟩, hx⟩
    _ = ⋃ i : Fin r, (a.val i).triangle.closedInterior := by
      congr 1
      funext i
      exact (a.rootSplitTree_closed_cells_cover (M.rootTree i)).symm
    _ = closure Ω := a.closed_root_cells_eq_closure_domain

/-- The enumerated V2 physical cells cover the same closed domain. -/
theorem cells_cover {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBRawForestMeshV2 a) :
    (⋃ cell ∈ M.cells, cell) = closure Ω := by
  calc
    (⋃ cell ∈ M.cells, cell) =
        ⋃ node ∈ M.leafNodes,
          (a.nodeTriangle node).triangle.closedInterior := by
            ext x
            simp [cells, List.mem_map]
    _ = closure Ω := M.leafNodes_closed_cells_cover

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
