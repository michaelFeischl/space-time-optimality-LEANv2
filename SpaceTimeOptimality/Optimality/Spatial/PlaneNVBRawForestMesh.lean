module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRootSplitTree
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshLeafNodesAnchor
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInitialRootGeometry
public import Mathlib.Data.List.FinRange

/-!
# Raw finite planar NVB forest meshes

One finite full-binary tree is chosen independently at each fixed initial root.
Conformity of the resulting physical leaves is a separate property.
-/

public section

open Set

namespace SpaceTimeOptimality.Optimality

namespace PlaneNVBRawForestMesh

/-- Complete physical closed cells of the selected leaf histories. -/
@[expose] noncomputable def cells {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitial Ω r} (M : PlaneNVBRawForestMesh a) :
    List (Set NVBPlane) :=
  M.leafNodes.map fun node => (a.nodeTriangle node).triangle.closedInterior

/-- Every raw finite forest selection covers the closed physical domain. -/
theorem leafNodes_closed_cells_cover {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitial Ω r} (M : PlaneNVBRawForestMesh a) :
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

/-- The enumerated physical cells cover the same complete closed domain. -/
theorem cells_cover {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitial Ω r} (M : PlaneNVBRawForestMesh a) :
    (⋃ cell ∈ M.cells, cell) = closure Ω := by
  calc
    (⋃ cell ∈ M.cells, cell) =
        ⋃ node ∈ M.leafNodes,
          (a.nodeTriangle node).triangle.closedInterior := by
            ext x
            simp [cells, List.mem_map]
    _ = closure Ω := M.leafNodes_closed_cells_cover

end PlaneNVBRawForestMesh
end SpaceTimeOptimality.Optimality
