module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedSpatial
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCommonCoarseningFEInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellContainersUniqueInternal
import SpaceTimeOptimality.Optimality.Spatial.SimplicialCellPolynomialUniquenessInternal

/-! Existence and uniqueness of the physical reduced cell containing an actual
fine leaf, including the final-slab branch of the reduced mesh. -/

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality.Provider

/-- Every actual fine leaf is contained in exactly one actual reduced leaf,
with containment of the entire closed physical triangles. -/
theorem planeNVBReducedCell_existsUnique :
    ∀ {Ω : Opens NVBPlane} {r : ℕ}
      {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
      {T : {t : ℝ // 0 < t}} (I : TimePartition T)
      (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (i : Fin I.slabCount) (n : Fin (M i).val.leafNodes.length),
      ∃! m : Fin (planeNVBReducedSpatialInternal I M i).val.leafNodes.length,
        (a.nodeTriangle ((M i).val.leafNodes.get n)).triangle.closedInterior ⊆
          (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get m)).triangle.closedInterior := by
  intro Ω r a T I M i n
  let D := planeNVBReducedSpatialInternal I M i
  let C := (a.nodeTriangle ((M i).val.leafNodes.get n)).triangle.closedInterior
  have hC : C ∈ (M i).val.cells :=
    List.mem_map.mpr ⟨_, List.get_mem _ n, rfl⟩
  have hD (node : PlaneNVBNode r)
      (hnode : PlaneNVBTree.isInternalAt (D.val.refinement node.root) node.path) :
      PlaneNVBTree.isInternalAt ((M i).val.refinement node.root) node.path := by
    dsimp [D, planeNVBReducedSpatialInternal] at hnode
    split at hnode
    next h =>
      exact (((PlaneNVBMeshV2.commonCoarsening_characterization
        (M i) (M ⟨i.val + 1, h⟩) _).mp rfl node).mp hnode).1
    next => exact hnode
  obtain ⟨B, hB, hsub⟩ :=
    planeNVB_cell_cover_of_history_inclusion_internal D (M i) hD C hC
  obtain ⟨node, hnode, rfl⟩ := List.mem_map.mp hB
  obtain ⟨m, rfl⟩ := List.mem_iff_get.mp hnode
  refine ⟨m, hsub, fun l hl => D.cell_containers_eq_internal C ?_ l m hl hsub⟩
  exact ((M i).cell_interior_nonempty_subset_domain_internal _ (List.get_mem _ n)).1

end SpaceTimeOptimality.Optimality.Provider
