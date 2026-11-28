module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCommonCoarseningFEInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellSizeInternal

/-! The unique actual coarse cell containing each physical fine leaf of a
genuine planar NVB refinement. -/

@[expose] public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

theorem PlaneNVBMeshV2.fineCell_coarseParent_existsUnique_internal
    (M N : PlaneNVBMeshV2 Ω r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (n : Fin N.val.leafNodes.length) :
    ∃! m : Fin M.val.leafNodes.length,
      (a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior ⊆
        (a.nodeTriangle (M.val.leafNodes.get m)).triangle.closedInterior := by
  let C := (a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior
  have hC : C ∈ N.val.cells := List.mem_map.mpr ⟨_,List.get_mem _ n,rfl⟩
  obtain ⟨B,hB,hsub⟩ := planeNVB_cell_cover_of_history_inclusion_internal M N history C hC
  obtain ⟨node,hnode,rfl⟩ := List.mem_map.mp hB
  obtain ⟨m,rfl⟩ := List.mem_iff_get.mp hnode
  refine ⟨m,hsub,?_⟩
  intro l hl
  have hne : (interior C).Nonempty := by
    dsimp [C]
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      ((a.nodeTriangle (N.val.leafNodes.get n)).triangle.affineSpan_eq_top (by simp [NVBPlane]))
  exact M.cell_containers_eq_internal C hne l m hl hsub

noncomputable def PlaneNVBMeshV2.fineCell_coarseParentInternal
    (M N : PlaneNVBMeshV2 Ω r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (n : Fin N.val.leafNodes.length) : Fin M.val.leafNodes.length :=
  Classical.choose (M.fineCell_coarseParent_existsUnique_internal N history n)

theorem PlaneNVBMeshV2.fineCell_coarseParent_contains_internal
    (M N : PlaneNVBMeshV2 Ω r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (n : Fin N.val.leafNodes.length) :
    (a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior ⊆
      (a.nodeTriangle (M.val.leafNodes.get (M.fineCell_coarseParentInternal N history n))).triangle.closedInterior :=
  (M.fineCell_coarseParent_existsUnique_internal N history n).choose_spec.1

end SpaceTimeOptimality.Optimality
