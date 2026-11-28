module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshCellCountInternal
public import Mathlib.Data.Finset.Card

public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBMesh

/-- The finite set of actual distinct closed physical leaf cells of a
conforming planar mesh. -/
@[expose] noncomputable def physicalCellsInternal
    {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitial Ω r} (M : PlaneNVBMesh Ω r a) :
    Finset (Set NVBPlane) := by
  classical
  exact M.val.cells.toFinset

/-- A set is a physical mesh cell exactly when it is the closed triangle of
one selected history-identified leaf. -/
theorem mem_physicalCellsInternal_iff
    {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitial Ω r} (M : PlaneNVBMesh Ω r a)
    (cell : Set NVBPlane) :
    cell ∈ M.physicalCellsInternal ↔
      ∃ node ∈ M.val.leafNodes,
        cell = (a.nodeTriangle node).triangle.closedInterior := by
  classical
  simp [physicalCellsInternal, PlaneNVBRawForestMesh.cells, List.mem_map]
  constructor
  · rintro ⟨node, hnode, hcell⟩
    exact ⟨node, hnode, hcell.symm⟩
  · rintro ⟨node, hnode, hcell⟩
    exact ⟨node, hnode, hcell.symm⟩

/-- The physical finite-set cardinality, with no history multiplicity. -/
@[expose] noncomputable def physicalCellCountInternal
    {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitial Ω r} (M : PlaneNVBMesh Ω r a) : ℕ :=
  M.physicalCellsInternal.card

/-- Conformity makes the physical finite-set count equal the original
closed-cell enumeration length. -/
theorem physicalCellCountInternal_eq_cells_length
    {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitial Ω r} (M : PlaneNVBMesh Ω r a) :
    M.physicalCellCountInternal = M.val.cells.length := by
  classical
  change M.val.cells.toFinset.card = M.val.cells.length
  exact List.toFinset_card_of_nodup M.cells_nodup

/-- The number of distinct physical cells equals the number of selected
root-and-path leaf histories. -/
theorem physicalCellCountInternal_eq_leafNodes_length
    {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitial Ω r} (M : PlaneNVBMesh Ω r a) :
    M.physicalCellCountInternal = M.val.leafNodes.length := by
  exact (M.physicalCellCountInternal_eq_cells_length).trans
    M.cells_length_eq_leafNodes_length

end PlaneNVBMesh
end SpaceTimeOptimality.Optimality
