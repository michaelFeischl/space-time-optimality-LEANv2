module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSelectiveSplitInternalAtV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2SplitSelected
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2SplitRefinementEdgeStar

/-!
# Internal-node inclusion invariant for a target-compatible V2 patch split
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- Selective splitting preserves every old internal V2 forest history. -/
theorem isInternalAt_splitSelected_of_isInternalAt
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a)
    (P : Finset (PlaneNVBNode r)) (node : PlaneNVBNode r)
    (h : PlaneNVBTree.isInternalAt
      (M.refinement node.root) node.path) :
    PlaneNVBTree.isInternalAt
      ((M.splitSelected P).refinement node.root) node.path := by
  exact PlaneNVBSelectiveSplitV2.isInternalAt_splitSelected_of_isInternalAt
    P (⟨node.root, []⟩ : PlaneNVBNode r)
    (M.refinement node.root) node.path h

/-- If every old internal history and every selected history is internal in
the target, every output history of a simultaneous raw split is also target
internal. This is an invariant theorem, not an added target hypothesis for
the final reachability statement. -/
theorem splitSelected_internal_subset_target
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBRawForestMeshV2 a)
    (P : Finset (PlaneNVBNode r))
    (hprevious : ∀ node : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.refinement node.root) node.path →
        PlaneNVBTree.isInternalAt (N.refinement node.root) node.path)
    (hselected : ∀ node ∈ P,
      PlaneNVBTree.isInternalAt (N.refinement node.root) node.path) :
    ∀ node : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt
          ((M.splitSelected P).refinement node.root) node.path →
        PlaneNVBTree.isInternalAt (N.refinement node.root) node.path := by
  intro node hout
  have hcases :=
    PlaneNVBSelectiveSplitV2.isInternalAt_or_selected_of_isInternalAt_splitSelected
      P (⟨node.root, []⟩ : PlaneNVBNode r)
      (M.refinement node.root) node.path hout
  rcases hcases with hold | hsel
  · exact hprevious node hold
  · exact hselected node (by simpa using hsel)

/-- A matched physical edge-star split preserves inclusion in any target's
internal-history set when all selected patch members are target internal. -/
theorem splitRefinementEdgeStar_internal_subset_target
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBRawForestMeshV2 a) (marked : PlaneNVBNode r)
    (hprevious : ∀ node : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.refinement node.root) node.path →
        PlaneNVBTree.isInternalAt (N.refinement node.root) node.path)
    (hpatch : ∀ node ∈ M.refinementEdgeStar marked,
      PlaneNVBTree.isInternalAt (N.refinement node.root) node.path) :
    ∀ node : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt
          ((M.splitRefinementEdgeStar marked).refinement node.root) node.path →
        PlaneNVBTree.isInternalAt (N.refinement node.root) node.path := by
  exact splitSelected_internal_subset_target
    M N (M.refinementEdgeStar marked) hprevious hpatch

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
