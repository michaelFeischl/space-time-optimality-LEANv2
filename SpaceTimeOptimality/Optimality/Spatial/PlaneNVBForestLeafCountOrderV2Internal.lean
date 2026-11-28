module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInternalNodeCountOrderV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2CountInternal

/-!
# Finite corrected V2 forest leaf count is bounded by target refinement
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- Internal-history inclusion bounds the current number of actual forest
leaves by the target number, uniformly across all roots. -/
theorem leafNodes_length_le_of_internal_subset
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBRawForestMeshV2 a)
    (hsubset : ∀ node : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.refinement node.root) node.path →
        PlaneNVBTree.isInternalAt (N.refinement node.root) node.path) :
    M.leafNodes.length ≤ N.leafNodes.length := by
  rw [M.leafNodes_length_eq_sum_numLeaves,
    N.leafNodes_length_eq_sum_numLeaves]
  apply List.sum_le_sum
  intro i hi
  have hroot : ∀ path : List Bool,
      PlaneNVBTree.isInternalAt (M.refinement i) path →
        PlaneNVBTree.isInternalAt (N.refinement i) path := by
    intro path h
    exact hsubset ⟨i, path⟩ h
  have hnodes := PlaneNVBTree.numNodes_le_of_internalAt_subset
    (M.refinement i) (N.refinement i) hroot
  rw [BinaryTree.numLeaves_eq_numNodes_succ,
    BinaryTree.numLeaves_eq_numNodes_succ]
  omega

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
