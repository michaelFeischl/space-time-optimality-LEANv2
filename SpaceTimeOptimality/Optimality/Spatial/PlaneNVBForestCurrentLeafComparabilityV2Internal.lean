module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBForestLeafComparabilityV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2LeafNodes

/-!
# Every corrected V2 forest history is comparable to a current leaf
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- An arbitrary V2 forest history either descends from a current leaf or
has a current leaf below it, in the same root. This is the tree dichotomy
needed before geometric exclusion of a refined uniform edge neighbor. -/
theorem exists_comparable_current_leaf
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (node : PlaneNVBNode r) :
    ∃ leaf ∈ M.leafNodes,
      leaf.root = node.root ∧
        (leaf.path <+: node.path ∨ node.path <+: leaf.path) := by
  obtain ⟨leaf, hleaf, hroot, hcomp⟩ :=
    PlaneNVBNode.exists_comparable_leaf
      (⟨node.root, []⟩ : PlaneNVBNode r)
      (M.refinement node.root) node.path
  refine ⟨leaf, ?_, ?_, ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨node.root, by simp, ?_⟩
    simpa [leafNodes, rootTree, PlaneNVBRootSplitTree.leafNodes] using hleaf
  · exact hroot
  · simpa using hcomp

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
