module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetFrontierV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2LeafNodes

/-!
# A proper corrected V2 subforest has a target-internal current leaf
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- If all current internal histories are target-internal but the raw
forests differ, some actual current leaf is internal in the target. -/
theorem exists_target_internal_current_leaf
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBRawForestMeshV2 a)
    (hsubset : ∀ node : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.refinement node.root) node.path →
        PlaneNVBTree.isInternalAt (N.refinement node.root) node.path)
    (hne : M ≠ N) :
    ∃ node ∈ M.leafNodes,
      PlaneNVBTree.isInternalAt (N.refinement node.root) node.path := by
  have hrootDiff : ∃ i : Fin r, M.refinement i ≠ N.refinement i := by
    by_contra hnone
    push Not at hnone
    apply hne
    cases M with
    | mk m =>
      cases N with
      | mk n =>
        congr
        funext i
        exact hnone i
  obtain ⟨i, hdiff⟩ := hrootDiff
  have hrootSubset : ∀ path : List Bool,
      PlaneNVBTree.isInternalAt (M.refinement i) path →
        PlaneNVBTree.isInternalAt (N.refinement i) path := by
    intro path h
    exact hsubset ⟨i, path⟩ h
  obtain ⟨path, next, hsplit, htarget⟩ :=
    PlaneNVBTree.exists_target_internal_frontier
      (M.refinement i) (N.refinement i) hrootSubset hdiff
  let node : PlaneNVBNode r := ⟨i, path⟩
  refine ⟨node, ?_, htarget⟩
  have hlocal := PlaneNVBTree.mem_leafNodes_of_splitAtLeaf_some
    (⟨i, []⟩ : PlaneNVBNode r) hsplit
  apply List.mem_flatMap.mpr
  refine ⟨i, by simp, ?_⟩
  simpa [node, leafNodes, rootTree,
    PlaneNVBRootSplitTree.leafNodes] using hlocal

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
