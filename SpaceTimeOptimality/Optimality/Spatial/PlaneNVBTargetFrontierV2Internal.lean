module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInternalNodeCountOrderV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTreeSplitAtLeafInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTreeIsInternalAt

/-!
# A proper internal-history subforest has a target-internal current leaf
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBTree

/-- If one finite binary tree is a proper internal-history subforest of
another, some current leaf path is already internal in the target tree.
The `splitAtLeaf` witness certifies that this is an actual current leaf. -/
theorem exists_target_internal_frontier
    (tree target : BinaryTree Unit)
    (hsubset : ∀ path : List Bool,
      isInternalAt tree path → isInternalAt target path)
    (hne : tree ≠ target) :
    ∃ path : List Bool, ∃ next : BinaryTree Unit,
      splitAtLeaf tree path = some next ∧ isInternalAt target path := by
  induction tree generalizing target with
  | nil =>
      cases target with
      | nil => exact (hne rfl).elim
      | node value left right =>
          cases value
          exact ⟨[], .node () .nil .nil, by simp [splitAtLeaf],
            by simp [isInternalAt]⟩
  | node value left right ihLeft ihRight =>
      cases value
      cases target with
      | nil =>
          have hbad := hsubset [] (by simp [isInternalAt])
          simp [isInternalAt] at hbad
      | node targetValue targetLeft targetRight =>
          cases targetValue
          have hleft : ∀ path : List Bool,
              isInternalAt left path → isInternalAt targetLeft path := by
            intro path h
            exact hsubset (false :: path) (by simpa [isInternalAt] using h)
          have hright : ∀ path : List Bool,
              isInternalAt right path → isInternalAt targetRight path := by
            intro path h
            exact hsubset (true :: path) (by simpa [isInternalAt] using h)
          by_cases hleq : left = targetLeft
          · have hrne : right ≠ targetRight := by
              intro hre
              exact hne (by simp [hleq, hre])
            obtain ⟨path, next, hsplit, htarget⟩ :=
              ihRight targetRight hright hrne
            refine ⟨true :: path, .node () left next, ?_, ?_⟩
            · simp [splitAtLeaf, hsplit]
            · simpa [isInternalAt] using htarget
          · obtain ⟨path, next, hsplit, htarget⟩ :=
              ihLeft targetLeft hleft hleq
            refine ⟨false :: path, .node () next right, ?_, ?_⟩
            · simp [splitAtLeaf, hsplit]
            · simpa [isInternalAt] using htarget

end PlaneNVBTree
end SpaceTimeOptimality.Optimality
