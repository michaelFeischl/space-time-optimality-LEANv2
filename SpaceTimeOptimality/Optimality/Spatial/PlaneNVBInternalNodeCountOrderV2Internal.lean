module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTreeIsInternalAt

/-!
# Finite binary-tree size is monotone under internal-history inclusion
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBTree

/-- If every split history in one finite full-binary tree is also split in
another, the first tree has at most as many internal nodes. -/
theorem numNodes_le_of_internalAt_subset
    (tree target : BinaryTree Unit)
    (hsubset : ∀ path : List Bool,
      isInternalAt tree path → isInternalAt target path) :
    tree.numNodes ≤ target.numNodes := by
  induction tree generalizing target with
  | nil => simp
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
          have hl := ihLeft targetLeft hleft
          have hr := ihRight targetRight hright
          simp only [BinaryTree.numNodes]
          omega

end PlaneNVBTree
end SpaceTimeOptimality.Optimality
