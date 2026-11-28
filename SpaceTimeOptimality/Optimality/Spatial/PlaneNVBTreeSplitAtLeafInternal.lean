module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTreeSplitAtLeaf
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeLeafNodes

/-!
# Structural facts for one exact local planar NVB tree split
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBTree

/-- A successful request names a genuine current leaf history. -/
theorem mem_leafNodes_of_splitAtLeaf_some {r : ℕ} (node : PlaneNVBNode r)
    {tree tree' : BinaryTree Unit} {path : List Bool}
    (h : splitAtLeaf tree path = some tree') :
    (⟨node.root, node.path ++ path⟩ : PlaneNVBNode r) ∈
      node.leafNodes tree := by
  induction tree generalizing node path tree' with
  | nil =>
      cases path with
      | nil => simp [PlaneNVBNode.leafNodes]
      | cons side rest => simp [splitAtLeaf] at h
  | node value left right ihLeft ihRight =>
      cases value
      cases path with
      | nil => simp [splitAtLeaf] at h
      | cons side rest =>
          cases side
          · cases hchild : splitAtLeaf left rest with
            | none => simp [splitAtLeaf, hchild] at h
            | some left' =>
                have hmem := ihLeft (node.child false) hchild
                simp only [PlaneNVBNode.leafNodes, List.mem_append]
                left
                simpa [PlaneNVBNode.child, List.append_assoc] using hmem
          · cases hchild : splitAtLeaf right rest with
            | none => simp [splitAtLeaf, hchild] at h
            | some right' =>
                have hmem := ihRight (node.child true) hchild
                simp only [PlaneNVBNode.leafNodes, List.mem_append]
                right
                simpa [PlaneNVBNode.child, List.append_assoc] using hmem

/-- A successful local split increases the number of selected physical
history leaves by exactly one. -/
theorem leafNodes_length_splitAtLeaf {r : ℕ} (node : PlaneNVBNode r)
    {tree tree' : BinaryTree Unit} {path : List Bool}
    (h : splitAtLeaf tree path = some tree') :
    (node.leafNodes tree').length = (node.leafNodes tree).length + 1 := by
  induction tree generalizing node path tree' with
  | nil =>
      cases path with
      | nil =>
          simp only [splitAtLeaf, Option.some.injEq] at h
          subst tree'
          simp [PlaneNVBNode.leafNodes]
      | cons side rest =>
          simp [splitAtLeaf] at h
  | node value left right ihLeft ihRight =>
      cases value
      cases path with
      | nil => simp [splitAtLeaf] at h
      | cons side rest =>
          cases side
          · cases hchild : splitAtLeaf left rest with
            | none => simp [splitAtLeaf, hchild] at h
            | some left' =>
                simp [splitAtLeaf, hchild] at h
                subst tree'
                simp [PlaneNVBNode.leafNodes,
                  ihLeft (node.child false) hchild]
                omega
          · cases hchild : splitAtLeaf right rest with
            | none => simp [splitAtLeaf, hchild] at h
            | some right' =>
                simp [splitAtLeaf, hchild] at h
                subst tree'
                simp [PlaneNVBNode.leafNodes,
                  ihRight (node.child true) hchild]
                omega

end PlaneNVBTree
end SpaceTimeOptimality.Optimality
