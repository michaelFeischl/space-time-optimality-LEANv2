module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSelectiveSplitV2SplitSelected
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTreeIsInternalAt

/-!
# Exact internal-history behavior of selective binary-tree splitting
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBSelectiveSplitV2

/-- Selective leaf splitting never removes an old internal history. -/
theorem isInternalAt_splitSelected_of_isInternalAt
    {r : ℕ} (P : Finset (PlaneNVBNode r))
    (node : PlaneNVBNode r) (tree : BinaryTree Unit)
    (path : List Bool)
    (h : PlaneNVBTree.isInternalAt tree path) :
    PlaneNVBTree.isInternalAt (splitSelected P node tree) path := by
  induction path generalizing node tree with
  | nil =>
      cases tree with
      | nil => simp [PlaneNVBTree.isInternalAt] at h
      | node value left right =>
          cases value
          simp [splitSelected, PlaneNVBTree.isInternalAt]
  | cons side rest ih =>
      cases tree with
      | nil => simp [PlaneNVBTree.isInternalAt] at h
      | node value left right =>
          cases value
          cases side
          · have hchild : PlaneNVBTree.isInternalAt left rest := by
              simpa [PlaneNVBTree.isInternalAt] using h
            simpa [splitSelected, PlaneNVBTree.isInternalAt] using
              ih (node.child false) left hchild
          · have hchild : PlaneNVBTree.isInternalAt right rest := by
              simpa [PlaneNVBTree.isInternalAt] using h
            simpa [splitSelected, PlaneNVBTree.isInternalAt] using
              ih (node.child true) right hchild

/-- Every internal history after selective splitting was already internal
or is exactly one of the selected histories. This implication is the
target-internal-set preservation invariant needed for reachability. -/
theorem isInternalAt_or_selected_of_isInternalAt_splitSelected
    {r : ℕ} (P : Finset (PlaneNVBNode r))
    (node : PlaneNVBNode r) (tree : BinaryTree Unit)
    (path : List Bool)
    (h : PlaneNVBTree.isInternalAt (splitSelected P node tree) path) :
    PlaneNVBTree.isInternalAt tree path ∨
      (⟨node.root, node.path ++ path⟩ : PlaneNVBNode r) ∈ P := by
  induction path generalizing node tree with
  | nil =>
      cases tree with
      | nil =>
          by_cases hsel : node ∈ P
          · exact Or.inr (by simpa using hsel)
          · simp [splitSelected, PlaneNVBTree.isInternalAt, hsel] at h
      | node value left right =>
          cases value
          exact Or.inl (by simp [PlaneNVBTree.isInternalAt])
  | cons side rest ih =>
      cases tree with
      | nil =>
          by_cases hsel : node ∈ P
          · cases side <;>
              simp [splitSelected, PlaneNVBTree.isInternalAt, hsel] at h
          · simp [splitSelected, PlaneNVBTree.isInternalAt, hsel] at h
      | node value left right =>
          cases value
          cases side
          · have hchild : PlaneNVBTree.isInternalAt
                (splitSelected P (node.child false) left) rest := by
              simpa [splitSelected, PlaneNVBTree.isInternalAt] using h
            rcases ih (node.child false) left hchild with hold | hsel
            · exact Or.inl (by simpa [PlaneNVBTree.isInternalAt] using hold)
            · exact Or.inr (by simpa [PlaneNVBNode.child, List.append_assoc] using hsel)
          · have hchild : PlaneNVBTree.isInternalAt
                (splitSelected P (node.child true) right) rest := by
              simpa [splitSelected, PlaneNVBTree.isInternalAt] using h
            rcases ih (node.child true) right hchild with hold | hsel
            · exact Or.inl (by simpa [PlaneNVBTree.isInternalAt] using hold)
            · exact Or.inr (by simpa [PlaneNVBNode.child, List.append_assoc] using hsel)

end PlaneNVBSelectiveSplitV2
end SpaceTimeOptimality.Optimality
