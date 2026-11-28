module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFullTreeV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2FullGeneration
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2LeafNodes

/-!
# Exhaustiveness of the corrected planar V2 full uniform generation
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBUniformTree

/-- The full generation tree has two identical full-generation children. -/
theorem fullTree_succ_eq_node (g : ℕ) :
    fullTree (g + 1) = .node () (fullTree g) (fullTree g) := by
  induction g with
  | zero => rfl
  | succ g ih =>
      have hstep : splitLeaves (fullTree g) =
          .node () (fullTree g) (fullTree g) := by
        simpa only [fullTree] using ih
      change splitLeaves (fullTree (g + 1)) =
        .node () (fullTree (g + 1)) (fullTree (g + 1))
      rw [ih]
      simp [splitLeaves, hstep]

/-- Every bit history of length `g` occurs among the leaves of the full
generation `g` tree. -/
theorem mem_leafNodes_fullTree_of_length {r : ℕ} (node : PlaneNVBNode r)
    (g : ℕ) (path : List Bool) (hpath : path.length = g) :
    (⟨node.root, node.path ++ path⟩ : PlaneNVBNode r) ∈
      node.leafNodes (fullTree g) := by
  induction g generalizing node path with
  | zero =>
      have hnil : path = [] := List.length_eq_zero_iff.mp hpath
      subst path
      simp [fullTree, PlaneNVBNode.leafNodes]
  | succ g ih =>
      cases path with
      | nil => simp at hpath
      | cons side rest =>
          have hrest : rest.length = g := by simpa using hpath
          rw [fullTree_succ_eq_node]
          simp only [PlaneNVBNode.leafNodes, List.mem_append]
          cases side
          · left
            simpa [PlaneNVBNode.child, List.append_assoc] using
              ih (node.child false) rest hrest
          · right
            simpa [PlaneNVBNode.child, List.append_assoc] using
              ih (node.child true) rest hrest

end PlaneNVBUniformTree

namespace PlaneNVBRawForestMeshV2

/-- Every corrected V2 forest node is a leaf in the full uniform generation
of its own history depth. -/
theorem mem_fullGeneration_leafNodes_of_path_length
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (node : PlaneNVBNode r) :
    node ∈ (fullGeneration a node.path.length).leafNodes := by
  apply List.mem_flatMap.mpr
  refine ⟨node.root, by simp, ?_⟩
  cases node with
  | mk root path =>
      simpa [fullGeneration, rootTree, PlaneNVBRootSplitTree.leafNodes] using
        PlaneNVBUniformTree.mem_leafNodes_fullTree_of_length
          (⟨root, []⟩ : PlaneNVBNode r) path.length path rfl

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
