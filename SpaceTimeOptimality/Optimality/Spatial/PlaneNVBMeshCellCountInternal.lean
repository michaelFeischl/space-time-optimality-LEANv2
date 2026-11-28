module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMesh
public import Mathlib.Data.List.Nodup

/-!
# Counting physical cells in a conforming planar NVB mesh

Leaf histories are unique in every finite split tree. Physical conformity
then makes the corresponding closed cells unique as well.
-/

public section

namespace SpaceTimeOptimality.Optimality

namespace PlaneNVBNode

private theorem mem_leafNodes_root_path {r : ℕ}
    (node : PlaneNVBNode r) (splits : BinaryTree Unit)
    (leaf : PlaneNVBNode r) (h : leaf ∈ node.leafNodes splits) :
    leaf.root = node.root ∧ ∃ suffix : List Bool, leaf.path = node.path ++ suffix := by
  induction splits generalizing node with
  | nil =>
      simp only [leafNodes, List.mem_singleton] at h
      subst leaf
      exact ⟨rfl, [], by simp⟩
  | node value left right ihLeft ihRight =>
      cases value
      simp only [leafNodes, List.mem_append] at h
      rcases h with hleft | hright
      · obtain ⟨hroot, suffix, hpath⟩ :=
          ihLeft (node.child false) hleft
        refine ⟨?_, [false] ++ suffix, ?_⟩
        · simpa [PlaneNVBNode.child] using hroot
        · simpa [PlaneNVBNode.child, List.append_assoc] using hpath
      · obtain ⟨hroot, suffix, hpath⟩ :=
          ihRight (node.child true) hright
        refine ⟨?_, [true] ++ suffix, ?_⟩
        · simpa [PlaneNVBNode.child] using hroot
        · simpa [PlaneNVBNode.child, List.append_assoc] using hpath

/-- A finite binary split history lists each node history at most once. -/
theorem leafNodes_nodup {r : ℕ}
    (node : PlaneNVBNode r) (splits : BinaryTree Unit) :
    (node.leafNodes splits).Nodup := by
  induction splits generalizing node with
  | nil => simp [leafNodes]
  | node value left right ihLeft ihRight =>
      cases value
      rw [leafNodes]
      apply (ihLeft (node.child false)).append (ihRight (node.child true))
      intro leaf hleft hright
      obtain ⟨_, suffixLeft, hpathLeft⟩ :=
        mem_leafNodes_root_path (node.child false) left leaf hleft
      obtain ⟨_, suffixRight, hpathRight⟩ :=
        mem_leafNodes_root_path (node.child true) right leaf hright
      have h :
          node.path ++ (false :: suffixLeft) =
            node.path ++ (true :: suffixRight) := by
        simpa [PlaneNVBNode.child, List.append_assoc] using
          hpathLeft.symm.trans hpathRight
      have h' := List.append_cancel_left h
      simp at h'

end PlaneNVBNode

namespace PlaneNVBRootSplitTree

theorem leafNodes_nodup {r : ℕ} (tree : PlaneNVBRootSplitTree r) :
    tree.leafNodes.Nodup := by
  exact PlaneNVBNode.leafNodes_nodup ⟨tree.root, []⟩ tree.splits

theorem root_eq_of_mem_leafNodes {r : ℕ}
    (tree : PlaneNVBRootSplitTree r) (leaf : PlaneNVBNode r)
    (h : leaf ∈ tree.leafNodes) : leaf.root = tree.root := by
  exact (PlaneNVBNode.mem_leafNodes_root_path
    ⟨tree.root, []⟩ tree.splits leaf h).1

end PlaneNVBRootSplitTree

namespace PlaneNVBRawForestMesh

/-- Root order and each tree's path order enumerate distinct histories. -/
theorem leafNodes_nodup {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitial Ω r} (M : PlaneNVBRawForestMesh a) :
    M.leafNodes.Nodup := by
  rw [PlaneNVBRawForestMesh.leafNodes, List.nodup_flatMap]
  constructor
  · intro i _
    exact (M.rootTree i).leafNodes_nodup
  · apply (List.nodup_finRange r).imp
    intro i j hij x hxi hxj
    have hi := (M.rootTree i).root_eq_of_mem_leafNodes x hxi
    have hj := (M.rootTree j).root_eq_of_mem_leafNodes x hxj
    have : i = j := by simpa [rootTree] using hi.symm.trans hj
    exact hij this

end PlaneNVBRawForestMesh

namespace PlaneNVBMesh

/-- Distinct histories of a conforming forest have distinct physical cells. -/
theorem cells_nodup {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitial Ω r} (M : PlaneNVBMesh Ω r a) :
    M.val.cells.Nodup := by
  unfold PlaneNVBRawForestMesh.cells
  apply M.val.leafNodes_nodup.map_on
  intro node hnode other hother heq
  by_contra hne
  exact (M.property node hnode other hother hne).1 heq

/-- Physical cell count is exactly the number of selected leaf histories. -/
theorem cells_length_eq_leafNodes_length {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitial Ω r} (M : PlaneNVBMesh Ω r a) :
    M.val.cells.length = M.val.leafNodes.length := by
  simp only [PlaneNVBRawForestMesh.cells, List.length_map]

end PlaneNVBMesh
end SpaceTimeOptimality.Optimality
