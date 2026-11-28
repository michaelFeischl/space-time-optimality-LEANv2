module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2CoverageInternal
public import Mathlib.Data.List.Nodup

/-!
# Counting physical cells in a conforming corrected planar V2 NVB mesh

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
private theorem leafNodes_nodup {r : ℕ}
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

private theorem leafNodes_length_eq_numLeaves {r : ℕ}
    (node : PlaneNVBNode r) (splits : BinaryTree Unit) :
    (node.leafNodes splits).length = splits.numLeaves := by
  induction splits generalizing node with
  | nil => simp [leafNodes]
  | node value left right ihLeft ihRight =>
      cases value
      simp only [leafNodes, List.length_append, BinaryTree.numLeaves]
      rw [ihLeft (node.child false), ihRight (node.child true)]

end PlaneNVBNode

namespace PlaneNVBRootSplitTree

private theorem leafNodes_nodup {r : ℕ} (tree : PlaneNVBRootSplitTree r) :
    tree.leafNodes.Nodup := by
  exact PlaneNVBNode.leafNodes_nodup ⟨tree.root, []⟩ tree.splits

private theorem root_eq_of_mem_leafNodes {r : ℕ}
    (tree : PlaneNVBRootSplitTree r) (leaf : PlaneNVBNode r)
    (h : leaf ∈ tree.leafNodes) : leaf.root = tree.root := by
  exact (PlaneNVBNode.mem_leafNodes_root_path
    ⟨tree.root, []⟩ tree.splits leaf h).1

private theorem leafNodes_length_eq_numLeaves {r : ℕ}
    (tree : PlaneNVBRootSplitTree r) :
    tree.leafNodes.length = tree.splits.numLeaves := by
  exact PlaneNVBNode.leafNodes_length_eq_numLeaves ⟨tree.root, []⟩ tree.splits

end PlaneNVBRootSplitTree

namespace PlaneNVBRawForestMeshV2

/-- Root order and each tree's path order enumerate distinct histories. -/
theorem leafNodes_nodup {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBRawForestMeshV2 a) :
    M.leafNodes.Nodup := by
  rw [PlaneNVBRawForestMeshV2.leafNodes, List.nodup_flatMap]
  constructor
  · intro i _
    exact (M.rootTree i).leafNodes_nodup
  · apply (List.nodup_finRange r).imp
    intro i j hij x hxi hxj
    have hi := (M.rootTree i).root_eq_of_mem_leafNodes x hxi
    have hj := (M.rootTree j).root_eq_of_mem_leafNodes x hxj
    have : i = j := by simpa [rootTree] using hi.symm.trans hj
    exact hij this

/-- The selected V2 histories are counted by the leaves of each root tree. -/
theorem leafNodes_length_eq_sum_numLeaves {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBRawForestMeshV2 a) :
    M.leafNodes.length =
      ((List.finRange r).map fun i => (M.refinement i).numLeaves).sum := by
  rw [PlaneNVBRawForestMeshV2.leafNodes, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro i hi
  simpa [PlaneNVBRawForestMeshV2.rootTree] using
    (M.rootTree i).leafNodes_length_eq_numLeaves

end PlaneNVBRawForestMeshV2

namespace PlaneNVBMeshV2

/-- Distinct histories of a conforming forest have distinct physical cells. -/
theorem cells_nodup {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBMeshV2 Ω r a) :
    M.val.cells.Nodup := by
  unfold PlaneNVBRawForestMeshV2.cells
  apply M.val.leafNodes_nodup.map_on
  intro node hnode other hother heq
  by_contra hne
  exact (M.property node hnode other hother hne).1 heq

/-- Physical cell count is exactly the number of selected leaf histories. -/
theorem cells_length_eq_leafNodes_length {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBMeshV2 Ω r a) :
    M.val.cells.length = M.val.leafNodes.length := by
  simp only [PlaneNVBRawForestMeshV2.cells, List.length_map]

/-- The number of distinct physical V2 cells equals the leaf-history count. -/
theorem physical_cells_card_eq_leafNodes_length {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBMeshV2 Ω r a) :
    M.val.cells.toFinset.card = M.val.leafNodes.length := by
  classical
  rw [List.toFinset_card_of_nodup M.cells_nodup]
  exact M.cells_length_eq_leafNodes_length

/-- For full binary root trees, physical cell count is the initial root
count plus the number of split nodes across all roots. -/
theorem physical_cells_card_eq_roots_add_splits {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBMeshV2 Ω r a) :
    M.val.cells.toFinset.card =
      r + ((List.finRange r).map fun i => (M.val.refinement i).numNodes).sum := by
  rw [M.physical_cells_card_eq_leafNodes_length,
    M.val.leafNodes_length_eq_sum_numLeaves]
  simp_rw [BinaryTree.numLeaves_eq_numNodes_succ]
  rw [List.sum_map_add]
  simp [List.length_finRange, Nat.add_comm]

end PlaneNVBMeshV2
end SpaceTimeOptimality.Optimality
