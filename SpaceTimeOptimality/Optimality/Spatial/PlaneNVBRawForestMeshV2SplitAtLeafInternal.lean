module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2SplitAtLeaf
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTreeSplitAtLeafInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2LeafNodes

/-!
# Exact root locality of one corrected planar V2 raw split
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- A successful raw split has exactly the selected root tree obtained by
splitting the requested leaf. -/
theorem splitAtLeaf_selectedRoot
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M M' : PlaneNVBRawForestMeshV2 a) (node : PlaneNVBNode r)
    (h : M.splitAtLeaf node = some M') :
    PlaneNVBTree.splitAtLeaf (M.refinement node.root) node.path =
      some (M'.refinement node.root) := by
  unfold splitAtLeaf at h
  cases htree : PlaneNVBTree.splitAtLeaf (M.refinement node.root) node.path with
  | none => simp [htree] at h
  | some tree =>
      simp [htree] at h
      subst M'
      simp

/-- A successful raw V2 bisection request is one of the mesh's actual
history leaves. -/
theorem mem_leafNodes_of_splitAtLeaf_some
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M M' : PlaneNVBRawForestMeshV2 a) (node : PlaneNVBNode r)
    (h : M.splitAtLeaf node = some M') : node ∈ M.leafNodes := by
  have hs := splitAtLeaf_selectedRoot M M' node h
  have hroot := PlaneNVBTree.mem_leafNodes_of_splitAtLeaf_some
    (⟨node.root, []⟩ : PlaneNVBNode r) hs
  apply List.mem_flatMap.mpr
  refine ⟨node.root, by simp, ?_⟩
  cases node with
  | mk root path =>
      simpa [rootTree, PlaneNVBRootSplitTree.leafNodes] using hroot

/-- A raw split leaves every other root tree exactly unchanged. -/
theorem splitAtLeaf_otherRoot
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M M' : PlaneNVBRawForestMeshV2 a) (node : PlaneNVBNode r)
    (h : M.splitAtLeaf node = some M')
    (i : Fin r) (hi : i ≠ node.root) :
    M'.refinement i = M.refinement i := by
  unfold splitAtLeaf at h
  cases htree : PlaneNVBTree.splitAtLeaf (M.refinement node.root) node.path with
  | none => simp [htree] at h
  | some tree =>
      simp [htree] at h
      subst M'
      simp [hi]

/-- The selected root gains precisely one leaf history under a successful
raw split. -/
theorem splitAtLeaf_selectedRoot_leafCount
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M M' : PlaneNVBRawForestMeshV2 a) (node : PlaneNVBNode r)
    (h : M.splitAtLeaf node = some M') :
    ((M'.rootTree node.root).leafNodes).length =
      ((M.rootTree node.root).leafNodes).length + 1 := by
  have hs := splitAtLeaf_selectedRoot M M' node h
  simpa [rootTree, PlaneNVBRootSplitTree.leafNodes] using
    PlaneNVBTree.leafNodes_length_splitAtLeaf
      (⟨node.root, []⟩ : PlaneNVBNode r) hs

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
