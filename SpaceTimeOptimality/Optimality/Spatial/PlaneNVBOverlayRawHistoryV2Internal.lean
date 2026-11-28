module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2Carrier
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeCarrier
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTreeIsInternalAt
public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeInternalPaths

/-! Raw union and intersection of corrected planar V2 split histories. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

namespace PlaneNVBTree

/-- The planar internal-history predicate is membership in the generic
finite binary tree's internal-path set. -/
theorem isInternalAt_iff_mem_internalPaths
    (tree : BinaryTree Unit) (path : List Bool) :
    isInternalAt tree path ↔ path ∈ OneDimTreeRefines.internalPaths tree := by
  induction tree generalizing path with
  | nil => simp [isInternalAt, OneDimTreeRefines.internalPaths]
  | node value left right ihLeft ihRight =>
      cases value
      cases path with
      | nil => simp [isInternalAt, OneDimTreeRefines.internalPaths]
      | cons side rest =>
          cases side with
          | false =>
              simpa [isInternalAt,
                OneDimTreeRefines.mem_internalPaths_node_false] using
                ihLeft rest
          | true =>
              simpa [isInternalAt,
                OneDimTreeRefines.mem_internalPaths_node_true] using
                ihRight rest

end PlaneNVBTree

namespace PlaneNVBRawForestMeshV2

/-- The union of two root-indexed raw internal-history sets is represented
by one finite raw forest selection of the same corrected initial mesh. -/
theorem exists_internal_union
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBRawForestMeshV2 a) :
    ∃ O : PlaneNVBRawForestMeshV2 a,
      ∀ node : PlaneNVBNode r,
        PlaneNVBTree.isInternalAt (O.refinement node.root) node.path ↔
          PlaneNVBTree.isInternalAt (M.refinement node.root) node.path ∨
            PlaneNVBTree.isInternalAt (N.refinement node.root) node.path := by
  refine ⟨⟨fun i => OneDimTreeRefines.join (M.refinement i) (N.refinement i)⟩, ?_⟩
  intro node
  simp only [PlaneNVBTree.isInternalAt_iff_mem_internalPaths,
    OneDimTreeRefines.internalPaths_join, Finset.mem_union]

/-- The intersection of two root-indexed raw internal-history sets is
represented by one finite raw forest selection of the same initial mesh. -/
theorem exists_internal_inter
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBRawForestMeshV2 a) :
    ∃ C : PlaneNVBRawForestMeshV2 a,
      ∀ node : PlaneNVBNode r,
        PlaneNVBTree.isInternalAt (C.refinement node.root) node.path ↔
          PlaneNVBTree.isInternalAt (M.refinement node.root) node.path ∧
            PlaneNVBTree.isInternalAt (N.refinement node.root) node.path := by
  refine ⟨⟨fun i => OneDimTreeRefines.meet (M.refinement i) (N.refinement i)⟩, ?_⟩
  intro node
  simp only [PlaneNVBTree.isInternalAt_iff_mem_internalPaths,
    OneDimTreeRefines.internalPaths_meet, Finset.mem_inter]

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
