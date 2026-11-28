module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetImmediateNecessityV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBAncestorVertexRetentionV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTreeNoninternalAncestorV2Internal

/-!
# Full one-step necessity along a corrected V2 physical edge star
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- If a conforming target makes a current marked leaf internal, every
distinct current leaf incident to the whole marked physical refinement edge
must also be internal in that target. The proof rules out both that leaf and
every possible target ancestor leaf, as required by the source. -/
theorem incident_neighbor_internal_of_marked_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBRawForestMeshV2 a)
    (hM : M.IsConforming) (hN : N.IsConforming)
    (marked other : PlaneNVBNode r)
    (hmarked : marked ∈ M.leafNodes)
    (hother : other ∈ M.leafNodes)
    (hne : marked ≠ other)
    (hincident :
      segment ℝ ((a.nodeTriangle marked).triangle.points 0)
          ((a.nodeTriangle marked).triangle.points 2) ⊆
        (a.nodeTriangle other).triangle.closedInterior)
    (hmarkedInternal : PlaneNVBTree.isInternalAt
      (N.refinement marked.root) marked.path) :
    PlaneNVBTree.isInternalAt (N.refinement other.root) other.path := by
  by_contra hnot
  obtain ⟨ancestor, hancestorLocal, hroot, hprefix⟩ :=
    PlaneNVBNode.ancestor_leaf_of_not_internalAt
      (⟨other.root, []⟩ : PlaneNVBNode r)
      (N.refinement other.root) other.path hnot
  have hancestor : ancestor ∈ N.leafNodes := by
    apply List.mem_flatMap.mpr
    refine ⟨other.root, by simp, ?_⟩
    simpa [leafNodes, rootTree, PlaneNVBRootSplitTree.leafNodes] using
      hancestorLocal
  have hancestorRoot : ancestor.root = other.root := by simpa using hroot
  have hancestorPrefix : ancestor.path <+: other.path := by
    simpa using hprefix
  obtain ⟨targetLeaf, htargetLeaf, hmidVertex⟩ :=
    internalAt_midpoint_vertex_of_leaf N marked hmarkedInternal
  have hmidOtherCell : (a.nodeTriangle marked).edgeMidpoint ∈
      (a.nodeTriangle other).triangle.closedInterior :=
    midpoint_mem_incidentCell a marked other hincident
  have hmidAncestorCell : (a.nodeTriangle marked).edgeMidpoint ∈
      (a.nodeTriangle ancestor).triangle.closedInterior :=
    (a.cell_subset_of_path_prefix ancestor other
      hancestorRoot hancestorPrefix) hmidOtherCell
  have hmidAncestorVertex :=
    leaf_vertex_in_other_cell_is_other_vertex
      N hN targetLeaf ancestor htargetLeaf hancestor
      (a.nodeTriangle marked).edgeMidpoint hmidVertex hmidAncestorCell
  have hmidOtherVertex :=
    a.ancestor_vertex_in_cell_of_path_prefix
      ancestor other (a.nodeTriangle marked).edgeMidpoint
      hancestorRoot hancestorPrefix hmidAncestorVertex hmidOtherCell
  exact (incident_midpoint_not_neighbor_vertex
    M hM marked other hmarked hother hne hincident) hmidOtherVertex

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
