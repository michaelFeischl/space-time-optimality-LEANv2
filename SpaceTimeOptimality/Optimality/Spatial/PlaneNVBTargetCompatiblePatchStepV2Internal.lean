module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetPatchNecessityV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMatchedEdgePatchV2ConformityInternal

/-!
# One conforming corrected V2 patch step compatible with a conforming target

This is the local step needed by the later finite target-reachability
induction. It does not yet prove the resulting mesh is a submesh of target.
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBMeshV2

/-- If a current marked leaf is internal in a conforming target, there is
an actual conforming matched-patch step. Its finite selected patch is exactly
the uniform fixed patch, and every selected history is internal in the
target. No tie choice or target-refinement premise is inserted. -/
theorem exists_target_compatible_patch_step
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a)
    (node : PlaneNVBNode r) (hnode : node ∈ M.val.leafNodes)
    (hnodeInternal : PlaneNVBTree.isInternalAt
      (N.val.refinement node.root) node.path) :
    ∃ terminal ∈ M.val.leafNodes,
      Relation.ReflTransGen
          (PlaneNVBRawForestMeshV2.UnmatchedDescent M.val) node terminal ∧
        {other : PlaneNVBNode r |
          other ∈ M.val.refinementEdgeStar terminal} =
          {other : PlaneNVBNode r |
            other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a
                terminal.path.length).leafNodes ∧
              segment ℝ ((a.nodeTriangle terminal).triangle.points 0)
                  ((a.nodeTriangle terminal).triangle.points 2) ⊆
                (a.nodeTriangle other).triangle.closedInterior} ∧
        (∀ other ∈ M.val.refinementEdgeStar terminal,
          PlaneNVBTree.isInternalAt
            (N.val.refinement other.root) other.path) ∧
        ∃ K : PlaneNVBMeshV2 Ω r a,
          K.val = M.val.splitRefinementEdgeStar terminal := by
  obtain ⟨terminal, hterminal, hreach, hmatched⟩ :=
    PlaneNVBRawForestMeshV2.exists_terminal_matchedEdgeStar
      M.val M.property node hnode
  have hmatching : ∀ other ∈ M.val.refinementEdgeStar terminal,
      ({(a.nodeTriangle other).triangle.points 0,
          (a.nodeTriangle other).triangle.points 2} : Set NVBPlane) =
        ({(a.nodeTriangle terminal).triangle.points 0,
          (a.nodeTriangle terminal).triangle.points 2} : Set NVBPlane) := by
    intro other hother
    obtain ⟨hcurrent, hincident⟩ :=
      (PlaneNVBRawForestMeshV2.mem_refinementEdgeStar_iff
        M.val terminal other).mp hother
    exact hmatched other hcurrent hincident
  have hfixed := PlaneNVBRawForestMeshV2.matched_refinementEdgeStar_eq_uniform_star
    M.val M.property terminal hterminal hmatching
  have hterminalInternal :=
    PlaneNVBRawForestMeshV2.internalAt_of_unmatchedDescent_reach
      M.val N.val M.property N.property node terminal hreach hnodeInternal
  have hpatchInternal : ∀ other ∈ M.val.refinementEdgeStar terminal,
      PlaneNVBTree.isInternalAt
        (N.val.refinement other.root) other.path := by
    intro other hother
    by_cases heq : terminal = other
    · subst other
      exact hterminalInternal
    · obtain ⟨hotherLeaf, hincident⟩ :=
        (PlaneNVBRawForestMeshV2.mem_refinementEdgeStar_iff
          M.val terminal other).mp hother
      exact PlaneNVBRawForestMeshV2.incident_neighbor_internal_of_marked_internal
        M.val N.val M.property N.property terminal other
        hterminal hotherLeaf heq hincident hterminalInternal
  have hnext := PlaneNVBRawForestMeshV2.splitRefinementEdgeStar_isConforming_of_matched
    M.val M.property terminal hmatching
  exact ⟨terminal, hterminal, hreach, hfixed, hpatchInternal,
    ⟨⟨M.val.splitRefinementEdgeStar terminal, hnext⟩, rfl⟩⟩

end PlaneNVBMeshV2
end SpaceTimeOptimality.Optimality
