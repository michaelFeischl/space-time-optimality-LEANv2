module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetNeighborNecessityV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFixedPatchV2IdentityInternal

/-!
# Necessity of the reached corrected V2 fixed patch in every conforming target
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- Necessity of internality propagates along each finite coarser-unmatched
descent chain, without any chosen tie order assumption. -/
theorem internalAt_of_unmatchedDescent_reach
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBRawForestMeshV2 a)
    (hM : M.IsConforming) (hN : N.IsConforming)
    (node terminal : PlaneNVBNode r)
    (hreach : Relation.ReflTransGen (UnmatchedDescent M) node terminal)
    (hnodeInternal : PlaneNVBTree.isInternalAt
      (N.refinement node.root) node.path) :
    PlaneNVBTree.isInternalAt
      (N.refinement terminal.root) terminal.path := by
  induction hreach with
  | refl => exact hnodeInternal
  | @tail current next hprefix hstep ih =>
      exact incident_neighbor_internal_of_marked_internal
        M N hM hN current next
        hstep.1 hstep.2.1 hstep.2.2.1
        hstep.2.2.2.1 ih

/-- If a current marked leaf is internal in a conforming target, every
member of every reached terminal edge-star patch is internal in that target.
The returned terminal has the source's exact fixed uniform patch identity. -/
theorem exists_necessary_terminal_fixed_patch
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBRawForestMeshV2 a)
    (hM : M.IsConforming) (hN : N.IsConforming)
    (node : PlaneNVBNode r) (hnode : node ∈ M.leafNodes)
    (hnodeInternal : PlaneNVBTree.isInternalAt
      (N.refinement node.root) node.path) :
    ∃ terminal ∈ M.leafNodes,
      Relation.ReflTransGen (UnmatchedDescent M) node terminal ∧
        {other : PlaneNVBNode r | other ∈ M.refinementEdgeStar terminal} =
          {other : PlaneNVBNode r |
            other ∈ (fullGeneration a terminal.path.length).leafNodes ∧
              segment ℝ ((a.nodeTriangle terminal).triangle.points 0)
                  ((a.nodeTriangle terminal).triangle.points 2) ⊆
                (a.nodeTriangle other).triangle.closedInterior} ∧
        ∀ other ∈ M.refinementEdgeStar terminal,
          PlaneNVBTree.isInternalAt
            (N.refinement other.root) other.path := by
  obtain ⟨terminal, hterminal, hreach, hfixed⟩ :=
    exists_terminal_fixed_uniform_star M hM node hnode
  have hterminalInternal :=
    internalAt_of_unmatchedDescent_reach
      M N hM hN node terminal hreach hnodeInternal
  refine ⟨terminal, hterminal, hreach, hfixed, ?_⟩
  intro other hother
  by_cases heq : terminal = other
  · subst other
    exact hterminalInternal
  · obtain ⟨hotherLeaf, hincident⟩ :=
      (mem_refinementEdgeStar_iff M terminal other).mp hother
    exact incident_neighbor_internal_of_marked_internal
      M N hM hN terminal other
      hterminal hotherLeaf heq hincident hterminalInternal

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
