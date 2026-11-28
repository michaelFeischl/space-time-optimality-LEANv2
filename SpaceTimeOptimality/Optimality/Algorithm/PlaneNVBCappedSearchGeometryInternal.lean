module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchEvent
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2FixedPatchStep
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTreeIsInternalAt
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetPatchNecessityV2Internal

/-!
Applications of the existing planar geometry to the actual chosen terminal
of an execute event. No favorable terminal is selected by these lemmas.
-/

public section

open Set

namespace SpaceTimeOptimality.Optimality.PlaneNVBCappedSearchMemory

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

/-- Every terminal with no remaining unmatched descent has its exact uniform
patch identity. The terminal is the one supplied by the actual event. -/
theorem terminal_uniform_star (s : PlaneNVBCappedSearchMemory a)
    (terminal : s.LiveLeaf)
    (matched : ¬ ∃ next : PlaneNVBNode r,
      PlaneNVBRawForestMeshV2.UnmatchedDescent s.mesh.val terminal.val next) :
    {other : PlaneNVBNode r | other ∈ s.mesh.val.refinementEdgeStar terminal.val} =
      {other : PlaneNVBNode r |
        other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a terminal.val.path.length).leafNodes ∧
          segment ℝ ((a.nodeTriangle terminal.val).triangle.points 0)
              ((a.nodeTriangle terminal.val).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior} := by
  apply PlaneNVBRawForestMeshV2.matched_refinementEdgeStar_eq_uniform_star
    s.mesh.val s.mesh.property terminal.val terminal.property
  intro other member
  obtain ⟨leaf, incident⟩ :=
    (PlaneNVBRawForestMeshV2.mem_refinementEdgeStar_iff _ _ _).mp member
  by_contra mismatch
  by_cases same : terminal.val = other
  · subst other
    exact mismatch rfl
  · exact matched ⟨other, terminal.property, leaf, same, incident, mismatch⟩

/-- Necessity holds for this reached terminal against every conforming target
in the same forest, without a nesting assumption on that target. -/
theorem terminal_patch_internal_of_mark_internal
    (s : PlaneNVBCappedSearchMemory a) (S : PlaneNVBMeshV2 Ω r a)
    (mark terminal : s.LiveLeaf)
    (descent : Relation.ReflTransGen
      (PlaneNVBRawForestMeshV2.UnmatchedDescent s.mesh.val) mark.val terminal.val)
    (internal : PlaneNVBTree.isInternalAt
      (S.val.refinement mark.val.root) mark.val.path) :
    ∀ other ∈ s.mesh.val.refinementEdgeStar terminal.val,
      PlaneNVBTree.isInternalAt (S.val.refinement other.root) other.path := by
  have terminal_internal := PlaneNVBRawForestMeshV2.internalAt_of_unmatchedDescent_reach
    s.mesh.val S.val s.mesh.property S.property mark.val terminal.val descent internal
  intro other member
  by_cases same : terminal.val = other
  · subst other
    exact terminal_internal
  · obtain ⟨leaf, incident⟩ :=
      (PlaneNVBRawForestMeshV2.mem_refinementEdgeStar_iff _ _ _).mp member
    exact PlaneNVBRawForestMeshV2.incident_neighbor_internal_of_marked_internal
      s.mesh.val S.val s.mesh.property S.property terminal.val other
      terminal.property leaf same incident terminal_internal

end SpaceTimeOptimality.Optimality.PlaneNVBCappedSearchMemory
