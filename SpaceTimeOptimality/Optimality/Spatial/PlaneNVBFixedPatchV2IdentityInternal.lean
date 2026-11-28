module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformIncidentNoSplitV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2DescentInternal

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- A conforming matched current edge star is exactly the fixed full
uniform-generation edge star selected by its history depth and physical
refinement segment. -/
theorem matched_refinementEdgeStar_eq_uniform_star
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (hM : M.IsConforming)
    (marked : PlaneNVBNode r) (hmarked : marked ∈ M.leafNodes)
    (hmatched : ∀ other ∈ M.refinementEdgeStar marked,
      ({(a.nodeTriangle other).triangle.points 0,
          (a.nodeTriangle other).triangle.points 2} : Set NVBPlane) =
        ({(a.nodeTriangle marked).triangle.points 0,
          (a.nodeTriangle marked).triangle.points 2} : Set NVBPlane)) :
    {other : PlaneNVBNode r | other ∈ M.refinementEdgeStar marked} =
      {other : PlaneNVBNode r |
        other ∈ (fullGeneration a marked.path.length).leafNodes ∧
          segment ℝ ((a.nodeTriangle marked).triangle.points 0)
              ((a.nodeTriangle marked).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior} := by
  ext other
  constructor
  · intro hother
    exact matched_refinementEdgeStar_subset_uniform_star
      M marked hmatched other hother
  · rintro ⟨huniform, hincident⟩
    obtain ⟨leaf, hleaf, hroot, hprefix⟩ :=
      uniform_incident_has_current_ancestor
        M hM marked other hmarked huniform hincident
    exact uniform_incident_of_current_ancestor_mem_star
      M marked other leaf huniform hincident hmatched hleaf hroot hprefix

/-- Starting from any marked current leaf, the finite unmatched descent
ends at a leaf whose current physical edge star equals the fixed uniform
patch for that terminal history and edge. No matching premise is added. -/
theorem exists_terminal_fixed_uniform_star
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (hM : M.IsConforming)
    (node : PlaneNVBNode r) (hnode : node ∈ M.leafNodes) :
    ∃ terminal ∈ M.leafNodes,
      Relation.ReflTransGen (UnmatchedDescent M) node terminal ∧
        {other : PlaneNVBNode r |
          other ∈ M.refinementEdgeStar terminal} =
          {other : PlaneNVBNode r |
            other ∈ (fullGeneration a terminal.path.length).leafNodes ∧
              segment ℝ ((a.nodeTriangle terminal).triangle.points 0)
                  ((a.nodeTriangle terminal).triangle.points 2) ⊆
                (a.nodeTriangle other).triangle.closedInterior} := by
  obtain ⟨terminal, hleaf, hreach, hmatched⟩ :=
    exists_terminal_matchedEdgeStar M hM node hnode
  refine ⟨terminal, hleaf, hreach, ?_⟩
  apply matched_refinementEdgeStar_eq_uniform_star M hM terminal hleaf
  intro other hother
  obtain ⟨hcurrent, hincident⟩ :=
    (mem_refinementEdgeStar_iff M terminal other).mp hother
  exact hmatched other hcurrent hincident

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
