module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2ExhaustiveInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2InvariantInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2SharedFaceInternal

/-!
# Same-generation matching in a corrected V2 current edge star

An arbitrary conforming adaptive forest may contain coarser neighbors. This
theorem transfers matching from the checked full uniform generation only for
an incident neighbor with exactly the marked history depth.
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- A distinct current leaf incident to the whole marked refinement edge
and at the same generation has exactly the same refinement-edge endpoints.
The result needs only current physical conformity, not a matching invariant
assumed on the adaptive mesh. -/
theorem sameGeneration_incident_refinement_pair_eq
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (hM : M.IsConforming)
    (node other : PlaneNVBNode r)
    (hnode : node ∈ M.leafNodes) (hother : other ∈ M.leafNodes)
    (hne : node ≠ other)
    (hdepth : other.path.length = node.path.length)
    (hincident :
      segment ℝ ((a.nodeTriangle node).triangle.points 0)
          ((a.nodeTriangle node).triangle.points 2) ⊆
        (a.nodeTriangle other).triangle.closedInterior) :
    ({(a.nodeTriangle other).triangle.points 0,
        (a.nodeTriangle other).triangle.points 2} : Set NVBPlane) =
      ({(a.nodeTriangle node).triangle.points 0,
        (a.nodeTriangle node).triangle.points 2} : Set NVBPlane) := by
  have hpair := incident_common_vertices_eq_refinement_pair
    M hM node other hnode hother hne hincident
  have hcard := incident_common_vertices_ncard_eq_two
    M hM node other hnode hother hne hincident
  let U := fullGeneration a node.path.length
  have hnU : node ∈ U.leafNodes :=
    mem_fullGeneration_leafNodes_of_path_length a node
  have hoU : other ∈ U.leafNodes := by
    change other ∈ (fullGeneration a node.path.length).leafNodes
    rw [← hdepth]
    exact mem_fullGeneration_leafNodes_of_path_length a other
  have hmatch := (fullGeneration_hasMatchingLeaves a node.path.length)
    node hnU other hoU hne hcard
  exact (hmatch.mp hpair.symm).trans hpair

/-- Consequently, a current incident leaf whose refinement endpoint pair
differs from the marked pair cannot be at the marked generation. The
strictly-coarser conclusion needs the separate no-finer-incidence geometry. -/
theorem mismatching_incident_depth_ne
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (hM : M.IsConforming)
    (node other : PlaneNVBNode r)
    (hnode : node ∈ M.leafNodes) (hother : other ∈ M.leafNodes)
    (hne : node ≠ other)
    (hincident :
      segment ℝ ((a.nodeTriangle node).triangle.points 0)
          ((a.nodeTriangle node).triangle.points 2) ⊆
        (a.nodeTriangle other).triangle.closedInterior)
    (hmismatch :
      ({(a.nodeTriangle other).triangle.points 0,
          (a.nodeTriangle other).triangle.points 2} : Set NVBPlane) ≠
        ({(a.nodeTriangle node).triangle.points 0,
          (a.nodeTriangle node).triangle.points 2} : Set NVBPlane)) :
    other.path.length ≠ node.path.length := by
  intro hdepth
  exact hmismatch (sameGeneration_incident_refinement_pair_eq
    M hM node other hnode hother hne hdepth hincident)

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
