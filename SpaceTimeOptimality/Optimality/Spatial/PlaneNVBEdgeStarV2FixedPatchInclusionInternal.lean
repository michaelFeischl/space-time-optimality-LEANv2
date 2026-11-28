module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMatchedEdgePatchV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2NoFinerInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2ExhaustiveInternal

/-!
# The checked current-to-uniform inclusion for a matched corrected V2 edge star

The converse inclusion requires a physical coverage/sector lemma and is not
asserted here.
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- Two nodes incident along the first node's whole refinement edge have
the same generation if their physical refinement endpoint pairs agree.
This excludes a coarser incident node with the same refinement edge. -/
theorem incident_matching_depth_eq
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (node other : PlaneNVBNode r)
    (hincident :
      segment ℝ ((a.nodeTriangle node).triangle.points 0)
          ((a.nodeTriangle node).triangle.points 2) ⊆
        (a.nodeTriangle other).triangle.closedInterior)
    (hpair :
      ({(a.nodeTriangle other).triangle.points 0,
          (a.nodeTriangle other).triangle.points 2} : Set NVBPlane) =
        ({(a.nodeTriangle node).triangle.points 0,
          (a.nodeTriangle node).triangle.points 2} : Set NVBPlane)) :
    other.path.length = node.path.length := by
  have hle := incident_node_depth_le a node other hincident
  have hseg :
      segment ℝ ((a.nodeTriangle other).triangle.points 0)
          ((a.nodeTriangle other).triangle.points 2) =
        segment ℝ ((a.nodeTriangle node).triangle.points 0)
          ((a.nodeTriangle node).triangle.points 2) := by
    simpa only [convexHull_pair] using congrArg (convexHull ℝ) hpair
  have hreverse :
      segment ℝ ((a.nodeTriangle other).triangle.points 0)
          ((a.nodeTriangle other).triangle.points 2) ⊆
        (a.nodeTriangle node).triangle.closedInterior := by
    rw [hseg]
    exact refinementEdge_subset_nodeCell a node
  have hge := incident_node_depth_le a other node hreverse
  omega

/-- Every current member of a matched refinement-edge star is a member of
the generation-specific uniform edge star with the same physical edge. -/
theorem matched_refinementEdgeStar_subset_uniform_star
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (node : PlaneNVBNode r)
    (hmatched : ∀ other ∈ M.refinementEdgeStar node,
      ({(a.nodeTriangle other).triangle.points 0,
          (a.nodeTriangle other).triangle.points 2} : Set NVBPlane) =
        ({(a.nodeTriangle node).triangle.points 0,
          (a.nodeTriangle node).triangle.points 2} : Set NVBPlane)) :
    ∀ other ∈ M.refinementEdgeStar node,
      other ∈ (fullGeneration a node.path.length).leafNodes ∧
        segment ℝ ((a.nodeTriangle node).triangle.points 0)
            ((a.nodeTriangle node).triangle.points 2) ⊆
          (a.nodeTriangle other).triangle.closedInterior := by
  intro other hother
  have hincident := (mem_refinementEdgeStar_iff M node other).mp hother |>.2
  have hdepth := incident_matching_depth_eq a node other hincident
    (hmatched other hother)
  constructor
  · rw [← hdepth]
    exact mem_fullGeneration_leafNodes_of_path_length a other
  · exact hincident

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
