module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFixedPatchV2IdentityInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2StructureInternal

/-!
# Equality of actual fixed patches with a common member

The existing uniform-generation matching theorem identifies the depth and
refinement edge of every member. No bound on patch cardinality is used.
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

private theorem uniform_leaf_depth
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (g : ℕ) (node : PlaneNVBNode r)
    (h : node ∈ (fullGeneration a g).leafNodes) : node.path.length = g := by
  obtain ⟨root, _, hroot⟩ := List.mem_flatMap.mp h
  have hdepth := PlaneNVBUniformTree.mem_leafNodes_fullTree_path_length
    (⟨root, []⟩ : PlaneNVBNode r) g hroot
  simpa only [List.length_nil, Nat.zero_add] using hdepth

/-- Each member of a fixed uniform patch has the terminal's depth and
refinement endpoint pair. -/
theorem uniform_patch_member_depth_pair
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (terminal node : PlaneNVBNode r)
    (hnode : node ∈ (fullGeneration a terminal.path.length).leafNodes)
    (hincident : segment ℝ ((a.nodeTriangle terminal).triangle.points 0)
        ((a.nodeTriangle terminal).triangle.points 2) ⊆
      (a.nodeTriangle node).triangle.closedInterior) :
    node.path.length = terminal.path.length ∧
      ({(a.nodeTriangle node).triangle.points 0,
          (a.nodeTriangle node).triangle.points 2} : Set NVBPlane) =
        ({(a.nodeTriangle terminal).triangle.points 0,
          (a.nodeTriangle terminal).triangle.points 2} : Set NVBPlane) := by
  have hdepth := uniform_leaf_depth a terminal.path.length node hnode
  refine ⟨hdepth, ?_⟩
  by_cases heq : terminal = node
  · subst node
    rfl
  · exact sameGeneration_incident_refinement_pair_eq
      (fullGeneration a terminal.path.length)
      (fullGeneration_isConforming a terminal.path.length)
      terminal node (mem_fullGeneration_leafNodes_of_path_length a terminal)
      hnode heq hdepth hincident

/-- Two actual current patches equal to their fixed uniform stars are equal
as soon as they have a common node. The current meshes need not be nested. -/
theorem refinementEdgeStar_eq_of_fixed_common_mem
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBRawForestMeshV2 a) (z t common : PlaneNVBNode r)
    (hM : {other : PlaneNVBNode r | other ∈ M.refinementEdgeStar z} =
      {other : PlaneNVBNode r |
        other ∈ (fullGeneration a z.path.length).leafNodes ∧
          segment ℝ ((a.nodeTriangle z).triangle.points 0)
              ((a.nodeTriangle z).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior})
    (hN : {other : PlaneNVBNode r | other ∈ N.refinementEdgeStar t} =
      {other : PlaneNVBNode r |
        other ∈ (fullGeneration a t.path.length).leafNodes ∧
          segment ℝ ((a.nodeTriangle t).triangle.points 0)
              ((a.nodeTriangle t).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior})
    (hcM : common ∈ M.refinementEdgeStar z)
    (hcN : common ∈ N.refinementEdgeStar t) :
    M.refinementEdgeStar z = N.refinementEdgeStar t := by
  have hcM' : common ∈ (fullGeneration a z.path.length).leafNodes ∧
      segment ℝ ((a.nodeTriangle z).triangle.points 0)
          ((a.nodeTriangle z).triangle.points 2) ⊆
        (a.nodeTriangle common).triangle.closedInterior := by
    exact (Set.ext_iff.mp hM common).mp hcM
  have hcN' : common ∈ (fullGeneration a t.path.length).leafNodes ∧
      segment ℝ ((a.nodeTriangle t).triangle.points 0)
          ((a.nodeTriangle t).triangle.points 2) ⊆
        (a.nodeTriangle common).triangle.closedInterior := by
    exact (Set.ext_iff.mp hN common).mp hcN
  have hm := uniform_patch_member_depth_pair a z common hcM'.1 hcM'.2
  have hn := uniform_patch_member_depth_pair a t common hcN'.1 hcN'.2
  have hdepth : z.path.length = t.path.length := hm.1.symm.trans hn.1
  have hsegment :
      segment ℝ ((a.nodeTriangle z).triangle.points 0)
          ((a.nodeTriangle z).triangle.points 2) =
        segment ℝ ((a.nodeTriangle t).triangle.points 0)
          ((a.nodeTriangle t).triangle.points 2) := by
    simpa only [convexHull_pair] using
      congrArg (convexHull ℝ) (hm.2.symm.trans hn.2)
  apply Finset.ext
  intro other
  have hm' := Set.ext_iff.mp hM other
  have hn' := Set.ext_iff.mp hN other
  simp only [Set.mem_ofPred_eq] at hm' hn'
  change (other ∈ M.refinementEdgeStar z ↔ other ∈ N.refinementEdgeStar t)
  rw [hm', hn', hdepth, hsegment]

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
