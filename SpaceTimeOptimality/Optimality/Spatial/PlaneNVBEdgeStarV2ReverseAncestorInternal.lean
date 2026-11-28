module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBAncestorCellV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2FixedPatchInclusionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2StructureInternal

/-!
# Ancestor branch of the corrected V2 fixed-patch reverse inclusion

A current leaf that is an ancestor of a uniform incident node must equal
that node when the whole current edge star is matched. The remaining case
is that the uniform incident node itself has already been split in the
current forest.
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- Every leaf in full uniform generation `g` has history depth `g`. -/
theorem fullGeneration_leaf_path_length
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (g : ℕ) (node : PlaneNVBNode r)
    (hnode : node ∈ (fullGeneration a g).leafNodes) :
    node.path.length = g := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hnode
  have htree : node ∈
      (⟨i, []⟩ : PlaneNVBNode r).leafNodes (PlaneNVBUniformTree.fullTree g) := by
    simpa [fullGeneration, rootTree, PlaneNVBRootSplitTree.leafNodes] using hi
  simpa using PlaneNVBUniformTree.mem_leafNodes_fullTree_path_length
    (⟨i, []⟩ : PlaneNVBNode r) g htree

/-- If an incident generation-`g` uniform node has a current ancestor
leaf, matched edge-star geometry forces that leaf to be the uniform node
itself. This is the ancestor half of fixed-patch reverse inclusion. -/
theorem uniform_incident_of_current_ancestor_mem_star
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (marked uniform leaf : PlaneNVBNode r)
    (huniform : uniform ∈
      (fullGeneration a marked.path.length).leafNodes)
    (hincident :
      segment ℝ ((a.nodeTriangle marked).triangle.points 0)
          ((a.nodeTriangle marked).triangle.points 2) ⊆
        (a.nodeTriangle uniform).triangle.closedInterior)
    (hmatched : ∀ other ∈ M.refinementEdgeStar marked,
      ({(a.nodeTriangle other).triangle.points 0,
          (a.nodeTriangle other).triangle.points 2} : Set NVBPlane) =
        ({(a.nodeTriangle marked).triangle.points 0,
          (a.nodeTriangle marked).triangle.points 2} : Set NVBPlane))
    (hleaf : leaf ∈ M.leafNodes)
    (hroot : leaf.root = uniform.root)
    (hprefix : leaf.path <+: uniform.path) :
    uniform ∈ M.refinementEdgeStar marked := by
  have hcell := a.cell_subset_of_path_prefix leaf uniform hroot hprefix
  have hleafIncident :
      segment ℝ ((a.nodeTriangle marked).triangle.points 0)
          ((a.nodeTriangle marked).triangle.points 2) ⊆
        (a.nodeTriangle leaf).triangle.closedInterior :=
    hincident.trans hcell
  have hleafStar : leaf ∈ M.refinementEdgeStar marked :=
    (mem_refinementEdgeStar_iff M marked leaf).mpr ⟨hleaf, hleafIncident⟩
  have hleafDepth := incident_matching_depth_eq a marked leaf
    hleafIncident (hmatched leaf hleafStar)
  have huniformDepth := fullGeneration_leaf_path_length a
    marked.path.length uniform huniform
  obtain ⟨suffix, hpath⟩ := hprefix
  have hsuffix : suffix = [] := by
    have hzero : suffix.length = 0 := by
      have hlen := congrArg List.length hpath
      simp only [List.length_append] at hlen
      omega
    exact List.length_eq_zero_iff.mp hzero
  have hpathEq : leaf.path = uniform.path := by
    simpa [hsuffix] using hpath
  have heq : leaf = uniform := by
    cases leaf
    cases uniform
    simp_all
  exact heq ▸ hleafStar

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
