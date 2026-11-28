module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2SameGenerationInternal
public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildNoWholeRefinementEdgeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2LeafNodesInternal

/-!
# No finer corrected planar NVB leaf contains a whole old refinement edge
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

private theorem selectedChild_cell_subset_parent
    (t : TwoDimNVBTriangle) (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ⊆
      t.triangle.closedInterior := by
  cases side
  · simpa [TwoDimNVBTriangle.selectedChild] using t.leftChild_cell_subset
  · simpa [TwoDimNVBTriangle.selectedChild] using t.rightChild_cell_subset

/-- A generation-`g+1` leaf cannot contain the whole refinement edge of
any generation-`g` leaf. -/
theorem no_whole_refinement_edge_in_next_fullGeneration
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (g : ℕ) (node other : PlaneNVBNode r)
    (hnode : node ∈ (fullGeneration a g).leafNodes)
    (hother : other ∈ (fullGeneration a (g + 1)).leafNodes) :
    ¬ segment ℝ ((a.nodeTriangle node).triangle.points 0)
        ((a.nodeTriangle node).triangle.points 2) ⊆
      (a.nodeTriangle other).triangle.closedInterior := by
  obtain ⟨parent, hp, side, rfl⟩ :=
    (mem_fullGeneration_succ_iff a g other).mp hother
  rw [a.nodeTriangle_child]
  intro hsub
  by_cases heq : node = parent
  · subst parent
    exact (a.nodeTriangle node).parent_refinement_edge_not_subset_selectedChild
      side hsub
  · have hsubParent :
        segment ℝ ((a.nodeTriangle node).triangle.points 0)
            ((a.nodeTriangle node).triangle.points 2) ⊆
          (a.nodeTriangle parent).triangle.closedInterior :=
        hsub.trans (selectedChild_cell_subset_parent (a.nodeTriangle parent) side)
    let U := fullGeneration a g
    have hface := incident_common_vertices_eq_refinement_pair
      U (fullGeneration_isConforming a g) node parent hnode hp heq hsubParent
    have hcard := incident_common_vertices_ncard_eq_two
      U (fullGeneration_isConforming a g) node parent hnode hp heq hsubParent
    have hmatch := (fullGeneration_hasMatchingLeaves a g)
      node hnode parent hp heq hcard
    have hpair :
        ({(a.nodeTriangle parent).triangle.points 0,
            (a.nodeTriangle parent).triangle.points 2} : Set NVBPlane) =
          ({(a.nodeTriangle node).triangle.points 0,
            (a.nodeTriangle node).triangle.points 2} : Set NVBPlane) :=
      (hmatch.mp hface.symm).trans hface
    have hedge :
        segment ℝ ((a.nodeTriangle parent).triangle.points 0)
            ((a.nodeTriangle parent).triangle.points 2) =
          segment ℝ ((a.nodeTriangle node).triangle.points 0)
            ((a.nodeTriangle node).triangle.points 2) := by
      simpa only [convexHull_pair] using congrArg (convexHull ℝ) hpair
    exact (a.nodeTriangle parent).parent_refinement_edge_not_subset_selectedChild
      side (hedge ▸ hsub)

/-- Once a full uniform generation has bisected an old refinement edge,
no leaf at any later full generation contains that whole edge. -/
theorem no_whole_refinement_edge_in_later_fullGeneration
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (g : ℕ) (node : PlaneNVBNode r)
    (hnode : node ∈ (fullGeneration a g).leafNodes)
    (d : ℕ) (other : PlaneNVBNode r)
    (hother : other ∈ (fullGeneration a (g + 1 + d)).leafNodes) :
    ¬ segment ℝ ((a.nodeTriangle node).triangle.points 0)
        ((a.nodeTriangle node).triangle.points 2) ⊆
      (a.nodeTriangle other).triangle.closedInterior := by
  induction d generalizing other with
  | zero =>
      exact no_whole_refinement_edge_in_next_fullGeneration a g node other
        hnode (by simpa using hother)
  | succ d ih =>
      have hnext : other ∈ (fullGeneration a ((g + 1 + d) + 1)).leafNodes := by
        simpa only [Nat.add_assoc] using hother
      obtain ⟨parent, hp, side, rfl⟩ :=
        (mem_fullGeneration_succ_iff a (g + 1 + d) other).mp hnext
      rw [a.nodeTriangle_child]
      intro hsub
      exact ih parent hp
        (hsub.trans (selectedChild_cell_subset_parent (a.nodeTriangle parent) side))

/-- No physical triangle of a strictly finer corrected V2 forest node can
contain the entire refinement edge of an older node. -/
theorem incident_node_depth_le
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (node other : PlaneNVBNode r)
    (hincident :
      segment ℝ ((a.nodeTriangle node).triangle.points 0)
          ((a.nodeTriangle node).triangle.points 2) ⊆
        (a.nodeTriangle other).triangle.closedInterior) :
    other.path.length ≤ node.path.length := by
  by_contra hnot
  have hgt : node.path.length < other.path.length := by omega
  let d := other.path.length - (node.path.length + 1)
  have hlevel : other.path.length = node.path.length + 1 + d := by
    dsimp [d]
    omega
  have hn := mem_fullGeneration_leafNodes_of_path_length a node
  have ho : other ∈
      (fullGeneration a (node.path.length + 1 + d)).leafNodes := by
    rw [← hlevel]
    exact mem_fullGeneration_leafNodes_of_path_length a other
  exact (no_whole_refinement_edge_in_later_fullGeneration
    a node.path.length node hn d other ho) hincident

/-- Any unmatched current neighbor incident to the whole marked refinement
edge is strictly coarser. This is the source's descent measure. -/
theorem mismatching_incident_depth_lt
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
    other.path.length < node.path.length := by
  have hle := incident_node_depth_le a node other hincident
  have hneDepth := mismatching_incident_depth_ne M hM node other
    hnode hother hne hincident hmismatch
  omega

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
