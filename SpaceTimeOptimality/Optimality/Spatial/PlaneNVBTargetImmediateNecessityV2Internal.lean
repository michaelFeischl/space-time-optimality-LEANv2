module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInternalMidpointVertexV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2SharedFaceInternal

/-!
# First target-necessity step for a corrected V2 unmatched edge neighbor

This excludes the same neighboring history as a target leaf. The stronger
source assertion must also exclude a target leaf at an ancestor history.
-/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality

private theorem simplex_vertex_mem_common_face_v2
    (t : TwoDimNVBTriangle) (E : Set NVBPlane)
    (hE : E ⊆ Set.range t.triangle.points) (i : Fin 3)
    (hi : t.triangle.points i ∈ convexHull ℝ E) :
    t.triangle.points i ∈ E := by
  classical
  by_contra hnot
  have hsub : E ⊆ t.triangle.points '' (Set.univ \ {i}) := by
    intro x hx
    obtain ⟨j, rfl⟩ := hE hx
    have hji : j ≠ i := by
      intro h
      subst j
      exact hnot hx
    exact ⟨j, by simp [hji], rfl⟩
  have hspan : t.triangle.points i ∈
      affineSpan ℝ (t.triangle.points '' (Set.univ \ {i})) :=
    (affineSpan_mono ℝ hsub) (convexHull_subset_affineSpan E hi)
  exact (t.triangle.independent.notMem_affineSpan_sdiff i Set.univ) hspan

namespace PlaneNVBRawForestMeshV2

/-- In a physically conforming target forest, a vertex of one leaf lying
inside another leaf must be an actual vertex of the latter. -/
theorem leaf_vertex_in_other_cell_is_other_vertex
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (N : PlaneNVBRawForestMeshV2 a) (hN : N.IsConforming)
    (leaf other : PlaneNVBNode r)
    (hleaf : leaf ∈ N.leafNodes) (hother : other ∈ N.leafNodes)
    (x : NVBPlane)
    (hvertex : x ∈ Set.range (a.nodeTriangle leaf).triangle.points)
    (hcell : x ∈ (a.nodeTriangle other).triangle.closedInterior) :
    x ∈ Set.range (a.nodeTriangle other).triangle.points := by
  by_cases heq : leaf = other
  · simpa [heq] using hvertex
  · obtain ⟨i, hi⟩ := hvertex
    have hleafCell : x ∈ (a.nodeTriangle leaf).triangle.closedInterior := by
      rw [← hi]
      exact (a.nodeTriangle leaf).triangle.point_mem_closedInterior i
    have hface := (hN leaf hleaf other hother heq).2
    have hcommon : (a.nodeTriangle leaf).triangle.points i ∈
        convexHull ℝ
          (Set.range (a.nodeTriangle leaf).triangle.points ∩
            Set.range (a.nodeTriangle other).triangle.points) := by
      rw [hi, ← hface]
      exact ⟨hleafCell, hcell⟩
    have hiCommon := simplex_vertex_mem_common_face_v2
      (a.nodeTriangle leaf)
      (Set.range (a.nodeTriangle leaf).triangle.points ∩
        Set.range (a.nodeTriangle other).triangle.points)
      Set.inter_subset_left i hcommon
    rw [← hi]
    exact hiCommon.2

/-- If the marked current history is internal in a conforming target, a
distinct current leaf containing its whole physical refinement edge cannot
remain that same leaf in the target. This is the exact same-history portion
of the source's necessity propagation. -/
theorem incident_neighbor_not_target_leaf_of_marked_internal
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
    (hinternal : PlaneNVBTree.isInternalAt
      (N.refinement marked.root) marked.path) :
    other ∉ N.leafNodes := by
  intro hotherTarget
  obtain ⟨targetLeaf, htargetLeaf, hmidVertex⟩ :=
    internalAt_midpoint_vertex_of_leaf N marked hinternal
  have hmidOtherCell : (a.nodeTriangle marked).edgeMidpoint ∈
      (a.nodeTriangle other).triangle.closedInterior :=
    midpoint_mem_incidentCell a marked other hincident
  have hmidOtherVertex :=
    leaf_vertex_in_other_cell_is_other_vertex
      N hN targetLeaf other htargetLeaf hotherTarget
      (a.nodeTriangle marked).edgeMidpoint hmidVertex hmidOtherCell
  exact (incident_midpoint_not_neighbor_vertex
    M hM marked other hmarked hother hne hincident) hmidOtherVertex

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
