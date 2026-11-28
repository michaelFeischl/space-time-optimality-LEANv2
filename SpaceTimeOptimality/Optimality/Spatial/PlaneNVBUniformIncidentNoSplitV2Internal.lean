module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetHistoryMidpointWitnessV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2ReverseAncestorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2InvariantInternal
public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildSupport

/-!
# A conforming current leaf forbids a split across its whole uniform edge
-/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality

private theorem midpoint_eq_of_refinement_pair_eq_v2
    (t u : TwoDimNVBTriangle)
    (hpair : ({t.triangle.points 0, t.triangle.points 2} : Set NVBPlane) =
      {u.triangle.points 0, u.triangle.points 2}) :
    t.edgeMidpoint = u.edgeMidpoint := by
  rw [t.edgeMidpoint_eq_midpoint, u.edgeMidpoint_eq_midpoint]
  rcases Set.pair_eq_pair_iff.mp hpair with ⟨h0, h2⟩ | ⟨h02, h20⟩
  · rw [h0, h2]
  · rw [h02, h20]
    exact midpoint_comm _ _

private theorem midpoint_not_parent_vertex_v2
    (t : TwoDimNVBTriangle) :
    t.edgeMidpoint ∉ Set.range t.triangle.points := by
  rintro ⟨i, hi⟩
  fin_cases i
  · have hi0 : t.triangle.points 0 = t.edgeMidpoint := by simpa using hi
    exact t.midpoint_ne_left hi0
  · have hmidspan : t.edgeMidpoint ∈
        affineSpan ℝ ({t.triangle.points 0, t.triangle.points 2} : Set NVBPlane) := by
      apply convexHull_subset_affineSpan
      rw [convexHull_pair, t.edgeMidpoint_eq_midpoint]
      exact midpoint_mem_segment _ _
    have hsub : ({t.triangle.points 0, t.triangle.points 2} : Set NVBPlane) ⊆
        t.triangle.points '' (Set.univ \ {(1 : Fin 3)}) := by
      intro x hx
      rcases hx with rfl | rfl
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨2, by simp, rfl⟩
    have hbad : t.triangle.points 1 ∈
        affineSpan ℝ (t.triangle.points '' (Set.univ \ {(1 : Fin 3)})) := by
      have hi1 : t.triangle.points 1 = t.edgeMidpoint := by simpa using hi
      simpa [hi1] using (affineSpan_mono ℝ hsub) hmidspan
    exact (t.triangle.independent.notMem_affineSpan_sdiff 1 Set.univ) hbad
  · have hi2 : t.triangle.points 2 = t.edgeMidpoint := by simpa using hi
    exact t.midpoint_ne_right hi2

private theorem simplex_vertex_mem_face_vertices_v2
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

private theorem ancestor_or_midpoint_current_leaf
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (uniform : PlaneNVBNode r) :
    (∃ leaf ∈ M.leafNodes,
        leaf.root = uniform.root ∧ leaf.path <+: uniform.path) ∨
      (∃ leaf ∈ M.leafNodes,
        (a.nodeTriangle uniform).edgeMidpoint ∈
          Set.range (a.nodeTriangle leaf).triangle.points) := by
  rcases PlaneNVBNode.ancestor_or_midpoint_vertex a
      (⟨uniform.root, []⟩ : PlaneNVBNode r)
      (M.refinement uniform.root) uniform.path with hancestor | hmidpoint
  · left
    obtain ⟨leaf, hleaf, hroot, hprefix⟩ := hancestor
    refine ⟨leaf, ?_, hroot, by simpa using hprefix⟩
    apply List.mem_flatMap.mpr
    refine ⟨uniform.root, by simp, ?_⟩
    simpa [leafNodes, rootTree, PlaneNVBRootSplitTree.leafNodes] using hleaf
  · right
    obtain ⟨leaf, hleaf, hvertex⟩ := hmidpoint
    refine ⟨leaf, ?_, by simpa using hvertex⟩
    apply List.mem_flatMap.mpr
    refine ⟨uniform.root, by simp, ?_⟩
    simpa [leafNodes, rootTree, PlaneNVBRootSplitTree.leafNodes] using hleaf

private theorem marked_midpoint_not_other_leaf_vertex
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (hM : M.IsConforming)
    (marked leaf : PlaneNVBNode r)
    (hmarked : marked ∈ M.leafNodes) (hleaf : leaf ∈ M.leafNodes)
    (hmidvertex : (a.nodeTriangle marked).edgeMidpoint ∈
      Set.range (a.nodeTriangle leaf).triangle.points) : False := by
  by_cases heq : marked = leaf
  · subst leaf
    exact midpoint_not_parent_vertex_v2 (a.nodeTriangle marked) hmidvertex
  · obtain ⟨i, hi⟩ := hmidvertex
    have hmidMarked : (a.nodeTriangle marked).edgeMidpoint ∈
        (a.nodeTriangle marked).triangle.closedInterior := by
      apply refinementEdge_subset_nodeCell a marked
      rw [(a.nodeTriangle marked).edgeMidpoint_eq_midpoint]
      exact midpoint_mem_segment _ _
    have hmidLeaf : (a.nodeTriangle marked).edgeMidpoint ∈
        (a.nodeTriangle leaf).triangle.closedInterior := by
      rw [← hi]
      exact (a.nodeTriangle leaf).triangle.point_mem_closedInterior i
    have hface := (hM marked hmarked leaf hleaf heq).2
    have hmidHull : (a.nodeTriangle leaf).triangle.points i ∈
        convexHull ℝ
          (Set.range (a.nodeTriangle marked).triangle.points ∩
            Set.range (a.nodeTriangle leaf).triangle.points) := by
      rw [hi, ← hface]
      exact ⟨hmidMarked, hmidLeaf⟩
    have hmidCommon := simplex_vertex_mem_face_vertices_v2
      (a.nodeTriangle leaf)
      (Set.range (a.nodeTriangle marked).triangle.points ∩
        Set.range (a.nodeTriangle leaf).triangle.points)
      Set.inter_subset_right i hmidHull
    have hmidMarkedVertex : (a.nodeTriangle marked).edgeMidpoint ∈
        Set.range (a.nodeTriangle marked).triangle.points := by
      rw [← hi]
      exact hmidCommon.1
    exact midpoint_not_parent_vertex_v2 (a.nodeTriangle marked)
      hmidMarkedVertex

/-- Source no-hanging-edge geometry: an incident full-generation node has
a current ancestor leaf whenever the marked node is a current leaf of a
physically conforming corrected V2 mesh. -/
theorem uniform_incident_has_current_ancestor
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (hM : M.IsConforming)
    (marked uniform : PlaneNVBNode r)
    (hmarked : marked ∈ M.leafNodes)
    (huniform : uniform ∈
      (fullGeneration a marked.path.length).leafNodes)
    (hincident :
      segment ℝ ((a.nodeTriangle marked).triangle.points 0)
          ((a.nodeTriangle marked).triangle.points 2) ⊆
        (a.nodeTriangle uniform).triangle.closedInterior) :
    ∃ leaf ∈ M.leafNodes,
      leaf.root = uniform.root ∧ leaf.path <+: uniform.path := by
  rcases ancestor_or_midpoint_current_leaf M uniform with hancestor | hvertex
  · exact hancestor
  · obtain ⟨leaf, hleaf, hvertex⟩ := hvertex
    have hmarkedUniform : marked ∈
        (fullGeneration a marked.path.length).leafNodes :=
      mem_fullGeneration_leafNodes_of_path_length a marked
    have hpair :
        ({(a.nodeTriangle uniform).triangle.points 0,
            (a.nodeTriangle uniform).triangle.points 2} : Set NVBPlane) =
          ({(a.nodeTriangle marked).triangle.points 0,
            (a.nodeTriangle marked).triangle.points 2} : Set NVBPlane) := by
      by_cases heq : marked = uniform
      · subst uniform
        rfl
      · exact sameGeneration_incident_refinement_pair_eq
          (fullGeneration a marked.path.length)
          (fullGeneration_isConforming a marked.path.length)
          marked uniform hmarkedUniform huniform heq
          (fullGeneration_leaf_path_length a marked.path.length uniform huniform)
          hincident
    have hmid : (a.nodeTriangle marked).edgeMidpoint =
        (a.nodeTriangle uniform).edgeMidpoint :=
      midpoint_eq_of_refinement_pair_eq_v2
        (a.nodeTriangle marked) (a.nodeTriangle uniform) hpair.symm
    exact False.elim (marked_midpoint_not_other_leaf_vertex
      M hM marked leaf hmarked hleaf (hmid ▸ hvertex))

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
