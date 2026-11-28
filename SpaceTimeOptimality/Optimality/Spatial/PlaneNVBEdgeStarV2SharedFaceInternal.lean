module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildSupport

/-!
# A whole-edge incident neighbor shares a full physical face
-/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

private theorem vertex_mem_of_mem_convexHull_subset_vertex_range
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

/-- If another distinct leaf of a conforming V2 mesh contains the whole
marked refinement edge, the two leaves share exactly two physical vertices.
This is the full-edge case required before testing matching labels. -/
theorem incident_common_vertices_ncard_eq_two
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (hM : M.IsConforming)
    (node other : PlaneNVBNode r)
    (hnode : node ∈ M.leafNodes) (hother : other ∈ M.leafNodes)
    (hne : node ≠ other)
    (hincident :
      segment ℝ ((a.nodeTriangle node).triangle.points 0)
          ((a.nodeTriangle node).triangle.points 2) ⊆
        (a.nodeTriangle other).triangle.closedInterior) :
    (Set.range (a.nodeTriangle node).triangle.points ∩
      Set.range (a.nodeTriangle other).triangle.points).ncard = 2 := by
  let t := a.nodeTriangle node
  let u := a.nodeTriangle other
  let E : Set NVBPlane := Set.range t.triangle.points ∩ Set.range u.triangle.points
  have hdistinct : t.triangle.closedInterior ≠ u.triangle.closedInterior :=
    (hM node hnode other hother hne).1
  have hproper : E ⊂ Set.range t.triangle.points := by
    apply Set.ssubset_iff_subset_ne.mpr
    constructor
    · exact Set.inter_subset_left
    · intro heq
      have hsub : Set.range t.triangle.points ⊆ Set.range u.triangle.points := by
        rw [← heq]
        exact Set.inter_subset_right
      have hrange : Set.range t.triangle.points = Set.range u.triangle.points :=
        t.triangle.independent.injective.range_eq_range_iff_subset.mpr hsub
      apply hdistinct
      rw [← Affine.Simplex.convexHull_eq_closedInterior,
        ← Affine.Simplex.convexHull_eq_closedInterior, hrange]
  have hcard : (Set.range t.triangle.points).ncard = 3 := by
    rw [Set.ncard_range_of_injective t.triangle.independent.injective]
    norm_num
  have hlt : E.ncard < 3 := by
    simpa only [hcard] using Set.ncard_lt_ncard hproper
  have hedge : segment ℝ (t.triangle.points 0) (t.triangle.points 2) ⊆
      convexHull ℝ E := by
    exact refinementEdge_subset_commonFace_of_incident
      M hM node other hnode hother hne hincident
  have hp0 : t.triangle.points 0 ∈ convexHull ℝ E :=
    hedge (left_mem_segment ℝ _ _)
  have hp2 : t.triangle.points 2 ∈ convexHull ℝ E :=
    hedge (right_mem_segment ℝ _ _)
  have hp02 : t.triangle.points 0 ≠ t.triangle.points 2 := by
    intro h
    exact (show (0 : Fin 3) ≠ 2 by decide)
      (t.triangle.independent.injective h)
  interval_cases hE : E.ncard
  · have hempty : E = ∅ := (Set.ncard_eq_zero (by toFinite_tac)).mp hE
    simp [hempty] at hp0
  · obtain ⟨v, hsingle⟩ := Set.ncard_eq_one.mp hE
    have h0 : t.triangle.points 0 = v := by
      simpa [hsingle] using hp0
    have h2 : t.triangle.points 2 = v := by
      simpa [hsingle] using hp2
    exact (hp02 (h0.trans h2.symm)).elim
  · rfl

/-- An incident conforming neighbor shares precisely the marked physical
refinement-edge vertices, not merely some two-vertex face. -/
theorem incident_common_vertices_eq_refinement_pair
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (hM : M.IsConforming)
    (node other : PlaneNVBNode r)
    (hnode : node ∈ M.leafNodes) (hother : other ∈ M.leafNodes)
    (hne : node ≠ other)
    (hincident :
      segment ℝ ((a.nodeTriangle node).triangle.points 0)
          ((a.nodeTriangle node).triangle.points 2) ⊆
        (a.nodeTriangle other).triangle.closedInterior) :
    (Set.range (a.nodeTriangle node).triangle.points ∩
      Set.range (a.nodeTriangle other).triangle.points) =
        ({(a.nodeTriangle node).triangle.points 0,
          (a.nodeTriangle node).triangle.points 2} : Set NVBPlane) := by
  let t := a.nodeTriangle node
  let u := a.nodeTriangle other
  let E : Set NVBPlane := Set.range t.triangle.points ∩ Set.range u.triangle.points
  have hcard : E.ncard = 2 :=
    incident_common_vertices_ncard_eq_two M hM node other
      hnode hother hne hincident
  have hedge : segment ℝ (t.triangle.points 0) (t.triangle.points 2) ⊆
      convexHull ℝ E :=
    refinementEdge_subset_commonFace_of_incident
      M hM node other hnode hother hne hincident
  have hp0 : t.triangle.points 0 ∈ E :=
    vertex_mem_of_mem_convexHull_subset_vertex_range t E
      Set.inter_subset_left 0 (hedge (left_mem_segment ℝ _ _))
  have hp2 : t.triangle.points 2 ∈ E :=
    vertex_mem_of_mem_convexHull_subset_vertex_range t E
      Set.inter_subset_left 2 (hedge (right_mem_segment ℝ _ _))
  have hp02 : t.triangle.points 0 ≠ t.triangle.points 2 := by
    intro h
    exact (show (0 : Fin 3) ≠ 2 by decide)
      (t.triangle.independent.injective h)
  have hpair : ({t.triangle.points 0, t.triangle.points 2} : Set NVBPlane) ⊆ E := by
    intro x hx
    rcases hx with rfl | rfl
    · exact hp0
    · exact hp2
  have hpairCard :
      ({t.triangle.points 0, t.triangle.points 2} : Set NVBPlane).ncard = 2 := by
    simp [hp02]
  exact (Set.eq_of_subset_of_ncard_le hpair
    (by rw [hcard, hpairCard]) (by toFinite_tac)).symm

/-- The midpoint inserted by bisecting the marked edge is not an existing
vertex of a distinct incident conforming leaf. This is the source's local
necessity obstruction to leaving that neighbor unsplit. -/
theorem incident_midpoint_not_neighbor_vertex
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (hM : M.IsConforming)
    (node other : PlaneNVBNode r)
    (hnode : node ∈ M.leafNodes) (hother : other ∈ M.leafNodes)
    (hne : node ≠ other)
    (hincident :
      segment ℝ ((a.nodeTriangle node).triangle.points 0)
          ((a.nodeTriangle node).triangle.points 2) ⊆
        (a.nodeTriangle other).triangle.closedInterior) :
    (a.nodeTriangle node).edgeMidpoint ∉
      Set.range (a.nodeTriangle other).triangle.points := by
  let t := a.nodeTriangle node
  let u := a.nodeTriangle other
  let E : Set NVBPlane := Set.range t.triangle.points ∩ Set.range u.triangle.points
  have hpair : E = {t.triangle.points 0, t.triangle.points 2} :=
    incident_common_vertices_eq_refinement_pair M hM node other
      hnode hother hne hincident
  have hedge : segment ℝ (t.triangle.points 0) (t.triangle.points 2) ⊆
      convexHull ℝ E :=
    refinementEdge_subset_commonFace_of_incident
      M hM node other hnode hother hne hincident
  have hmidHull : t.edgeMidpoint ∈ convexHull ℝ E := by
    apply hedge
    rw [t.edgeMidpoint_eq_midpoint]
    exact midpoint_mem_segment _ _
  intro hmidVertex
  obtain ⟨j, hj⟩ := hmidVertex
  have hjHull : u.triangle.points j ∈ convexHull ℝ E := by
    rw [hj]
    exact hmidHull
  have hjE : u.triangle.points j ∈ E :=
    vertex_mem_of_mem_convexHull_subset_vertex_range u E
      Set.inter_subset_right j hjHull
  rw [hpair] at hjE
  rcases hjE with hj0 | hj2
  · exact t.midpoint_ne_left (hj0.symm.trans hj)
  · exact t.midpoint_ne_right (hj2.symm.trans hj)

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
