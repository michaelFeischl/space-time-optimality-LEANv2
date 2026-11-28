module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformOneV2ConformityInternal
public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildEdgeTracesInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInitialV2GeometryInternal

/-!
# First planar V2 generation: physical cross-root incidence
-/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality

namespace TwoDimNVBTriangle

/-- The two halves of a nondegenerate refinement edge share only the
midpoint. -/
private theorem refinement_halves_inter_eq_midpoint
    (a c : NVBPlane) (hac : a ≠ c) :
    segment ℝ a (midpoint ℝ a c) ∩
        segment ℝ (midpoint ℝ a c) c =
      {midpoint ℝ a c} := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨hxleft, hxright⟩ := hx
    rw [segment_eq_image'] at hxleft hxright
    obtain ⟨s, hs, hsx⟩ := hxleft
    obtain ⟨t, ht, htx⟩ := hxright
    have hm : midpoint ℝ a c = a + (1 / 2 : ℝ) • (c - a) := by
      rw [midpoint_eq_smul_add]
      norm_num [invOf_eq_inv]
      module
    have hleft : x = a + (s / 2) • (c - a) := by
      rw [← hsx, hm]
      simp only [smul_add, smul_sub, smul_smul]
      norm_num
      module
    have hright : x = a + ((1 + t) / 2) • (c - a) := by
      rw [← htx, hm]
      simp only [smul_add, smul_sub, smul_smul]
      norm_num
      module
    have heq : s / 2 = (1 + t) / 2 := by
      apply smul_left_injective ℝ (sub_ne_zero.mpr hac.symm)
      exact add_left_cancel (hleft.symm.trans hright)
    have hsone : s = 1 := by linarith [hs.2, ht.1]
    rw [← hsx, hsone]
    change a + (1 : ℝ) • (midpoint ℝ a c - a) = midpoint ℝ a c
    module
  · intro x hx
    have h : x = midpoint ℝ a c := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩

/-- A two-vertex subset of a tagged triangle's actual vertex range is one
of its three physical edges. -/
private theorem two_vertices_are_parent_edge (t : TwoDimNVBTriangle)
    (E : Set NVBPlane) (hsub : E ⊆ Set.range t.triangle.points)
    (hcard : E.ncard = 2) :
    E = {t.triangle.points 0, t.triangle.points 1} ∨
      E = {t.triangle.points 0, t.triangle.points 2} ∨
      E = {t.triangle.points 1, t.triangle.points 2} := by
  obtain ⟨x, y, hxy, hE⟩ := Set.ncard_eq_two.mp hcard
  rw [hE] at hsub ⊢
  obtain ⟨i, hi⟩ := hsub (by simp : x ∈ ({x, y} : Set NVBPlane))
  obtain ⟨j, hj⟩ := hsub (by simp : y ∈ ({x, y} : Set NVBPlane))
  subst x
  subst y
  fin_cases i <;> fin_cases j <;>
    simp_all [Set.pair_comm]
  all_goals exact Or.inl (Set.pair_comm _ _)

private theorem selectedChild_cell_subset_parent (t : TwoDimNVBTriangle)
    (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ⊆
      t.triangle.closedInterior := by
  cases side
  · simpa [selectedChild] using t.leftChild_cell_subset
  · simpa [selectedChild] using t.rightChild_cell_subset

private theorem selectedChild_cell_interior_nonempty (t : TwoDimNVBTriangle)
    (side : Bool) :
    (interior (t.selectedChild side).triangle.closedInterior).Nonempty := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    ((t.selectedChild side).triangle.affineSpan_eq_top (by simp [NVBPlane]))

/-- The two first children meet exactly in the convex hull of their actual
common physical vertices. -/
theorem first_children_inter_eq_common_vertices_v2 (t : TwoDimNVBTriangle) :
    t.leftChild.triangle.closedInterior ∩ t.rightChild.triangle.closedInterior =
      convexHull ℝ
        (Set.range t.leftChild.triangle.points ∩
          Set.range t.rightChild.triangle.points) := by
  rw [t.children_closedInterior_inter_eq_shared_segment]
  have hvertex : Set.range t.leftChild.triangle.points ∩
        Set.range t.rightChild.triangle.points =
      {t.edgeMidpoint, t.triangle.points 1} := by
    ext x
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
      fin_cases i
      · fin_cases j <;> simp_all
      · simp
      · simp
    · intro hx
      rcases hx with rfl | rfl
      · exact ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩
      · exact ⟨⟨2, by simp⟩, ⟨2, by simp⟩⟩
  rw [hvertex]
  exact (convexHull_pair t.edgeMidpoint (t.triangle.points 1)).symm

/-- The two first children of any tagged planar triangle are physically
distinct, without a V1 forest hypothesis. -/
theorem first_children_closedInterior_ne_v2 (t : TwoDimNVBTriangle) :
    t.leftChild.triangle.closedInterior ≠
      t.rightChild.triangle.closedInterior := by
  intro heq
  have hvertex : t.triangle.points 0 ∈
      t.leftChild.triangle.closedInterior := by
    simpa only [leftChild_points_zero] using
      t.leftChild.triangle.point_mem_closedInterior 0
  have hseg : t.triangle.points 0 ∈
      segment ℝ t.edgeMidpoint (t.triangle.points 1) := by
    rw [← t.children_closedInterior_inter_eq_shared_segment]
    exact ⟨hvertex, heq ▸ hvertex⟩
  have hspan : t.triangle.points 0 ∈
      affineSpan ℝ {t.edgeMidpoint, t.triangle.points 1} := by
    rw [segment_eq_image] at hseg
    obtain ⟨s, _, hs⟩ := hseg
    rw [← hs]
    simpa only [AffineMap.lineMap_apply_module] using
      (AffineMap.lineMap_mem_affineSpan_pair (s : ℝ)
        t.edgeMidpoint (t.triangle.points 1))
  have himg : t.leftChild.triangle.points '' ({1, 2} : Set (Fin 3)) =
      {t.edgeMidpoint, t.triangle.points 1} := by
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, (rfl | rfl), rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨1, by simp, by simp⟩
      · exact ⟨2, by simp, by simp⟩
  rw [← himg, ← leftChild_points_zero] at hspan
  exact (show (0 : Fin 3) ∉ ({1, 2} : Set (Fin 3)) by decide)
    ((t.leftChild.triangle.independent.mem_affineSpan_iff 0 {1, 2}).mp hspan)

theorem first_children_are_conforming_v2 (t : TwoDimNVBTriangle) :
    t.leftChild.triangle.closedInterior ≠
        t.rightChild.triangle.closedInterior ∧
      t.leftChild.triangle.closedInterior ∩
          t.rightChild.triangle.closedInterior =
        convexHull ℝ
          (Set.range t.leftChild.triangle.points ∩
            Set.range t.rightChild.triangle.points) :=
  ⟨t.first_children_closedInterior_ne_v2,
    t.first_children_inter_eq_common_vertices_v2⟩

private theorem parent_zero_not_mem_right_v2 (t : TwoDimNVBTriangle) :
    t.triangle.points 0 ∉ t.rightChild.triangle.closedInterior := by
  intro hr
  have hl : t.triangle.points 0 ∈ t.leftChild.triangle.closedInterior := by
    simpa only [leftChild_points_zero] using
      t.leftChild.triangle.point_mem_closedInterior 0
  have hseg : t.triangle.points 0 ∈
      segment ℝ t.edgeMidpoint (t.triangle.points 1) := by
    rw [← t.children_closedInterior_inter_eq_shared_segment]
    exact ⟨hl, hr⟩
  have hspan : t.triangle.points 0 ∈
      affineSpan ℝ {t.edgeMidpoint, t.triangle.points 1} := by
    rw [segment_eq_image] at hseg
    obtain ⟨s, _, hs⟩ := hseg
    rw [← hs]
    simpa only [AffineMap.lineMap_apply_module] using
      (AffineMap.lineMap_mem_affineSpan_pair (s : ℝ)
        t.edgeMidpoint (t.triangle.points 1))
  have himg : t.leftChild.triangle.points '' ({1, 2} : Set (Fin 3)) =
      {t.edgeMidpoint, t.triangle.points 1} := by
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, (rfl | rfl), rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨1, by simp, by simp⟩
      · exact ⟨2, by simp, by simp⟩
  rw [← himg, ← leftChild_points_zero] at hspan
  exact (show (0 : Fin 3) ∉ ({1, 2} : Set (Fin 3)) by decide)
    ((t.leftChild.triangle.independent.mem_affineSpan_iff 0 {1, 2}).mp hspan)

private theorem parent_two_not_mem_left_v2 (t : TwoDimNVBTriangle) :
    t.triangle.points 2 ∉ t.leftChild.triangle.closedInterior := by
  intro hl
  have hr : t.triangle.points 2 ∈ t.rightChild.triangle.closedInterior := by
    simpa only [rightChild_points_zero] using
      t.rightChild.triangle.point_mem_closedInterior 0
  have hseg : t.triangle.points 2 ∈
      segment ℝ t.edgeMidpoint (t.triangle.points 1) := by
    rw [← t.children_closedInterior_inter_eq_shared_segment]
    exact ⟨hl, hr⟩
  have hspan : t.triangle.points 2 ∈
      affineSpan ℝ {t.edgeMidpoint, t.triangle.points 1} := by
    rw [segment_eq_image] at hseg
    obtain ⟨s, _, hs⟩ := hseg
    rw [← hs]
    simpa only [AffineMap.lineMap_apply_module] using
      (AffineMap.lineMap_mem_affineSpan_pair (s : ℝ)
        t.edgeMidpoint (t.triangle.points 1))
  have himg : t.rightChild.triangle.points '' ({1, 2} : Set (Fin 3)) =
      {t.edgeMidpoint, t.triangle.points 1} := by
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, (rfl | rfl), rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨1, by simp, by simp⟩
      · exact ⟨2, by simp, by simp⟩
  rw [← himg, ← rightChild_points_zero] at hspan
  exact (show (0 : Fin 3) ∉ ({1, 2} : Set (Fin 3)) by decide)
    ((t.rightChild.triangle.independent.mem_affineSpan_iff 0 {1, 2}).mp hspan)

/-- A parent vertex belongs to a selected first child precisely when it is
one of that child's actual vertices. -/
theorem parent_vertex_mem_selectedChild_iff_vertex_v2 (t : TwoDimNVBTriangle)
    (side : Bool) (i : Fin 3) :
    t.triangle.points i ∈ (t.selectedChild side).triangle.closedInterior ↔
      t.triangle.points i ∈ Set.range (t.selectedChild side).triangle.points := by
  constructor
  · intro h
    cases side
    · fin_cases i
      · exact ⟨0, by simp [selectedChild]⟩
      · exact ⟨2, by simp [selectedChild]⟩
      · exact (t.parent_two_not_mem_left_v2 (by simpa [selectedChild] using h)).elim
    · fin_cases i
      · exact (t.parent_zero_not_mem_right_v2 (by simpa [selectedChild] using h)).elim
      · exact ⟨2, by simp [selectedChild]⟩
      · exact ⟨0, by simp [selectedChild]⟩
  · rintro ⟨j, hj⟩
    rw [← hj]
    exact (t.selectedChild side).triangle.point_mem_closedInterior j

/-- The selected child's exact trace on the parent's refinement edge. -/
theorem selectedChild_inter_refinement_edge (t : TwoDimNVBTriangle)
    (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ∩
        segment ℝ (t.triangle.points 0) (t.triangle.points 2) =
      if side then segment ℝ t.edgeMidpoint (t.triangle.points 2)
      else segment ℝ (t.triangle.points 0) t.edgeMidpoint := by
  cases side
  · simpa [selectedChild] using t.leftChild_inter_refinement_edge
  · simpa [selectedChild] using t.rightChild_inter_refinement_edge

/-- The selected child's trace on the first nonrefinement parent side. -/
theorem selectedChild_inter_first_parent_side (t : TwoDimNVBTriangle)
    (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ∩
        segment ℝ (t.triangle.points 0) (t.triangle.points 1) =
      if side then {t.triangle.points 1}
      else segment ℝ (t.triangle.points 0) (t.triangle.points 1) := by
  cases side
  · simpa [selectedChild] using t.leftChild_inter_first_parent_side
  · simpa [selectedChild] using t.rightChild_inter_first_parent_side

/-- The selected child's trace on the second nonrefinement parent side. -/
theorem selectedChild_inter_second_parent_side (t : TwoDimNVBTriangle)
    (side : Bool) :
    (t.selectedChild side).triangle.closedInterior ∩
        segment ℝ (t.triangle.points 1) (t.triangle.points 2) =
      if side then segment ℝ (t.triangle.points 1) (t.triangle.points 2)
      else {t.triangle.points 1} := by
  cases side
  · simpa [selectedChild] using t.leftChild_inter_second_parent_side
  · simpa [selectedChild] using t.rightChild_inter_second_parent_side

/-- The actual selected-child vertices on the first nonrefinement side. -/
theorem selectedChild_vertices_on_first_parent_side (t : TwoDimNVBTriangle)
    (side : Bool) :
    Set.range (t.selectedChild side).triangle.points ∩
        segment ℝ (t.triangle.points 0) (t.triangle.points 1) =
      if side then {t.triangle.points 1}
      else {t.triangle.points 0, t.triangle.points 1} := by
  cases side
  · simpa [selectedChild] using t.leftChild_vertices_on_first_side
  · simpa [selectedChild] using t.rightChild_vertices_on_first_side

/-- The actual selected-child vertices on the second nonrefinement side. -/
theorem selectedChild_vertices_on_second_parent_side (t : TwoDimNVBTriangle)
    (side : Bool) :
    Set.range (t.selectedChild side).triangle.points ∩
        segment ℝ (t.triangle.points 1) (t.triangle.points 2) =
      if side then {t.triangle.points 1, t.triangle.points 2}
      else {t.triangle.points 1} := by
  cases side
  · simpa [selectedChild] using t.leftChild_vertices_on_second_side
  · simpa [selectedChild] using t.rightChild_vertices_on_second_side

end TwoDimNVBTriangle

namespace PlaneNVBInitialV2

/-- Children from distinct corrected V2 roots have distinct physical
closed cells. -/
theorem uniformOne_crossRoot_children_closedInterior_ne
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (i j : Fin r) (hij : i ≠ j) (side otherSide : Bool) :
    ((a.val i).selectedChild side).triangle.closedInterior ≠
      ((a.val j).selectedChild otherSide).triangle.closedInterior := by
  intro heq
  have hnonempty := (a.val i).selectedChild_cell_interior_nonempty side
  obtain ⟨x, hx⟩ := hnonempty
  have hleft : x ∈ interior (a.val i).triangle.closedInterior :=
    interior_mono ((a.val i).selectedChild_cell_subset_parent side) hx
  have hright : x ∈ interior (a.val j).triangle.closedInterior :=
    interior_mono ((a.val j).selectedChild_cell_subset_parent otherSide)
      (by rw [← heq]; exact hx)
  exact (Set.disjoint_left.mp (a.root_cell_interiors_disjoint hij)) hleft hright

/-- First children of roots with one common physical vertex meet only in
that vertex, with the exact common-child-vertex face. -/
theorem uniformOne_children_conforming_of_one_common_vertex
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (i j : Fin r) (hij : i ≠ j) (v : NVBPlane)
    (hvertices : Set.range (a.val i).triangle.points ∩
      Set.range (a.val j).triangle.points = {v})
    (side otherSide : Bool) :
    ((a.val i).selectedChild side).triangle.closedInterior ≠
        ((a.val j).selectedChild otherSide).triangle.closedInterior ∧
      ((a.val i).selectedChild side).triangle.closedInterior ∩
          ((a.val j).selectedChild otherSide).triangle.closedInterior =
        convexHull ℝ
          (Set.range ((a.val i).selectedChild side).triangle.points ∩
            Set.range ((a.val j).selectedChild otherSide).triangle.points) := by
  let T := ((a.val i).selectedChild side).triangle
  let U := ((a.val j).selectedChild otherSide).triangle
  have hsubset : T.closedInterior ∩ U.closedInterior ⊆ {v} := by
    simpa only [hvertices, convexHull_singleton] using
      a.uniformOne_child_inter_subset_initial_face i j hij side otherSide
  have hvroots : v ∈ Set.range (a.val i).triangle.points ∩
      Set.range (a.val j).triangle.points := by
    rw [hvertices]
    simp
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hvroots
  have hface : T.closedInterior ∩ U.closedInterior =
      convexHull ℝ (Set.range T.points ∩ Set.range U.points) := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxv : x = v := Set.mem_singleton_iff.mp (hsubset hx)
      subst x
      have hTp : (a.val i).triangle.points p ∈ T.closedInterior := by
        simpa only [hp] using hx.1
      have hUq : (a.val j).triangle.points q ∈ U.closedInterior := by
        simpa only [hq] using hx.2
      have hvT : v ∈ Set.range T.points := by
        simpa only [hp] using
          ((a.val i).parent_vertex_mem_selectedChild_iff_vertex_v2 side p).mp hTp
      have hvU : v ∈ Set.range U.points := by
        simpa only [hq] using
          ((a.val j).parent_vertex_mem_selectedChild_iff_vertex_v2 otherSide q).mp hUq
      exact subset_convexHull ℝ _ ⟨hvT, hvU⟩
    · intro x hx
      constructor
      · have h := convexHull_mono (Set.inter_subset_left :
          Set.range T.points ∩ Set.range U.points ⊆ Set.range T.points) hx
        simpa only [Affine.Simplex.convexHull_eq_closedInterior] using h
      · have h := convexHull_mono (Set.inter_subset_right :
          Set.range T.points ∩ Set.range U.points ⊆ Set.range U.points) hx
        simpa only [Affine.Simplex.convexHull_eq_closedInterior] using h
  exact ⟨a.uniformOne_crossRoot_children_closedInterior_ne i j hij side otherSide,
    hface⟩

/-- When the full shared root edge is a refinement edge, corrected V2
matching identifies the child intersection with the intersection of the two
actual half-edge traces, with one common physical midpoint. -/
theorem uniformOne_shared_refinement_children_inter_eq_traces
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (i j : Fin r) (hij : i ≠ j)
    (hcard : (Set.range (a.val i).triangle.points ∩
      Set.range (a.val j).triangle.points).ncard = 2)
    (hi : ({(a.val i).triangle.points 0, (a.val i).triangle.points 2} : Set NVBPlane) =
      (Set.range (a.val i).triangle.points ∩
        Set.range (a.val j).triangle.points))
    (side otherSide : Bool) :
    ((a.val i).selectedChild side).triangle.closedInterior ∩
        ((a.val j).selectedChild otherSide).triangle.closedInterior =
      (if side then segment ℝ (a.val i).edgeMidpoint ((a.val i).triangle.points 2)
        else segment ℝ ((a.val i).triangle.points 0) (a.val i).edgeMidpoint) ∩
      (if otherSide then segment ℝ (a.val i).edgeMidpoint ((a.val j).triangle.points 2)
        else segment ℝ ((a.val j).triangle.points 0) (a.val i).edgeMidpoint) := by
  let E := segment ℝ ((a.val i).triangle.points 0) ((a.val i).triangle.points 2)
  have hj := (a.uniformOne_matching_refinement_edge i j hij hcard).mp hi
  have hsegment :
      segment ℝ ((a.val j).triangle.points 0) ((a.val j).triangle.points 2) = E := by
    calc
      segment ℝ ((a.val j).triangle.points 0) ((a.val j).triangle.points 2) =
          convexHull ℝ ({(a.val j).triangle.points 0,
            (a.val j).triangle.points 2} : Set NVBPlane) :=
        (convexHull_pair _ _).symm
      _ = convexHull ℝ (Set.range (a.val i).triangle.points ∩
            Set.range (a.val j).triangle.points) := by rw [hj]
      _ = E := by rw [← hi, convexHull_pair]
  have hface :
      ((a.val i).selectedChild side).triangle.closedInterior ∩
          ((a.val j).selectedChild otherSide).triangle.closedInterior ⊆ E := by
    have h := a.uniformOne_child_inter_subset_initial_face i j hij side otherSide
    simpa only [← hi, convexHull_pair] using h
  have htrace :
      ((a.val i).selectedChild side).triangle.closedInterior ∩
          ((a.val j).selectedChild otherSide).triangle.closedInterior =
        (((a.val i).selectedChild side).triangle.closedInterior ∩ E) ∩
          (((a.val j).selectedChild otherSide).triangle.closedInterior ∩ E) := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨hx.1, hface hx⟩, ⟨hx.2, hface hx⟩⟩
    · intro hx
      exact ⟨hx.1.1, hx.2.1⟩
  rw [htrace]
  have hleft := (a.val i).selectedChild_inter_refinement_edge side
  have hright := (a.val j).selectedChild_inter_refinement_edge otherSide
  change (((a.val i).selectedChild side).triangle.closedInterior ∩ E) ∩
    (((a.val j).selectedChild otherSide).triangle.closedInterior ∩ E) = _
  rw [hleft, ← hsegment, hright,
    a.uniformOne_shared_refinement_midpoint_eq i j hij hcard hi]

/-- The matched refinement midpoint is an actual vertex of both selected
children, independently of either tie or orientation choice. -/
theorem uniformOne_shared_refinement_midpoint_common_child_vertex
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (i j : Fin r) (hij : i ≠ j)
    (hcard : (Set.range (a.val i).triangle.points ∩
      Set.range (a.val j).triangle.points).ncard = 2)
    (hi : ({(a.val i).triangle.points 0, (a.val i).triangle.points 2} : Set NVBPlane) =
      (Set.range (a.val i).triangle.points ∩
        Set.range (a.val j).triangle.points))
    (side otherSide : Bool) :
    (a.val i).edgeMidpoint ∈
      Set.range ((a.val i).selectedChild side).triangle.points ∩
        Set.range ((a.val j).selectedChild otherSide).triangle.points := by
  have hmid := a.uniformOne_shared_refinement_midpoint_eq i j hij hcard hi
  constructor
  · refine ⟨1, ?_⟩
    cases side <;> simp [TwoDimNVBTriangle.selectedChild]
  · refine ⟨1, ?_⟩
    rw [hmid]
    cases otherSide <;> simp [TwoDimNVBTriangle.selectedChild]

/-- The shared refinement-edge case with the same endpoint orientation on
the two roots satisfies the exact physical child-face equation. -/
theorem uniformOne_shared_refinement_children_conforming_same_orientation
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (i j : Fin r) (hij : i ≠ j)
    (hcard : (Set.range (a.val i).triangle.points ∩
      Set.range (a.val j).triangle.points).ncard = 2)
    (hi : ({(a.val i).triangle.points 0, (a.val i).triangle.points 2} : Set NVBPlane) =
      (Set.range (a.val i).triangle.points ∩
        Set.range (a.val j).triangle.points))
    (h0 : (a.val i).triangle.points 0 = (a.val j).triangle.points 0)
    (h2 : (a.val i).triangle.points 2 = (a.val j).triangle.points 2)
    (side otherSide : Bool) :
    ((a.val i).selectedChild side).triangle.closedInterior ≠
        ((a.val j).selectedChild otherSide).triangle.closedInterior ∧
      ((a.val i).selectedChild side).triangle.closedInterior ∩
          ((a.val j).selectedChild otherSide).triangle.closedInterior =
        convexHull ℝ
          (Set.range ((a.val i).selectedChild side).triangle.points ∩
            Set.range ((a.val j).selectedChild otherSide).triangle.points) := by
  let T := ((a.val i).selectedChild side).triangle
  let U := ((a.val j).selectedChild otherSide).triangle
  let S := Set.range T.points ∩ Set.range U.points
  have hback : convexHull ℝ S ⊆ T.closedInterior ∩ U.closedInterior := by
    intro x hx
    constructor
    · have h := convexHull_mono (Set.inter_subset_left : S ⊆ Set.range T.points) hx
      simpa only [Affine.Simplex.convexHull_eq_closedInterior] using h
    · have h := convexHull_mono (Set.inter_subset_right : S ⊆ Set.range U.points) hx
      simpa only [Affine.Simplex.convexHull_eq_closedInterior] using h
  have hmcommon : (a.val i).edgeMidpoint ∈ S :=
    a.uniformOne_shared_refinement_midpoint_common_child_vertex
      i j hij hcard hi side otherSide
  have hmHull : (a.val i).edgeMidpoint ∈ convexHull ℝ S :=
    subset_convexHull ℝ S hmcommon
  have hne : (a.val i).triangle.points 0 ≠ (a.val i).triangle.points 2 := by
    intro h
    exact (show (0 : Fin 3) ≠ 2 by decide)
      ((a.val i).triangle.independent.injective h)
  have hhalf :
      segment ℝ ((a.val i).triangle.points 0) (a.val i).edgeMidpoint ∩
          segment ℝ (a.val i).edgeMidpoint ((a.val i).triangle.points 2) =
        {(a.val i).edgeMidpoint} := by
    rw [TwoDimNVBTriangle.edgeMidpoint_eq_midpoint]
    exact TwoDimNVBTriangle.refinement_halves_inter_eq_midpoint _ _ hne
  have htrace := a.uniformOne_shared_refinement_children_inter_eq_traces
    i j hij hcard hi side otherSide
  constructor
  · exact a.uniformOne_crossRoot_children_closedInterior_ne i j hij side otherSide
  · apply Set.Subset.antisymm ?_ hback
    intro x hx
    rw [htrace] at hx
    cases side <;> cases otherSide
    · have ha : (a.val i).triangle.points 0 ∈ S := by
        constructor
        · exact ⟨0, by simp [T, TwoDimNVBTriangle.selectedChild]⟩
        · exact ⟨0, by simpa [U, TwoDimNVBTriangle.selectedChild] using h0.symm⟩
      have haHull : (a.val i).triangle.points 0 ∈ convexHull ℝ S :=
        subset_convexHull ℝ S ha
      simp only [Bool.false_eq_true, ite_false, ← h0, Set.inter_self] at hx
      exact (convex_convexHull ℝ S).segment_subset haHull hmHull hx
    · simp only [Bool.false_eq_true, ite_false, ite_true, ← h2] at hx
      rw [hhalf] at hx
      simpa only [Set.mem_singleton_iff] using hx ▸ hmHull
    · simp only [ite_true, Bool.false_eq_true, ite_false, ← h0] at hx
      rw [Set.inter_comm, hhalf] at hx
      simpa only [Set.mem_singleton_iff] using hx ▸ hmHull
    · have hc : (a.val i).triangle.points 2 ∈ S := by
        constructor
        · exact ⟨0, by simp [T, TwoDimNVBTriangle.selectedChild]⟩
        · exact ⟨0, by simpa [U, TwoDimNVBTriangle.selectedChild] using h2.symm⟩
      have hcHull : (a.val i).triangle.points 2 ∈ convexHull ℝ S :=
        subset_convexHull ℝ S hc
      simp only [ite_true, ← h2, Set.inter_self] at hx
      exact (convex_convexHull ℝ S).segment_subset hmHull hcHull hx

/-- The shared refinement-edge case with opposite endpoint orientations on
the two roots also satisfies the exact physical child-face equation. -/
theorem uniformOne_shared_refinement_children_conforming_reverse_orientation
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (i j : Fin r) (hij : i ≠ j)
    (hcard : (Set.range (a.val i).triangle.points ∩
      Set.range (a.val j).triangle.points).ncard = 2)
    (hi : ({(a.val i).triangle.points 0, (a.val i).triangle.points 2} : Set NVBPlane) =
      (Set.range (a.val i).triangle.points ∩
        Set.range (a.val j).triangle.points))
    (h02 : (a.val i).triangle.points 0 = (a.val j).triangle.points 2)
    (h20 : (a.val i).triangle.points 2 = (a.val j).triangle.points 0)
    (side otherSide : Bool) :
    ((a.val i).selectedChild side).triangle.closedInterior ≠
        ((a.val j).selectedChild otherSide).triangle.closedInterior ∧
      ((a.val i).selectedChild side).triangle.closedInterior ∩
          ((a.val j).selectedChild otherSide).triangle.closedInterior =
        convexHull ℝ
          (Set.range ((a.val i).selectedChild side).triangle.points ∩
            Set.range ((a.val j).selectedChild otherSide).triangle.points) := by
  let T := ((a.val i).selectedChild side).triangle
  let U := ((a.val j).selectedChild otherSide).triangle
  let S := Set.range T.points ∩ Set.range U.points
  have hback : convexHull ℝ S ⊆ T.closedInterior ∩ U.closedInterior := by
    intro x hx
    constructor
    · have h := convexHull_mono (Set.inter_subset_left : S ⊆ Set.range T.points) hx
      simpa only [Affine.Simplex.convexHull_eq_closedInterior] using h
    · have h := convexHull_mono (Set.inter_subset_right : S ⊆ Set.range U.points) hx
      simpa only [Affine.Simplex.convexHull_eq_closedInterior] using h
  have hmcommon : (a.val i).edgeMidpoint ∈ S :=
    a.uniformOne_shared_refinement_midpoint_common_child_vertex
      i j hij hcard hi side otherSide
  have hmHull : (a.val i).edgeMidpoint ∈ convexHull ℝ S :=
    subset_convexHull ℝ S hmcommon
  have hne : (a.val i).triangle.points 0 ≠ (a.val i).triangle.points 2 := by
    intro h
    exact (show (0 : Fin 3) ≠ 2 by decide)
      ((a.val i).triangle.independent.injective h)
  have hhalf :
      segment ℝ ((a.val i).triangle.points 0) (a.val i).edgeMidpoint ∩
          segment ℝ (a.val i).edgeMidpoint ((a.val i).triangle.points 2) =
        {(a.val i).edgeMidpoint} := by
    rw [TwoDimNVBTriangle.edgeMidpoint_eq_midpoint]
    exact TwoDimNVBTriangle.refinement_halves_inter_eq_midpoint _ _ hne
  have htrace := a.uniformOne_shared_refinement_children_inter_eq_traces
    i j hij hcard hi side otherSide
  constructor
  · exact a.uniformOne_crossRoot_children_closedInterior_ne i j hij side otherSide
  · apply Set.Subset.antisymm ?_ hback
    intro x hx
    rw [htrace] at hx
    cases side <;> cases otherSide
    · simp only [Bool.false_eq_true, ite_false, ← h20] at hx
      rw [segment_symm ℝ ((a.val i).triangle.points 2) (a.val i).edgeMidpoint,
        hhalf] at hx
      simpa only [Set.mem_singleton_iff] using hx ▸ hmHull
    · have ha : (a.val i).triangle.points 0 ∈ S := by
        constructor
        · exact ⟨0, by simp [T, TwoDimNVBTriangle.selectedChild]⟩
        · exact ⟨0, by simpa [U, TwoDimNVBTriangle.selectedChild] using h02.symm⟩
      have haHull : (a.val i).triangle.points 0 ∈ convexHull ℝ S :=
        subset_convexHull ℝ S ha
      simp only [Bool.false_eq_true, ite_false, ite_true, ← h02] at hx
      rw [segment_symm ℝ (a.val i).edgeMidpoint ((a.val i).triangle.points 0),
        Set.inter_self] at hx
      exact (convex_convexHull ℝ S).segment_subset haHull hmHull hx
    · have hc : (a.val i).triangle.points 2 ∈ S := by
        constructor
        · exact ⟨0, by simp [T, TwoDimNVBTriangle.selectedChild]⟩
        · exact ⟨0, by simpa [U, TwoDimNVBTriangle.selectedChild] using h20.symm⟩
      have hcHull : (a.val i).triangle.points 2 ∈ convexHull ℝ S :=
        subset_convexHull ℝ S hc
      simp only [ite_true, Bool.false_eq_true, ite_false, ← h20] at hx
      rw [segment_symm ℝ ((a.val i).triangle.points 2) (a.val i).edgeMidpoint,
        Set.inter_self] at hx
      exact (convex_convexHull ℝ S).segment_subset hmHull hcHull hx
    · simp only [ite_true, ← h02] at hx
      rw [segment_symm ℝ (a.val i).edgeMidpoint ((a.val i).triangle.points 0),
        Set.inter_comm, hhalf] at hx
      simpa only [Set.mem_singleton_iff] using hx ▸ hmHull

/-- All child pairings over a matched shared refinement edge satisfy the
exact V2 physical face-to-face equation, regardless of endpoint order. -/
theorem uniformOne_shared_refinement_children_conforming
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (i j : Fin r) (hij : i ≠ j)
    (hcard : (Set.range (a.val i).triangle.points ∩
      Set.range (a.val j).triangle.points).ncard = 2)
    (hi : ({(a.val i).triangle.points 0, (a.val i).triangle.points 2} : Set NVBPlane) =
      (Set.range (a.val i).triangle.points ∩
        Set.range (a.val j).triangle.points))
    (side otherSide : Bool) :
    ((a.val i).selectedChild side).triangle.closedInterior ≠
        ((a.val j).selectedChild otherSide).triangle.closedInterior ∧
      ((a.val i).selectedChild side).triangle.closedInterior ∩
          ((a.val j).selectedChild otherSide).triangle.closedInterior =
        convexHull ℝ
          (Set.range ((a.val i).selectedChild side).triangle.points ∩
            Set.range ((a.val j).selectedChild otherSide).triangle.points) := by
  have hj := (a.uniformOne_matching_refinement_edge i j hij hcard).mp hi
  have hpair :
      ({(a.val i).triangle.points 0, (a.val i).triangle.points 2} : Set NVBPlane) =
        {(a.val j).triangle.points 0, (a.val j).triangle.points 2} :=
    hi.trans hj.symm
  rcases Set.pair_eq_pair_iff.mp hpair with ⟨h0, h2⟩ | ⟨h02, h20⟩
  · exact a.uniformOne_shared_refinement_children_conforming_same_orientation
      i j hij hcard hi h0 h2 side otherSide
  · exact a.uniformOne_shared_refinement_children_conforming_reverse_orientation
      i j hij hcard hi h02 h20 side otherSide

end PlaneNVBInitialV2
end SpaceTimeOptimality.Optimality
