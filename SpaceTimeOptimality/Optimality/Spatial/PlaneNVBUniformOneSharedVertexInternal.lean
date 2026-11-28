module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformOneCrossRootInternal

/-!
# First-generation cross-root intersections at one shared vertex

An initial common face containing just one vertex gives either that vertex or
the empty set after first-child selection. No new mesh compatibility premise
is required.
-/

public section

open Set Affine

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

private theorem parent_zero_not_mem_right (t : TwoDimNVBTriangle) :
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

private theorem parent_two_not_mem_left (t : TwoDimNVBTriangle) :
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

/-- A parent vertex belongs to a first child exactly when it is one of that
child's actual physical vertices. -/
theorem parent_vertex_mem_selectedChild_iff_vertex (t : TwoDimNVBTriangle)
    (side : Bool) (i : Fin 3) :
    t.triangle.points i ∈ (t.selectedChild side).triangle.closedInterior ↔
      t.triangle.points i ∈ Set.range (t.selectedChild side).triangle.points := by
  constructor
  · intro h
    cases side
    · fin_cases i
      · exact ⟨0, by simp [selectedChild]⟩
      · exact ⟨2, by simp [selectedChild]⟩
      · exact (t.parent_two_not_mem_left (by simpa [selectedChild] using h)).elim
    · fin_cases i
      · exact (t.parent_zero_not_mem_right (by simpa [selectedChild] using h)).elim
      · exact ⟨2, by simp [selectedChild]⟩
      · exact ⟨0, by simp [selectedChild]⟩
  · rintro ⟨j, hj⟩
    rw [← hj]
    exact (t.selectedChild side).triangle.point_mem_closedInterior j

end TwoDimNVBTriangle

namespace PlaneNVBInitial

/-- Every first-child pairing of distinct roots sharing just one initial
physical vertex satisfies the complete face-to-face predicate. -/
theorem crossRoot_children_conforming_of_one_common_vertex
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitial Ω r)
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
      a.crossRoot_child_inter_subset_initial_face i j hij side otherSide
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
          ((a.val i).parent_vertex_mem_selectedChild_iff_vertex side p).mp hTp
      have hvU : v ∈ Set.range U.points := by
        simpa only [hq] using
          ((a.val j).parent_vertex_mem_selectedChild_iff_vertex otherSide q).mp hUq
      exact subset_convexHull ℝ _ ⟨hvT, hvU⟩
    · intro x hx
      constructor
      · have h := convexHull_mono (Set.inter_subset_left :
          Set.range T.points ∩ Set.range U.points ⊆ Set.range T.points) hx
        simpa only [Affine.Simplex.convexHull_eq_closedInterior] using h
      · have h := convexHull_mono (Set.inter_subset_right :
          Set.range T.points ∩ Set.range U.points ⊆ Set.range U.points) hx
        simpa only [Affine.Simplex.convexHull_eq_closedInterior] using h
  constructor
  · intro heq
    have hTsub : T.closedInterior ⊆ ({v} : Set NVBPlane) := by
      intro x hx
      exact hsubset ⟨hx, heq ▸ hx⟩
    have hp0 : T.points 0 = v := Set.mem_singleton_iff.mp
      (hTsub (T.point_mem_closedInterior 0))
    have hp1 : T.points 1 = v := Set.mem_singleton_iff.mp
      (hTsub (T.point_mem_closedInterior 1))
    exact (show (0 : Fin 3) ≠ 1 by decide)
      (T.independent.injective (hp0.trans hp1.symm))
  · exact hface

end PlaneNVBInitial
end SpaceTimeOptimality.Optimality
