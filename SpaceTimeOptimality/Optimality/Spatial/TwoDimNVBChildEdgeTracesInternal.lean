module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildIntersection
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.AffineSpace.Basis

/-!
# Generic planar NVB child traces on parent edges

This module proves the exact child vertex lists and closed-cell traces on all
three parent edges. These generic geometry facts feed the V2 cross-root
conformity theorem.
-/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

private noncomputable def edgeBasis (t : TwoDimNVBTriangle) :
    AffineBasis (Fin 3) ℝ NVBPlane :=
  ⟨t.triangle.points, t.triangle.independent,
    t.triangle.affineSpan_eq_top (by simp [NVBPlane])⟩

private theorem edgeBasis_coord_vertex (t : TwoDimNVBTriangle) (i j : Fin 3) :
    t.edgeBasis.coord i (t.triangle.points j) = if i = j then 1 else 0 := by
  change t.edgeBasis.coord i (t.edgeBasis j) = _
  exact t.edgeBasis.coord_apply i j

private theorem edgeBasis_coord_midpoint (t : TwoDimNVBTriangle) (i : Fin 3) :
    t.edgeBasis.coord i t.edgeMidpoint =
      (1 / 2 : ℝ) * (if i = 0 then 1 else 0) +
        (1 / 2 : ℝ) * (if i = 2 then 1 else 0) := by
  rw [t.edgeMidpoint_eq_midpoint, ← show t.edgeBasis 0 = t.triangle.points 0 from rfl,
    ← show t.edgeBasis 2 = t.triangle.points 2 from rfl,
    (t.edgeBasis.coord i).map_midpoint, midpoint_eq_smul_add]
  simp [t.edgeBasis.coord_apply, smul_eq_mul, mul_add]

/-- The bisection midpoint lies on the closed parent refinement edge. -/
theorem midpoint_mem_parent_refinement_edge (t : TwoDimNVBTriangle) :
    t.edgeMidpoint ∈ segment ℝ (t.triangle.points 0) (t.triangle.points 2) := by
  rw [t.edgeMidpoint_eq_midpoint]
  exact midpoint_mem_segment _ _

/-- The opposite parent vertex is not on the refinement edge. -/
theorem opposite_not_mem_parent_refinement_edge (t : TwoDimNVBTriangle) :
    t.triangle.points 1 ∉
      segment ℝ (t.triangle.points 0) (t.triangle.points 2) := by
  intro hx
  rw [segment_eq_image] at hx
  obtain ⟨s, _, hs⟩ := hx
  have hspan : t.triangle.points 1 ∈
      affineSpan ℝ {t.triangle.points 0, t.triangle.points 2} := by
    rw [← hs]
    simpa only [AffineMap.lineMap_apply_module] using
      (AffineMap.lineMap_mem_affineSpan_pair (s : ℝ)
        (t.triangle.points 0) (t.triangle.points 2))
  have himg : t.triangle.points '' ({0, 2} : Set (Fin 3)) =
      {t.triangle.points 0, t.triangle.points 2} := by
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, (rfl | rfl), rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨2, by simp, rfl⟩
  rw [← himg] at hspan
  exact (show (1 : Fin 3) ∉ ({0, 2} : Set (Fin 3)) by decide)
    ((t.triangle.independent.mem_affineSpan_iff 1 {0, 2}).mp hspan)

private theorem coord_two_zero_of_mem_first_side (t : TwoDimNVBTriangle)
    {x : NVBPlane}
    (hx : x ∈ segment ℝ (t.triangle.points 0) (t.triangle.points 1)) :
    t.edgeBasis.coord 2 x = 0 := by
  rw [segment_eq_image] at hx
  obtain ⟨s, _, hs⟩ := hx
  rw [← hs]
  change t.edgeBasis.coord 2
    ((1 - s) • t.triangle.points 0 + s • t.triangle.points 1) = 0
  rw [← AffineMap.lineMap_apply_module]
  rw [(t.edgeBasis.coord 2).apply_lineMap,
    edgeBasis_coord_vertex, edgeBasis_coord_vertex]
  simp

private theorem coord_zero_zero_of_mem_second_side (t : TwoDimNVBTriangle)
    {x : NVBPlane}
    (hx : x ∈ segment ℝ (t.triangle.points 1) (t.triangle.points 2)) :
    t.edgeBasis.coord 0 x = 0 := by
  rw [segment_eq_image] at hx
  obtain ⟨s, _, hs⟩ := hx
  rw [← hs]
  change t.edgeBasis.coord 0
    ((1 - s) • t.triangle.points 1 + s • t.triangle.points 2) = 0
  rw [← AffineMap.lineMap_apply_module]
  rw [(t.edgeBasis.coord 0).apply_lineMap,
    edgeBasis_coord_vertex, edgeBasis_coord_vertex]
  simp

private theorem coord_one_zero_of_mem_refinement_edge (t : TwoDimNVBTriangle)
    {x : NVBPlane}
    (hx : x ∈ segment ℝ (t.triangle.points 0) (t.triangle.points 2)) :
    t.edgeBasis.coord 1 x = 0 := by
  rw [segment_eq_image] at hx
  obtain ⟨s, _, hs⟩ := hx
  rw [← hs]
  change t.edgeBasis.coord 1
    ((1 - s) • t.triangle.points 0 + s • t.triangle.points 2) = 0
  rw [← AffineMap.lineMap_apply_module]
  rw [(t.edgeBasis.coord 1).apply_lineMap,
    edgeBasis_coord_vertex, edgeBasis_coord_vertex]
  simp

theorem parent_two_not_mem_first_side (t : TwoDimNVBTriangle) :
    t.triangle.points 2 ∉
      segment ℝ (t.triangle.points 0) (t.triangle.points 1) := by
  intro hx
  have h := t.coord_two_zero_of_mem_first_side hx
  rw [edgeBasis_coord_vertex] at h
  norm_num at h

theorem parent_zero_not_mem_second_side (t : TwoDimNVBTriangle) :
    t.triangle.points 0 ∉
      segment ℝ (t.triangle.points 1) (t.triangle.points 2) := by
  intro hx
  have h := t.coord_zero_zero_of_mem_second_side hx
  rw [edgeBasis_coord_vertex] at h
  norm_num at h

/-- The refinement midpoint is off the first nonrefinement edge. -/
theorem midpoint_not_mem_first_parent_side (t : TwoDimNVBTriangle) :
    t.edgeMidpoint ∉
      segment ℝ (t.triangle.points 0) (t.triangle.points 1) := by
  intro hx
  have hcoord := t.coord_two_zero_of_mem_first_side hx
  rw [edgeBasis_coord_midpoint] at hcoord
  norm_num at hcoord

/-- The refinement midpoint is off the second nonrefinement edge. -/
theorem midpoint_not_mem_second_parent_side (t : TwoDimNVBTriangle) :
    t.edgeMidpoint ∉
      segment ℝ (t.triangle.points 1) (t.triangle.points 2) := by
  intro hx
  have hcoord := t.coord_zero_zero_of_mem_second_side hx
  rw [edgeBasis_coord_midpoint] at hcoord
  norm_num at hcoord

/-- The actual ordered left-child vertices are the left endpoint, midpoint,
and parent opposite vertex. -/
theorem leftChild_vertex_range (t : TwoDimNVBTriangle) :
    Set.range t.leftChild.triangle.points =
      {t.triangle.points 0, t.edgeMidpoint, t.triangle.points 1} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩

/-- The actual ordered right-child vertices are the right endpoint, midpoint,
and parent opposite vertex. -/
theorem rightChild_vertex_range (t : TwoDimNVBTriangle) :
    Set.range t.rightChild.triangle.points =
      {t.triangle.points 2, t.edgeMidpoint, t.triangle.points 1} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩

/-- Exactly the left endpoint and midpoint are left-child vertices on the
physical parent refinement edge. -/
theorem leftChild_vertices_on_refinement_edge (t : TwoDimNVBTriangle) :
    Set.range t.leftChild.triangle.points ∩
        segment ℝ (t.triangle.points 0) (t.triangle.points 2) =
      {t.triangle.points 0, t.edgeMidpoint} := by
  ext x
  constructor
  · rintro ⟨hxv, hxe⟩
    rw [t.leftChild_vertex_range] at hxv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxv ⊢
    rcases hxv with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (t.opposite_not_mem_parent_refinement_edge (h ▸ hxe)).elim
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨by rw [t.leftChild_vertex_range]; simp, left_mem_segment _ _ _⟩
    · exact ⟨by rw [t.leftChild_vertex_range]; simp,
        t.midpoint_mem_parent_refinement_edge⟩

/-- Exactly the right endpoint and midpoint are right-child vertices on the
physical parent refinement edge. -/
theorem rightChild_vertices_on_refinement_edge (t : TwoDimNVBTriangle) :
    Set.range t.rightChild.triangle.points ∩
        segment ℝ (t.triangle.points 0) (t.triangle.points 2) =
      {t.triangle.points 2, t.edgeMidpoint} := by
  ext x
  constructor
  · rintro ⟨hxv, hxe⟩
    rw [t.rightChild_vertex_range] at hxv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxv ⊢
    rcases hxv with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (t.opposite_not_mem_parent_refinement_edge (h ▸ hxe)).elim
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨by rw [t.rightChild_vertex_range]; simp, right_mem_segment _ _ _⟩
    · exact ⟨by rw [t.rightChild_vertex_range]; simp,
        t.midpoint_mem_parent_refinement_edge⟩

/-- The left child has exactly the two endpoint vertices on the first
nonrefinement parent edge. -/
theorem leftChild_vertices_on_first_side (t : TwoDimNVBTriangle) :
    Set.range t.leftChild.triangle.points ∩
        segment ℝ (t.triangle.points 0) (t.triangle.points 1) =
      {t.triangle.points 0, t.triangle.points 1} := by
  ext x
  constructor
  · rintro ⟨hxv, hxe⟩
    rw [t.leftChild_vertex_range] at hxv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxv ⊢
    rcases hxv with h | h | h
    · exact Or.inl h
    · exact (t.midpoint_not_mem_first_parent_side (h ▸ hxe)).elim
    · exact Or.inr h
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨by rw [t.leftChild_vertex_range]; simp, left_mem_segment _ _ _⟩
    · exact ⟨by rw [t.leftChild_vertex_range]; simp, right_mem_segment _ _ _⟩

/-- The right child has only the opposite parent vertex on the first
nonrefinement edge. -/
theorem rightChild_vertices_on_first_side (t : TwoDimNVBTriangle) :
    Set.range t.rightChild.triangle.points ∩
        segment ℝ (t.triangle.points 0) (t.triangle.points 1) =
      {t.triangle.points 1} := by
  ext x
  constructor
  · rintro ⟨hxv, hxe⟩
    rw [t.rightChild_vertex_range] at hxv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxv
    rcases hxv with h | h | h
    · exact (t.parent_two_not_mem_first_side (h ▸ hxe)).elim
    · exact (t.midpoint_not_mem_first_parent_side (h ▸ hxe)).elim
    · exact h
  · intro hx
    have heq := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨by rw [t.rightChild_vertex_range]; simp, right_mem_segment _ _ _⟩

/-- The left child has only the opposite parent vertex on the second
nonrefinement edge. -/
theorem leftChild_vertices_on_second_side (t : TwoDimNVBTriangle) :
    Set.range t.leftChild.triangle.points ∩
        segment ℝ (t.triangle.points 1) (t.triangle.points 2) =
      {t.triangle.points 1} := by
  ext x
  constructor
  · rintro ⟨hxv, hxe⟩
    rw [t.leftChild_vertex_range] at hxv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxv
    rcases hxv with h | h | h
    · exact (t.parent_zero_not_mem_second_side (h ▸ hxe)).elim
    · exact (t.midpoint_not_mem_second_parent_side (h ▸ hxe)).elim
    · exact h
  · intro hx
    have heq := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨by rw [t.leftChild_vertex_range]; simp, left_mem_segment _ _ _⟩

/-- The right child has exactly the two endpoint vertices on the second
nonrefinement parent edge. -/
theorem rightChild_vertices_on_second_side (t : TwoDimNVBTriangle) :
    Set.range t.rightChild.triangle.points ∩
        segment ℝ (t.triangle.points 1) (t.triangle.points 2) =
      {t.triangle.points 1, t.triangle.points 2} := by
  ext x
  constructor
  · rintro ⟨hxv, hxe⟩
    rw [t.rightChild_vertex_range] at hxv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxv ⊢
    rcases hxv with h | h | h
    · exact Or.inr h
    · exact (t.midpoint_not_mem_second_parent_side (h ▸ hxe)).elim
    · exact Or.inl h
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨by rw [t.rightChild_vertex_range]; simp, left_mem_segment _ _ _⟩
    · exact ⟨by rw [t.rightChild_vertex_range]; simp, right_mem_segment _ _ _⟩

/-- The first half of the refinement edge lies in the left child. -/
theorem left_refinement_half_subset_child (t : TwoDimNVBTriangle) :
    segment ℝ (t.triangle.points 0) t.edgeMidpoint ⊆
      t.leftChild.triangle.closedInterior := by
  have hc : Convex ℝ t.leftChild.triangle.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  exact hc.segment_subset
    (by simpa only [leftChild_points_zero] using
      t.leftChild.triangle.point_mem_closedInterior 0)
    (by simpa only [leftChild_points_one] using
      t.leftChild.triangle.point_mem_closedInterior 1)

/-- The second half of the refinement edge lies in the right child. -/
theorem right_refinement_half_subset_child (t : TwoDimNVBTriangle) :
    segment ℝ t.edgeMidpoint (t.triangle.points 2) ⊆
      t.rightChild.triangle.closedInterior := by
  have hc : Convex ℝ t.rightChild.triangle.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  exact hc.segment_subset
    (by simpa only [rightChild_points_one] using
      t.rightChild.triangle.point_mem_closedInterior 1)
    (by simpa only [rightChild_points_zero] using
      t.rightChild.triangle.point_mem_closedInterior 0)

/-- The whole first nonrefinement parent edge lies in the left child. -/
theorem first_parent_side_subset_leftChild (t : TwoDimNVBTriangle) :
    segment ℝ (t.triangle.points 0) (t.triangle.points 1) ⊆
      t.leftChild.triangle.closedInterior := by
  have hc : Convex ℝ t.leftChild.triangle.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  exact hc.segment_subset
    (by simpa only [leftChild_points_zero] using
      t.leftChild.triangle.point_mem_closedInterior 0)
    (by simpa only [leftChild_points_two] using
      t.leftChild.triangle.point_mem_closedInterior 2)

/-- The whole second nonrefinement parent edge lies in the right child. -/
theorem second_parent_side_subset_rightChild (t : TwoDimNVBTriangle) :
    segment ℝ (t.triangle.points 1) (t.triangle.points 2) ⊆
      t.rightChild.triangle.closedInterior := by
  have hc : Convex ℝ t.rightChild.triangle.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  exact hc.segment_subset
    (by simpa only [rightChild_points_two] using
      t.rightChild.triangle.point_mem_closedInterior 2)
    (by simpa only [rightChild_points_zero] using
      t.rightChild.triangle.point_mem_closedInterior 0)

/-- The left child takes the complete first nonrefinement parent edge. -/
theorem leftChild_inter_first_parent_side (t : TwoDimNVBTriangle) :
    t.leftChild.triangle.closedInterior ∩
        segment ℝ (t.triangle.points 0) (t.triangle.points 1) =
      segment ℝ (t.triangle.points 0) (t.triangle.points 1) := by
  exact Set.inter_eq_right.mpr t.first_parent_side_subset_leftChild

/-- The right child takes the complete second nonrefinement parent edge. -/
theorem rightChild_inter_second_parent_side (t : TwoDimNVBTriangle) :
    t.rightChild.triangle.closedInterior ∩
        segment ℝ (t.triangle.points 1) (t.triangle.points 2) =
      segment ℝ (t.triangle.points 1) (t.triangle.points 2) := by
  exact Set.inter_eq_right.mpr t.second_parent_side_subset_rightChild

/-- The right child meets the first nonrefinement parent edge only at the
opposite parent vertex. -/
theorem rightChild_inter_first_parent_side (t : TwoDimNVBTriangle) :
    t.rightChild.triangle.closedInterior ∩
        segment ℝ (t.triangle.points 0) (t.triangle.points 1) =
      {t.triangle.points 1} := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨w, hw, hI, hrep⟩ := hx.1
    have hzero : t.edgeBasis.coord 2 x = 0 :=
      t.coord_two_zero_of_mem_first_side hx.2
    have hcoord : t.edgeBasis.coord 2 x =
        w 0 + (1 / 2 : ℝ) * w 1 := by
      rw [← hrep, Finset.map_affineCombination Finset.univ
        t.rightChild.triangle.points w hw (t.edgeBasis.coord 2)]
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simpa using hw)]
      change (∑ i : Fin 3, w i * t.edgeBasis.coord 2
        (t.rightChild.triangle.points i)) = _
      rw [Fin.sum_univ_three]
      simp only [rightChild_points_zero, rightChild_points_one,
        rightChild_points_two]
      rw [edgeBasis_coord_midpoint]
      norm_num [edgeBasis_coord_vertex]
      ring
    have hw0 : w 0 = 0 := by linarith [(hI 0).1, (hI 1).1]
    have hw1 : w 1 = 0 := by linarith [(hI 0).1, (hI 1).1]
    have hw2 : w 2 = 1 := by
      have hsum : w 0 + w 1 + w 2 = 1 := by
        simpa only [Nat.reduceAdd, Fin.sum_univ_three] using hw
      linarith
    have hxpoint : x = t.rightChild.triangle.points 2 := by
      rw [← hrep,
        Finset.affineCombination_eq_linear_combination _ _ _ (by simpa using hw)]
      change (∑ i : Fin 3, w i • t.rightChild.triangle.points i) = _
      rw [Fin.sum_univ_three, hw0, hw1, hw2]
      simp
    rw [hxpoint, rightChild_points_two]
    rfl
  · intro x hx
    have heq := Set.mem_singleton_iff.mp hx
    subst x
    constructor
    · simpa only [rightChild_points_two] using
        t.rightChild.triangle.point_mem_closedInterior 2
    · exact right_mem_segment _ _ _

/-- The left child meets the second nonrefinement parent edge only at the
opposite parent vertex. -/
theorem leftChild_inter_second_parent_side (t : TwoDimNVBTriangle) :
    t.leftChild.triangle.closedInterior ∩
        segment ℝ (t.triangle.points 1) (t.triangle.points 2) =
      {t.triangle.points 1} := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨w, hw, hI, hrep⟩ := hx.1
    have hzero : t.edgeBasis.coord 0 x = 0 :=
      t.coord_zero_zero_of_mem_second_side hx.2
    have hcoord : t.edgeBasis.coord 0 x =
        w 0 + (1 / 2 : ℝ) * w 1 := by
      rw [← hrep, Finset.map_affineCombination Finset.univ
        t.leftChild.triangle.points w hw (t.edgeBasis.coord 0)]
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simpa using hw)]
      change (∑ i : Fin 3, w i * t.edgeBasis.coord 0
        (t.leftChild.triangle.points i)) = _
      rw [Fin.sum_univ_three]
      simp only [leftChild_points_zero, leftChild_points_one,
        leftChild_points_two]
      rw [edgeBasis_coord_midpoint]
      norm_num [edgeBasis_coord_vertex]
      ring
    have hw0 : w 0 = 0 := by linarith [(hI 0).1, (hI 1).1]
    have hw1 : w 1 = 0 := by linarith [(hI 0).1, (hI 1).1]
    have hw2 : w 2 = 1 := by
      have hsum : w 0 + w 1 + w 2 = 1 := by
        simpa only [Nat.reduceAdd, Fin.sum_univ_three] using hw
      linarith
    have hxpoint : x = t.leftChild.triangle.points 2 := by
      rw [← hrep,
        Finset.affineCombination_eq_linear_combination _ _ _ (by simpa using hw)]
      change (∑ i : Fin 3, w i • t.leftChild.triangle.points i) = _
      rw [Fin.sum_univ_three, hw0, hw1, hw2]
      simp
    rw [hxpoint, leftChild_points_two]
    rfl
  · intro x hx
    have heq := Set.mem_singleton_iff.mp hx
    subst x
    constructor
    · simpa only [leftChild_points_two] using
        t.leftChild.triangle.point_mem_closedInterior 2
    · exact left_mem_segment _ _ _

/-- The left child's trace on the refinement edge is exactly its left
half-edge. -/
theorem leftChild_inter_refinement_edge (t : TwoDimNVBTriangle) :
    t.leftChild.triangle.closedInterior ∩
        segment ℝ (t.triangle.points 0) (t.triangle.points 2) =
      segment ℝ (t.triangle.points 0) t.edgeMidpoint := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨w, hw, hI, hrep⟩ := hx.1
    have hzero : t.edgeBasis.coord 1 x = 0 :=
      t.coord_one_zero_of_mem_refinement_edge hx.2
    have hcoord : t.edgeBasis.coord 1 x = w 2 := by
      rw [← hrep, Finset.map_affineCombination Finset.univ
        t.leftChild.triangle.points w hw (t.edgeBasis.coord 1)]
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simpa using hw)]
      change (∑ i : Fin 3, w i * t.edgeBasis.coord 1
        (t.leftChild.triangle.points i)) = _
      rw [Fin.sum_univ_three]
      simp only [leftChild_points_zero, leftChild_points_one,
        leftChild_points_two]
      rw [edgeBasis_coord_midpoint]
      norm_num [edgeBasis_coord_vertex]
    have hw2 : w 2 = 0 := hcoord.symm.trans hzero
    have hsum : w 0 + w 1 = 1 := by
      have hh : w 0 + w 1 + w 2 = 1 := by
        simpa only [Nat.reduceAdd, Fin.sum_univ_three] using hw
      linarith
    rw [segment_eq_image]
    refine ⟨w 1, hI 1, ?_⟩
    rw [← hrep,
      Finset.affineCombination_eq_linear_combination _ _ _ (by simpa using hw)]
    change (1 - w 1) • t.triangle.points 0 + w 1 • t.edgeMidpoint =
      ∑ i : Fin 3, w i • t.leftChild.triangle.points i
    rw [Fin.sum_univ_three,
      leftChild_points_zero, leftChild_points_one, leftChild_points_two, hw2]
    simp only [zero_smul, add_zero]
    congr 1
    · congr 1
      linarith
  · intro x hx
    constructor
    · exact t.left_refinement_half_subset_child hx
    · exact (convex_segment (t.triangle.points 0) (t.triangle.points 2)).segment_subset
        (left_mem_segment _ _ _)
        t.midpoint_mem_parent_refinement_edge hx

/-- The right child's trace on the refinement edge is exactly its right
half-edge. -/
theorem rightChild_inter_refinement_edge (t : TwoDimNVBTriangle) :
    t.rightChild.triangle.closedInterior ∩
        segment ℝ (t.triangle.points 0) (t.triangle.points 2) =
      segment ℝ t.edgeMidpoint (t.triangle.points 2) := by
  rw [segment_symm ℝ t.edgeMidpoint (t.triangle.points 2)]
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨w, hw, hI, hrep⟩ := hx.1
    have hzero : t.edgeBasis.coord 1 x = 0 :=
      t.coord_one_zero_of_mem_refinement_edge hx.2
    have hcoord : t.edgeBasis.coord 1 x = w 2 := by
      rw [← hrep, Finset.map_affineCombination Finset.univ
        t.rightChild.triangle.points w hw (t.edgeBasis.coord 1)]
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simpa using hw)]
      change (∑ i : Fin 3, w i * t.edgeBasis.coord 1
        (t.rightChild.triangle.points i)) = _
      rw [Fin.sum_univ_three]
      simp only [rightChild_points_zero, rightChild_points_one,
        rightChild_points_two]
      rw [edgeBasis_coord_midpoint]
      norm_num [edgeBasis_coord_vertex]
    have hw2 : w 2 = 0 := hcoord.symm.trans hzero
    have hsum : w 0 + w 1 = 1 := by
      have hh : w 0 + w 1 + w 2 = 1 := by
        simpa only [Nat.reduceAdd, Fin.sum_univ_three] using hw
      linarith
    rw [segment_eq_image]
    refine ⟨w 1, hI 1, ?_⟩
    rw [← hrep,
      Finset.affineCombination_eq_linear_combination _ _ _ (by simpa using hw)]
    change (1 - w 1) • t.triangle.points 2 + w 1 • t.edgeMidpoint =
      ∑ i : Fin 3, w i • t.rightChild.triangle.points i
    rw [Fin.sum_univ_three,
      rightChild_points_zero, rightChild_points_one, rightChild_points_two, hw2]
    simp only [zero_smul, add_zero]
    congr 1
    · congr 1
      linarith
  · intro x hx
    constructor
    · exact t.right_refinement_half_subset_child
        ((segment_symm ℝ (t.triangle.points 2) t.edgeMidpoint) ▸ hx)
    · exact (convex_segment (t.triangle.points 0) (t.triangle.points 2)).segment_subset
        (right_mem_segment _ _ _)
        t.midpoint_mem_parent_refinement_edge hx

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality
