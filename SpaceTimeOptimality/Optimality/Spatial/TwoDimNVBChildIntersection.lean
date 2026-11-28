module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildPartition
public import Mathlib.LinearAlgebra.AffineSpace.Basis

public section

open Set Affine

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

private noncomputable def parentBasis (t : TwoDimNVBTriangle) :
    AffineBasis (Fin 3) ℝ NVBPlane :=
  ⟨t.triangle.points, t.triangle.independent,
    t.triangle.affineSpan_eq_top (by simp [NVBPlane])⟩

private theorem parentBasis_apply (t : TwoDimNVBTriangle) (i : Fin 3) :
    t.parentBasis i = t.triangle.points i := rfl

private theorem parentBasis_coord_vertex (t : TwoDimNVBTriangle) (i j : Fin 3) :
    t.parentBasis.coord i (t.triangle.points j) = if i = j then 1 else 0 := by
  rw [← t.parentBasis_apply j]
  exact t.parentBasis.coord_apply i j

private theorem parentBasis_coord_midpoint (t : TwoDimNVBTriangle) (i : Fin 3) :
    t.parentBasis.coord i t.edgeMidpoint =
      (1 / 2 : ℝ) * (if i = 0 then 1 else 0) +
        (1 / 2 : ℝ) * (if i = 2 then 1 else 0) := by
  rw [t.edgeMidpoint_eq_midpoint, ← t.parentBasis_apply 0,
    ← t.parentBasis_apply 2, (t.parentBasis.coord i).map_midpoint,
    midpoint_eq_smul_add]
  simp [t.parentBasis.coord_apply, smul_eq_mul, mul_add]

private noncomputable def sideCoordinate (t : TwoDimNVBTriangle) : NVBPlane →ᵃ[ℝ] ℝ :=
  t.parentBasis.coord 0 - t.parentBasis.coord 2

private theorem sideCoordinate_left (t : TwoDimNVBTriangle) :
    ∀ x ∈ t.leftChild.triangle.closedInterior, 0 ≤ t.sideCoordinate x := by
  have hc : Convex ℝ {x : NVBPlane | 0 ≤ t.sideCoordinate x} :=
    (convex_Ici (0 : ℝ)).affine_preimage t.sideCoordinate
  have hv : Set.range t.leftChild.triangle.points ⊆
      {x : NVBPlane | 0 ≤ t.sideCoordinate x} := by
    rintro x ⟨i, rfl⟩
    fin_cases i
    · simp [sideCoordinate, parentBasis_coord_vertex]
    · have hm : 0 ≤ t.sideCoordinate t.edgeMidpoint := by
        change 0 ≤ t.parentBasis.coord 0 t.edgeMidpoint -
          t.parentBasis.coord 2 t.edgeMidpoint
        rw [parentBasis_coord_midpoint t 0, parentBasis_coord_midpoint t 2]
        norm_num
      change 0 ≤ t.sideCoordinate (t.leftChild.triangle.points 1)
      rw [leftChild_points_one]
      exact hm
    · simp [sideCoordinate, parentBasis_coord_vertex]
  have hh := convexHull_min hv hc
  intro x hx
  exact hh (by simpa only [Affine.Simplex.convexHull_eq_closedInterior] using hx)

private theorem sideCoordinate_right (t : TwoDimNVBTriangle) :
    ∀ x ∈ t.rightChild.triangle.closedInterior, t.sideCoordinate x ≤ 0 := by
  have hc : Convex ℝ {x : NVBPlane | t.sideCoordinate x ≤ 0} :=
    (convex_Iic (0 : ℝ)).affine_preimage t.sideCoordinate
  have hv : Set.range t.rightChild.triangle.points ⊆
      {x : NVBPlane | t.sideCoordinate x ≤ 0} := by
    rintro x ⟨i, rfl⟩
    fin_cases i
    · simp [sideCoordinate, parentBasis_coord_vertex]
    · have hm : t.sideCoordinate t.edgeMidpoint ≤ 0 := by
        change t.parentBasis.coord 0 t.edgeMidpoint -
          t.parentBasis.coord 2 t.edgeMidpoint ≤ 0
        rw [parentBasis_coord_midpoint t 0, parentBasis_coord_midpoint t 2]
        norm_num
      change t.sideCoordinate (t.rightChild.triangle.points 1) ≤ 0
      rw [rightChild_points_one]
      exact hm
    · simp [sideCoordinate, parentBasis_coord_vertex]
  have hh := convexHull_min hv hc
  intro x hx
  exact hh (by simpa only [Affine.Simplex.convexHull_eq_closedInterior] using hx)

private theorem parent_coord_mem_Icc (t : TwoDimNVBTriangle) {x : NVBPlane}
    (hx : x ∈ t.triangle.closedInterior) (i : Fin 3) :
    t.parentBasis.coord i x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨w, hw, hI, hrep⟩ := hx
  have hcoord : t.parentBasis.coord i x = w i := by
    rw [← hrep]
    change t.parentBasis.coord i
      (Finset.univ.affineCombination ℝ t.parentBasis w) = w i
    exact t.parentBasis.coord_apply_combination_of_mem (Finset.mem_univ i) hw
  rw [hcoord]
  exact hI i

private theorem parent_coord_sum (t : TwoDimNVBTriangle) (x : NVBPlane) :
    t.parentBasis.coord 0 x + t.parentBasis.coord 1 x +
      t.parentBasis.coord 2 x = 1 := by
  simpa only [Fin.sum_univ_three] using t.parentBasis.sum_coord_apply_eq_one x

private theorem common_side_mem_segment (t : TwoDimNVBTriangle) {x : NVBPlane}
    (hx : x ∈ t.triangle.closedInterior)
    (hside : t.sideCoordinate x = 0) :
    x ∈ segment ℝ t.edgeMidpoint (t.triangle.points 1) := by
  let r := t.parentBasis.coord 1 x
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := t.parent_coord_mem_Icc hx 1
  have heq : t.parentBasis.coord 0 x = t.parentBasis.coord 2 x := by
    have hh : t.parentBasis.coord 0 x - t.parentBasis.coord 2 x = 0 := hside
    linarith
  have hsum := t.parent_coord_sum x
  have hxline : x = AffineMap.lineMap t.edgeMidpoint (t.triangle.points 1) r := by
    apply t.parentBasis.ext_elem
    intro i
    fin_cases i
    · change t.parentBasis.coord 0 x =
        t.parentBasis.coord 0 (AffineMap.lineMap t.edgeMidpoint (t.triangle.points 1) r)
      rw [(t.parentBasis.coord 0).apply_lineMap,
        parentBasis_coord_midpoint, parentBasis_coord_vertex,
        AffineMap.lineMap_apply_ring]
      dsimp only [r]
      norm_num
      linarith
    · change t.parentBasis.coord 1 x =
        t.parentBasis.coord 1 (AffineMap.lineMap t.edgeMidpoint (t.triangle.points 1) r)
      rw [(t.parentBasis.coord 1).apply_lineMap,
        parentBasis_coord_midpoint, parentBasis_coord_vertex,
        AffineMap.lineMap_apply_ring]
      dsimp only [r]
      norm_num
    · change t.parentBasis.coord 2 x =
        t.parentBasis.coord 2 (AffineMap.lineMap t.edgeMidpoint (t.triangle.points 1) r)
      rw [(t.parentBasis.coord 2).apply_lineMap,
        parentBasis_coord_midpoint, parentBasis_coord_vertex,
        AffineMap.lineMap_apply_ring]
      dsimp only [r]
      norm_num
      linarith
  rw [segment_eq_image]
  refine ⟨r, hr, ?_⟩
  simpa only [AffineMap.lineMap_apply_module] using hxline.symm

/-- The exact common closed face of the two planar Stevenson children. -/
theorem children_closedInterior_inter_eq_shared_segment (t : TwoDimNVBTriangle) :
    t.leftChild.triangle.closedInterior ∩ t.rightChild.triangle.closedInterior =
      segment ℝ t.edgeMidpoint (t.triangle.points 1) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hleft := t.sideCoordinate_left x hx.1
    have hright := t.sideCoordinate_right x hx.2
    have hside : t.sideCoordinate x = 0 := le_antisymm hright hleft
    exact t.common_side_mem_segment (t.leftChild_cell_subset hx.1) hside
  · exact t.shared_segment_subset_children_inter

private theorem sideCoordinate_left_interior_pos (t : TwoDimNVBTriangle) {x : NVBPlane}
    (hx : x ∈ t.leftChild.triangle.interior) : 0 < t.sideCoordinate x := by
  obtain ⟨w, hw, hI, hrep⟩ := hx
  have h0 : t.sideCoordinate (t.leftChild.triangle.points 0) = 1 := by
    simp [sideCoordinate, parentBasis_coord_vertex]
  have h1 : t.sideCoordinate (t.leftChild.triangle.points 1) = 0 := by
    rw [leftChild_points_one]
    change t.parentBasis.coord 0 t.edgeMidpoint -
      t.parentBasis.coord 2 t.edgeMidpoint = 0
    rw [parentBasis_coord_midpoint t 0, parentBasis_coord_midpoint t 2]
    norm_num
  have h2 : t.sideCoordinate (t.leftChild.triangle.points 2) = 0 := by
    simp [sideCoordinate, parentBasis_coord_vertex]
  have hmap : t.sideCoordinate x = w 0 := by
    rw [← hrep, Finset.map_affineCombination Finset.univ
      t.leftChild.triangle.points w hw t.sideCoordinate]
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simpa using hw)]
    change (∑ i : Fin 3, w i * t.sideCoordinate
      (t.leftChild.triangle.points i)) = w 0
    rw [Fin.sum_univ_three]
    simp only [h0, h1, h2, mul_one, mul_zero, add_zero]
  rw [hmap]
  exact (hI 0).1

/-- The two planar Stevenson children have disjoint open simplex interiors. -/
theorem children_interiors_disjoint (t : TwoDimNVBTriangle) :
    Disjoint t.leftChild.triangle.interior t.rightChild.triangle.interior := by
  apply Set.disjoint_left.mpr
  intro x hleft hright
  have hpos := t.sideCoordinate_left_interior_pos hleft
  have hnonpos := t.sideCoordinate_right x
    (t.rightChild.triangle.interior_subset_closedInterior hright)
  exact (not_lt_of_ge hnonpos) hpos

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality
