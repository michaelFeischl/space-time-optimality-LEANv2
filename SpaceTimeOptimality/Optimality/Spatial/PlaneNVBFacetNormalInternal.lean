module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetOutwardNormal

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBTriangleCarrier
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Analysis.Convex.Combination

/-! The unit normal pointing away from the triangle across any one of
its three physical facets. Altitude and its foot use the actual metric
of the Euclidean plane. -/

@[expose] public section

open Set Affine
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

theorem facetOutwardNormal_norm_internal (t : TwoDimNVBTriangle) (i : Fin 3) :
    ‖t.facetOutwardNormalInternal i‖=1 := by
  let s := t.triangle
  have hn : ‖s.points i-s.altitudeFoot i‖=s.height i := (dist_eq_norm ..).symm
  have hp := s.height_pos i
  change ‖-(s.height i)⁻¹ • (s.points i-s.altitudeFoot i)‖=1
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr hp),hn,inv_mul_cancel₀ hp.ne']

/-- The normal annihilates displacements within the face. The signed
normal offset from the face to the opposite vertex is minus its height. -/
theorem facetOutwardNormal_vertex_pair_internal (t : TwoDimNVBTriangle) (i j : Fin 3) :
    ⟪t.triangle.points j-t.triangle.altitudeFoot i,t.facetOutwardNormalInternal i⟫_ℝ =
      if j=i then -t.triangle.height i else 0 := by
  let s := t.triangle
  change ⟪s.points j-s.altitudeFoot i,-(s.height i)⁻¹ • (s.points i-s.altitudeFoot i)⟫_ℝ=_
  rw [real_inner_smul_right]
  by_cases he : j=i
  · subst j
    rw [ite_eq_left rfl,real_inner_self_eq_norm_sq,show ‖s.points i-s.altitudeFoot i‖=s.height i from (dist_eq_norm ..).symm]
    field_simp [(s.height_pos i).ne'] <;> rfl
  · rw [ite_eq_right he,show ⟪s.points j-s.altitudeFoot i,s.points i-s.altitudeFoot i⟫_ℝ=0 from
      s.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (Ne.symm he),mul_zero]

/-- Every point of the full closed triangle lies in the inward closed
half-plane. The entire opposite face lies on the perpendicular line. -/
theorem facetOutwardNormal_support_internal (t : TwoDimNVBTriangle) (i : Fin 3) :
    (∀ x∈t.triangle.closedInterior,
        ⟪x-t.triangle.altitudeFoot i,t.facetOutwardNormalInternal i⟫_ℝ≤0) ∧
    (∀ x∈(t.triangle.faceOpposite i).closedInterior,
        ⟪x-t.triangle.altitudeFoot i,t.facetOutwardNormalInternal i⟫_ℝ=0) := by
  let s := t.triangle
  let N := t.facetOutwardNormalInternal i
  let L : NVBPlane→L[ℝ]ℝ := innerSL ℝ N
  let d := L (s.altitudeFoot i)
  have leq (x : NVBPlane) : ⟪x-s.altitudeFoot i,N⟫_ℝ=L x-d := by
    rw [real_inner_comm,inner_sub_right]
    rfl
  have h (j : Fin 3) : L (s.points j)-d=if j=i then -s.height i else 0 :=
    (leq _).symm.trans (t.facetOutwardNormal_vertex_pair_internal i j)
  constructor
  · intro x hx
    have hp : range s.points⊆{z | L z≤d} := by
      rintro z ⟨j,rfl⟩
      change L (s.points j)≤d
      apply sub_nonpos.mp
      rw [h]
      split_ifs <;> first | exact neg_nonpos.mpr (s.height_pos i).le | rfl
    have ht := convexHull_min hp (convex_halfSpace_le L.toLinearMap.isLinear d)
    rw [Simplex.convexHull_eq_closedInterior] at ht
    rw [leq]
    exact sub_nonpos.mpr (ht hx)
  · intro x hx
    have hp : range (s.faceOpposite i).points⊆{z | L z=d} := by
      rw [Simplex.range_faceOpposite_points]
      rintro z ⟨j,hj,rfl⟩
      change L (s.points j)=d
      exact sub_eq_zero.mp ((h j).trans (ite_eq_right hj))
    have hc : Convex ℝ {z | L z=d} := by
      exact (convex_singleton d).linear_preimage L.toLinearMap
    have ht := convexHull_min hp hc
    rw [Simplex.convexHull_eq_closedInterior] at ht
    rw [leq]
    exact sub_eq_zero.mpr (ht hx)

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
