module
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialFacetTraceFixedInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetHalfPlaneInternal
public import Mathlib.Analysis.Convex.Hull
@[expose] public section
open Set Affine
namespace SpaceTimeOptimality.Optimality

/-- The unique affine coordinate map sending all three vertices of one
actual nondegenerate planar triangle to corresponding vertices of another. -/
noncomputable def TwoDimNVBTriangle.vertexAffineEquivInternal
    (s t : TwoDimNVBTriangle) : NVBPlane ≃ᵃ[ℝ] NVBPlane :=
  AffineEquiv.ofLinearEquiv
    ((s.facetBasisInternal.basisOf (0:Fin 3)).repr.trans
      (t.facetBasisInternal.basisOf (0:Fin 3)).repr.symm)
    (s.triangle.points 0) (t.triangle.points 0)

theorem TwoDimNVBTriangle.vertexAffineEquiv_points_internal
    (s t : TwoDimNVBTriangle) (j : Fin 3) :
    s.vertexAffineEquivInternal t (s.triangle.points j)=t.triangle.points j := by
  by_cases hj : j=0
  · subst j
    simp [vertexAffineEquivInternal]
  let k : {j : Fin 3 // j ≠ 0} := ⟨j,hj⟩
  change ((s.facetBasisInternal.basisOf (0:Fin 3)).repr.trans
      (t.facetBasisInternal.basisOf (0:Fin 3)).repr.symm)
      (s.triangle.points j-s.triangle.points 0)+t.triangle.points 0=t.triangle.points j
  have hs : s.triangle.points j-s.triangle.points 0 =
      s.facetBasisInternal.basisOf 0 k := by
    calc
      s.triangle.points j-s.triangle.points 0 =
          s.facetBasisInternal k - s.facetBasisInternal 0 := rfl
      _ = s.facetBasisInternal.basisOf 0 k :=
        (s.facetBasisInternal.basisOf_apply 0 k).symm
  rw [hs]
  simp only [LinearEquiv.trans_apply,
    (s.facetBasisInternal.basisOf 0).repr_self,
    (t.facetBasisInternal.basisOf 0).repr_symm_single_one]
  rw [t.facetBasisInternal.basisOf_apply]
  exact sub_add_cancel _ _

theorem TwoDimNVBTriangle.vertexAffineEquiv_image_cell_internal
    (s t : TwoDimNVBTriangle) :
    s.vertexAffineEquivInternal t '' s.triangle.closedInterior =
      t.triangle.closedInterior := by
  rw [← s.triangle.convexHull_eq_closedInterior,
    ← t.triangle.convexHull_eq_closedInterior]
  change (s.vertexAffineEquivInternal t).toAffineMap ''
      convexHull ℝ (range s.triangle.points) = convexHull ℝ (range t.triangle.points)
  rw [AffineMap.image_convexHull]
  congr 1
  ext x
  simp only [mem_image,mem_range]
  constructor
  · rintro ⟨y,⟨j,rfl⟩,rfl⟩
    exact ⟨j,(s.vertexAffineEquiv_points_internal t j).symm⟩
  · rintro ⟨j,rfl⟩
    exact ⟨s.triangle.points j,⟨j,rfl⟩,s.vertexAffineEquiv_points_internal t j⟩

theorem TwoDimNVBTriangle.vertexAffineEquiv_facePoint_internal
    (s t : TwoDimNVBTriangle) (i : Fin 3) (j : Fin 2) :
    s.vertexAffineEquivInternal t ((s.triangle.faceOpposite i).points j) =
      (t.triangle.faceOpposite i).points j := by
  rw [s.triangle.faceOpposite_point_eq_point_succAbove,
    t.triangle.faceOpposite_point_eq_point_succAbove]
  exact s.vertexAffineEquiv_points_internal t _

theorem TwoDimNVBTriangle.vertexAffineEquiv_faceLine_internal
    (s t : TwoDimNVBTriangle) (i : Fin 3) (u : ℝ) :
    s.vertexAffineEquivInternal t
      (AffineMap.lineMap ((s.triangle.faceOpposite i).points 0)
        ((s.triangle.faceOpposite i).points 1) u) =
      AffineMap.lineMap ((t.triangle.faceOpposite i).points 0)
        ((t.triangle.faceOpposite i).points 1) u := by
  rw [AffineEquiv.apply_lineMap,
    s.vertexAffineEquiv_facePoint_internal t i 0,
    s.vertexAffineEquiv_facePoint_internal t i 1]
end SpaceTimeOptimality.Optimality
