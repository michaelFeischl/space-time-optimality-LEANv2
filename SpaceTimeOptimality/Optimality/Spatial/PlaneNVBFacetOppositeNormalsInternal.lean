module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetOwnerUniqueInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetNormalInternal

/-! On a shared physical edge of two conforming planar cells, their
outward unit normals are exactly negatives. -/

public section

open Affine Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

/-- Signed normal displacement across the complete plane is the negative
height times the barycentric coordinate opposite the facet. -/
theorem facet_normal_signed_coord_internal (t : TwoDimNVBTriangle) (i : Fin 3) (x : NVBPlane) :
    ⟪x-t.triangle.altitudeFoot i,t.facetOutwardNormalInternal i⟫_ℝ=
      -t.triangle.height i*t.facetBasisInternal.coord i x := by
  let N := t.facetOutwardNormalInternal i
  let L : NVBPlane→L[ℝ]ℝ := innerSL ℝ N
  let F := t.triangle.altitudeFoot i
  let H := -t.triangle.height i
  let P := L.toLinearMap.toAffineMap-AffineMap.const ℝ NVBPlane (L F)
  have hP (y : NVBPlane) : P y=⟪y-F,N⟫_ℝ := by rw [real_inner_comm,inner_sub_right]; rfl
  have he : P=H • t.facetBasisInternal.coord i := by
    apply AffineMap.ext_on (t.triangle.affineSpan_eq_top (by simp [NVBPlane]))
    rintro y ⟨j,rfl⟩
    rw [hP,t.facetOutwardNormal_vertex_pair_internal]
    change _=H*t.facetBasisInternal.coord i (t.facetBasisInternal j)
    rw [t.facetBasisInternal.coord_apply]
    by_cases h : i=j
    · subst j
      simp [H]
    · simp [h,Ne.symm h]
  exact (hP x).symm.trans (congrArg (fun g : NVBPlane→ᵃ[ℝ]ℝ => g x) he)

/-- Opposite owners of the physical face have opposite outward normals.
All triangulation and orientation inputs are obtained from the incidence
theorems when applied by the mesh API below. -/
theorem facet_outwardNormals_opposite_internal (t u : TwoDimNVBTriangle) (i j : Fin 3)
    (hF : range (t.triangle.faceOpposite i).points=range (u.triangle.faceOpposite j).points)
    (hinter : t.triangle.closedInterior∩u.triangle.closedInterior=(t.triangle.faceOpposite i).closedInterior) :
    u.facetOutwardNormalInternal j= -t.facetOutwardNormalInternal i := by
  let c := u.facetBasisInternal.coord j (t.triangle.points i)
  let K := u.triangle.height j*c/t.triangle.height i
  have hc : c<0 := t.facet_opposite_vertex_negative_internal u i j hF hinter
  have hK : K<0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (u.triangle.height_pos j) hc) (t.triangle.height_pos i)
  have hoff (y : NVBPlane) :
      ⟪y-u.triangle.altitudeFoot j,u.facetOutwardNormalInternal j⟫_ℝ=
        K*⟪y-t.triangle.altitudeFoot i,t.facetOutwardNormalInternal i⟫_ℝ := by
    rw [u.facet_normal_signed_coord_internal,t.facet_normal_signed_coord_internal,
      t.facet_coord_proportional_internal u i j hF]
    dsimp only [K,c]
    field_simp [(t.triangle.height_pos i).ne'] <;> ring
  have he : u.facetOutwardNormalInternal j=K • t.facetOutwardNormalInternal i := by
    apply ext_inner_left ℝ
    intro y
    have h₁ := hoff y
    have h₂ := hoff 0
    simp only [inner_sub_left,inner_zero_left,zero_sub,inner_neg_left] at h₁ h₂
    rw [real_inner_smul_right]
    linear_combination h₁-h₂
  have hn := congrArg norm he
  rw [u.facetOutwardNormal_norm_internal,norm_smul,
    t.facetOutwardNormal_norm_internal,Real.norm_eq_abs,abs_of_neg hK,mul_one] at hn
  rw [he,show K=(-1:ℝ) by linarith only [hn],neg_one_smul]

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

theorem facetNeighbors_normals_internal {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBMeshV2 Ω r a) (n : Fin M.val.leafNodes.length) (i : Fin 3)
    (k : M.facetNeighborsInternal n i) :
    (a.nodeTriangle (M.val.leafNodes.get k.val.1)).facetOutwardNormalInternal k.val.2=
      -(a.nodeTriangle (M.val.leafNodes.get n)).facetOutwardNormalInternal i :=
  TwoDimNVBTriangle.facet_outwardNormals_opposite_internal _ _ _ _
    ((M.facetNeighbors_mem_internal ..).mp k.property).2
    (M.facetNeighbors_intersection_internal n i k.val k.property).1

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
