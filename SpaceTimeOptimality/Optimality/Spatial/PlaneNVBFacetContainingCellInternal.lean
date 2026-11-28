module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetHalfPlaneInternal

/-! A conforming leaf containing the midpoint of another leaf's facet
contains that entire facet, and its opposite index is obtained directly
from the mesh. -/

public section

open Set Affine Classical

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

theorem facetNeighbors_of_centroid_mem_internal {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBMeshV2 Ω r a) (n m : Fin M.val.leafNodes.length) (hnm : n≠m) (i : Fin 3) :
    let t := a.nodeTriangle (M.val.leafNodes.get n)
    let u := a.nodeTriangle (M.val.leafNodes.get m)
    (t.triangle.faceOpposite i).centroid∈u.triangle.closedInterior →
      ∃ j : Fin 3,(m,j)∈M.facetNeighborsInternal n i := by
  intro t u hcent
  let T := t.triangle
  let U := u.triangle
  let F := range (T.faceOpposite i).points
  let E := range T.points∩range U.points
  have hnodes : M.val.leafNodes.get n≠M.val.leafNodes.get m := fun h => hnm (M.val.leafNodes_nodup.get_inj_iff.mp h)
  obtain ⟨hdiff,hinter⟩ := M.property _ (List.get_mem ..) _ (List.get_mem ..) hnodes
  let z := (T.faceOpposite i).centroid
  have hzt : z∈T.closedInterior := by
    rw [← T.convexHull_eq_closedInterior]
    change z∈convexHull ℝ (range t.facetBasisInternal)
    rw [AffineBasis.convexHull_eq_nonneg_coord]
    intro j
    rw [t.facetBasis_coord_centroid_internal]
    split_ifs <;> norm_num
  have hze : z∈convexHull ℝ E := hinter ▸ (show z∈T.closedInterior∩U.closedInterior from ⟨hzt,hcent⟩)
  have hFE : F⊆E := by
    change range (T.faceOpposite i).points⊆_
    rw [Simplex.range_faceOpposite_points]
    rintro x ⟨k,hki,rfl⟩
    change k≠i at hki
    by_contra hmiss
    have hsub : E⊆range (T.faceOpposite k).points := by
      rw [Simplex.range_faceOpposite_points]
      rintro x hx
      obtain ⟨l,hl⟩ := hx.1
      refine ⟨l,?_,hl⟩
      change l≠k
      rintro rfl
      exact hmiss (hl.symm ▸ hx)
    have hzm := convexHull_mono hsub hze
    rw [Simplex.convexHull_eq_closedInterior] at hzm
    have hz := t.facetBasis_coord_face_internal k z hzm
    have hc := t.facetBasis_coord_centroid_internal i k
    change _=if k=i then 0 else 1/2 at hc
    rw [ite_eq_right hki] at hc
    exact (by norm_num : (0:ℝ)≠1/2) (hz.symm.trans hc)
  have hex : ∃ j : Fin 3,U.points j∉range T.points := by
    by_contra! hall
    have hu : range U.points⊆range T.points := by rintro x ⟨j,rfl⟩; exact hall j
    have hr := U.independent.injective.range_eq_range_iff_subset.mpr hu
    exact hdiff (by rw [← Simplex.convexHull_eq_closedInterior,← Simplex.convexHull_eq_closedInterior,← hr])
  obtain ⟨j,hj⟩ := hex
  have hh : F⊆range (U.faceOpposite j).points := by
    rw [Simplex.range_faceOpposite_points]
    intro x hx
    obtain ⟨l,hl⟩ := (hFE hx).2
    refine ⟨l,?_,hl⟩
    change l≠j
    rintro rfl
    exact hj (hl.symm ▸ (hFE hx).1)
  have h₂ (s : Triangle ℝ NVBPlane) (j : Fin 3) : (range (s.faceOpposite j).points).ncard=2 := by
    rw [ncard_range_of_injective (s.faceOpposite j).independent.injective]
    norm_num
  refine ⟨j,(M.facetNeighbors_mem_internal ..).mpr ⟨hnodes,?_⟩⟩
  exact eq_of_subset_of_ncard_le hh ((h₂ U j).le.trans (h₂ T i).ge)

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
