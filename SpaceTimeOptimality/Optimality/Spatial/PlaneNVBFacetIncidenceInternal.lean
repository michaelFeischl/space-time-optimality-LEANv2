module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2CountInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetNeighbors
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetMeasureInternal
public import Mathlib.Data.Set.Card

/-! Incidence of physical full edges on an arbitrary conforming V2
leaf triangulation, using every facet of every leaf. -/

@[expose] public section

open Set Affine Classical

namespace SpaceTimeOptimality.Optimality

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

namespace PlaneNVBMeshV2

theorem facetNeighbors_mem_internal (M : PlaneNVBMeshV2 Ω r a) (n : Fin M.val.leafNodes.length) (i : Fin 3)
    (k : Fin M.val.leafNodes.length × Fin 3) :
    k∈M.facetNeighborsInternal n i ↔ M.val.leafNodes.get n≠M.val.leafNodes.get k.1 ∧
      range (((a.nodeTriangle (M.val.leafNodes.get n)).triangle.faceOpposite i).points)=
      range (((a.nodeTriangle (M.val.leafNodes.get k.1)).triangle.faceOpposite k.2).points) := by
  simp [facetNeighborsInternal]

/-- Two matching listed facets are exactly the whole intersection of the
actual triangles. Physical conformity rules out a third shared vertex. -/
theorem facetNeighbors_intersection_internal (M : PlaneNVBMeshV2 Ω r a) (n : Fin M.val.leafNodes.length) (i : Fin 3)
    (k : Fin M.val.leafNodes.length × Fin 3) (hk : k∈M.facetNeighborsInternal n i) :
    let t := (a.nodeTriangle (M.val.leafNodes.get n)).triangle
    let u := (a.nodeTriangle (M.val.leafNodes.get k.1)).triangle
    t.closedInterior∩u.closedInterior=(t.faceOpposite i).closedInterior ∧
      (t.faceOpposite i).closedInterior=(u.faceOpposite k.2).closedInterior := by
  intro t u
  obtain ⟨hne,hmatch⟩ := (M.facetNeighbors_mem_internal n i k).mp hk
  obtain ⟨hneq,hface⟩ := M.property _ (List.get_mem ..) _ (List.get_mem ..) hne
  let E := range t.points∩range u.points
  let F := range (t.faceOpposite i).points
  have hsub (s : Triangle ℝ NVBPlane) (j : Fin 3) : range (s.faceOpposite j).points⊆range s.points := by
    rw [Simplex.range_faceOpposite_points]
    exact image_subset_range _ _
  have hFE : F⊆E := subset_inter (hsub t i) ((show F=range (u.faceOpposite k.2).points from hmatch) ▸ hsub u k.2)
  have hproper : E⊂range t.points := by
    apply ssubset_iff_subset_ne.mpr
    refine ⟨inter_subset_left,?_⟩
    intro h
    have htu : range t.points⊆range u.points := h ▸ inter_subset_right
    have hr := t.independent.injective.range_eq_range_iff_subset.mpr htu
    exact hneq (by rw [← Simplex.convexHull_eq_closedInterior,← Simplex.convexHull_eq_closedInterior,hr])
  have hcard := ncard_lt_ncard hproper
  have h3 : (range t.points).ncard=3 := by rw [ncard_range_of_injective t.independent.injective]; norm_num
  have h2 : F.ncard=2 := by rw [ncard_range_of_injective (t.faceOpposite i).independent.injective]; norm_num
  have hEq : F=E := eq_of_subset_of_ncard_le hFE (by omega)
  refine ⟨hface.trans ?_,?_⟩
  · change convexHull ℝ E=_
    rw [← hEq]
    exact (t.faceOpposite i).convexHull_eq_closedInterior
  · rw [← Simplex.convexHull_eq_closedInterior,← Simplex.convexHull_eq_closedInterior,hmatch]

end PlaneNVBMeshV2
end SpaceTimeOptimality.Optimality
