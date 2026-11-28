module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetHalfPlaneInternal

/-! Uniqueness of a conforming physical cell containing a set with nonempty interior. -/

public section

open Set MeasureTheory Affine TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem PlaneNVBMeshV2.cell_containers_eq_internal {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (D : PlaneNVBMeshV2 Ω r a) (C : Set NVBPlane) (hC : (interior C).Nonempty)
    (m n : Fin D.val.leafNodes.length)
    (hm : C⊆(a.nodeTriangle (D.val.leafNodes.get m)).triangle.closedInterior)
    (hn : C⊆(a.nodeTriangle (D.val.leafNodes.get n)).triangle.closedInterior) : m=n := by
  by_contra he
  let t := a.nodeTriangle (D.val.leafNodes.get m)
  let u := a.nodeTriangle (D.val.leafNodes.get n)
  obtain ⟨hc,hf⟩ := D.property _ (List.get_mem ..) _ (List.get_mem ..)
    (fun e => he (D.val.leafNodes_nodup.get_inj_iff.mp e))
  change t.triangle.closedInterior≠u.triangle.closedInterior at hc
  change t.triangle.closedInterior∩u.triangle.closedInterior=convexHull ℝ (range t.triangle.points∩range u.triangle.points) at hf
  have hmiss : ¬range t.triangle.points⊆range u.triangle.points := by
    intro h
    exact hc (by rw [← Simplex.convexHull_eq_closedInterior,← Simplex.convexHull_eq_closedInterior,
      t.triangle.independent.injective.range_eq_range_iff_subset.mpr h])
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := not_subset.mp hmiss
  have hz : range t.triangle.points∩range u.triangle.points⊆{x | t.facetBasisInternal.coord k x=0} := by
    rintro _ ⟨⟨l,rfl⟩,hl⟩
    have hne : k≠l := fun e => hk (e ▸ hl)
    exact (t.facetBasisInternal.coord_apply k l).trans (if_neg hne)
  obtain ⟨x,hx⟩ := hC
  have h0 := convexHull_min hz ((convex_singleton (0:ℝ)).affine_preimage (t.facetBasisInternal.coord k))
    (hf ▸ (show x∈t.triangle.closedInterior∩u.triangle.closedInterior from ⟨hm (interior_subset hx),hn (interior_subset hx)⟩))
  have hpos := interior_mono hm hx
  change x∈interior t.triangle.closedInterior at hpos
  rw [← Simplex.convexHull_eq_closedInterior] at hpos
  change x∈interior (convexHull ℝ (range t.facetBasisInternal)) at hpos
  rw [AffineBasis.interior_convexHull] at hpos
  exact (hpos k).ne' h0

end SpaceTimeOptimality.Optimality
