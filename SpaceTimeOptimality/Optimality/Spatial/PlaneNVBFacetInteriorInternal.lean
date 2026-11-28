module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetOwnerUniqueInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetContainingCellInternal

/-! The geometric interior-edge test for a planar NVB mesh. An edge has
a neighbor precisely when its midpoint belongs to the open source domain. -/

public section

open Set Filter Affine Classical
open scoped Topology

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

theorem facetNeighbors_nonempty_iff_centroid_mem_internal (M : PlaneNVBMeshV2 Ω r a)
    (n : Fin M.val.leafNodes.length) (i : Fin 3) :
    (M.facetNeighborsInternal n i).Nonempty ↔ (a.nodeTriangle (M.val.leafNodes.get n)).triangle.faceOppositeCentroid i∈Ω := by
  let T := fun k : Fin M.val.leafNodes.length => a.nodeTriangle (M.val.leafNodes.get k)
  let t := T n
  let z := (t.triangle.faceOpposite i).centroid
  let U := ⋃ k : Fin M.val.leafNodes.length,(T k).triangle.closedInterior
  have hcov : U=closure Ω := by
    rw [← M.val.leafNodes_closed_cells_cover]
    ext x
    simp only [U,T,mem_iUnion,exists_prop]
    constructor
    · rintro ⟨k,h⟩
      exact ⟨_,List.get_mem _ k,h⟩
    · rintro ⟨v,hv,h⟩
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hv
      exact ⟨k,h⟩
  have hΩ : interior U=Ω := by
    rw [hcov,← a.closed_root_cells_eq_closure_domain]
    exact a.property.2.1.symm
  change _ ↔ z∈Ω
  constructor
  · rintro ⟨k,hk⟩
    let u := T k.1
    have he := ((M.facetNeighbors_mem_internal ..).mp hk).2
    have hc : z=(u.triangle.faceOpposite k.2).centroid := Simplex.centroid_eq_of_range_eq he
    have hneg := t.facet_opposite_vertex_negative_internal u i k.2 he (M.facetNeighbors_intersection_internal n i k hk).1
    have hnormal : ∀ᶠ x in 𝓝 z,x∈u.triangle.closedInterior ↔ 0≤u.facetBasisInternal.coord k.2 x := hc ▸ u.facetHalfPlane_eventually_internal k.2
    rw [← hΩ,mem_interior_iff_mem_nhds]
    filter_upwards [t.facetHalfPlane_eventually_internal i,hnormal] with x h₁ h₂
    by_cases h : 0≤t.facetBasisInternal.coord i x
    · exact mem_iUnion.mpr ⟨n,h₁.mpr h⟩
    · apply mem_iUnion.mpr
      refine ⟨k.1,h₂.mpr ?_⟩
      rw [t.facet_coord_proportional_internal u i k.2 he]
      exact mul_nonneg_of_nonpos_of_nonpos hneg.le (le_of_not_ge h)
  · intro hz
    by_contra hnone
    have havoid (m : Fin M.val.leafNodes.length) : ∀ᶠ x in 𝓝 z, m≠n → x∉(T m).triangle.closedInterior := by
      by_cases hm : m=n
      · exact Eventually.of_forall fun _ h => (h hm).elim
      have hnot : z∉(T m).triangle.closedInterior := by
        intro h
        obtain ⟨j,hj⟩ := M.facetNeighbors_of_centroid_mem_internal n m (Ne.symm hm) i h
        exact hnone ⟨(m,j),hj⟩
      have hev : ∀ᶠ x in 𝓝 z,x∉(T m).triangle.closedInterior := (T m).triangle.isClosed_closedInterior.isOpen_compl.mem_nhds hnot
      exact hev.mono fun _ h _ => h
    have hU : U∈𝓝 z := mem_interior_iff_mem_nhds.mp (hΩ.symm ▸ hz)
    have hs : z∈interior t.triangle.closedInterior := by
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [hU,eventually_all.mpr havoid] with x hx ha
      obtain ⟨m,hm⟩ := mem_iUnion.mp hx
      by_cases he : m=n
      · subst m
        exact hm
      · exact (ha m he hm).elim
    rw [← t.triangle.convexHull_eq_closedInterior] at hs
    change z∈interior (convexHull ℝ (range t.facetBasisInternal)) at hs
    rw [AffineBasis.interior_convexHull] at hs
    have hbad := hs i
    rw [t.facetBasis_coord_centroid_internal,ite_eq_left rfl] at hbad
    exact (lt_irrefl _ hbad)

theorem facetNeighbors_card_internal (M : PlaneNVBMeshV2 Ω r a) (n : Fin M.val.leafNodes.length) (i : Fin 3) :
    (M.facetNeighborsInternal n i).card=
      if (a.nodeTriangle (M.val.leafNodes.get n)).triangle.faceOppositeCentroid i∈Ω then 1 else 0 := by
  have hle := M.facetNeighbors_card_le_one_internal n i
  split_ifs with h
  · have hpos := Finset.card_pos.mpr ((M.facetNeighbors_nonempty_iff_centroid_mem_internal n i).mpr h)
    omega
  · exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (fun hne => h ((M.facetNeighbors_nonempty_iff_centroid_mem_internal n i).mp hne)))

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
