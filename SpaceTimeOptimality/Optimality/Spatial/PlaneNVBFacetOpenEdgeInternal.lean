module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetInteriorInternal
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! Interior facets in the literal relative-open-edge convention. Removing
the endpoints preserves the physical arclength measure. -/

public section

open Set Filter MeasureTheory Affine TopologicalSpace
open scoped Topology

namespace SpaceTimeOptimality.Optimality

private theorem local_halfPlane_on_open_edge (t : TwoDimNVBTriangle) (i : Fin 3)
    (v : Fin 2 → NVBPlane) (hv : range v=range (t.triangle.faceOpposite i).points)
    {y : NVBPlane} (hy : y∈openSegment ℝ (v 0) (v 1)) :
    ∀ᶠ x in 𝓝 y, x∈t.triangle.closedInterior ↔ 0≤t.facetBasisInternal.coord i x := by
  rw [openSegment_eq_image_lineMap] at hy
  obtain ⟨s,hs,rfl⟩ := hy
  let b := t.facetBasisInternal
  have allpos (j : Fin 3) (hj : j≠i) : 0<b.coord j (AffineMap.lineMap (v 0) (v 1) s) := by
    have hr : range v=t.triangle.points '' ({i}ᶜ : Set (Fin 3)) := hv.trans (t.triangle.range_faceOpposite_points i)
    have hnn (l : Fin 2) : 0≤b.coord j (v l) := by
      obtain ⟨m,_,hm⟩ := hr ▸ (mem_range_self l : v l∈range v)
      rw [← hm]
      change 0≤b.coord j (b m)
      rw [b.coord_apply]
      split_ifs <;> norm_num
    have hm : t.triangle.points j∈range v := hr ▸ (show t.triangle.points j∈t.triangle.points '' ({i}ᶜ : Set (Fin 3)) from ⟨j,hj,rfl⟩)
    obtain ⟨l,hl⟩ := hm
    have hon : b.coord j (v l)=1 := hl ▸ (b.coord_apply j j).trans (ite_eq_left rfl)
    rw [(b.coord j).apply_lineMap,AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul]
    fin_cases l
    · change b.coord j (v 0)=1 at hon
      rw [hon,mul_one]
      exact add_pos_of_pos_of_nonneg (sub_pos.mpr hs.2) (mul_nonneg hs.1.le (hnn 1))
    · change b.coord j (v 1)=1 at hon
      rw [hon,mul_one]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2.le) (hnn 0)) hs.1
  have he (j : Fin 3) : ∀ᶠ x in 𝓝 (AffineMap.lineMap (v 0) (v 1) s),j≠i → 0<b.coord j x := by
    by_cases h : j=i
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    exact ((continuous_barycentric_coord b j).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds (allpos j h))).mono fun _ hx _ => hx
  filter_upwards [eventually_all.mpr he] with x hx
  have heq : t.triangle.closedInterior={z | ∀ j,0≤b.coord j z} :=
    t.triangle.convexHull_eq_closedInterior.symm.trans b.convexHull_eq_nonneg_coord
  rw [heq]
  refine ⟨fun h => h i,fun hi j => ?_⟩
  by_cases hj : j=i
  · exact hj ▸ hi
  · exact (hx j hj).le

theorem PlaneNVBMeshV2.facetNeighbors_nonempty_iff_openEdge_subset_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBMeshV2 Ω r a)
    (n : Fin M.val.leafNodes.length) (i : Fin 3) :
    let F := (a.nodeTriangle (M.val.leafNodes.get n)).triangle.faceOpposite i
    (M.facetNeighborsInternal n i).Nonempty ↔ openSegment ℝ (F.points 0) (F.points 1)⊆Ω := by
  intro F
  let t := a.nodeTriangle (M.val.leafNodes.get n)
  constructor
  · rintro ⟨s,hs⟩ y hy
    let u := a.nodeTriangle (M.val.leafNodes.get s.1)
    have he := ((M.facetNeighbors_mem_internal ..).mp hs).2
    have hn := t.facet_opposite_vertex_negative_internal u i s.2 he (M.facetNeighbors_intersection_internal n i s hs).1
    rw [a.property.2.1,a.closed_root_cells_eq_closure_domain,← M.val.leafNodes_closed_cells_cover,mem_interior_iff_mem_nhds]
    filter_upwards [local_halfPlane_on_open_edge t i F.points rfl hy,local_halfPlane_on_open_edge u s.2 F.points he hy] with z hz hu
    by_cases h : 0≤t.facetBasisInternal.coord i z
    · exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨List.get_mem _ n,hz.mpr h⟩⟩
    · apply mem_iUnion.mpr
      refine ⟨_,mem_iUnion.mpr ⟨List.get_mem _ s.1,hu.mpr ?_⟩⟩
      rw [t.facet_coord_proportional_internal u i s.2 he]
      exact mul_nonneg_of_nonpos_of_nonpos hn.le (le_of_not_ge h)
  · intro h
    apply (M.facetNeighbors_nonempty_iff_centroid_mem_internal n i).mpr
    apply h
    change Finset.univ.centroid ℝ F.points∈_
    rw [Finset.centroid_pair_fin]
    exact midpoint_mem_openSegment _ _

theorem TwoDimNVBTriangle.facet_measure_openEdge_internal (t : TwoDimNVBTriangle) (i : Fin 3) :
    let F := t.triangle.faceOpposite i
    (μH[1]).restrict F.closedInterior=(μH[1]).restrict (openSegment ℝ (F.points 0) (F.points 1)) := by
  intro F
  letI := Measure.nullSingletonClass_hausdorff NVBPlane (show (0:ℝ)<1 from zero_lt_one)
  apply Measure.restrict_congr_set
  rw [t.facet_closedInterior_eq_segment_internal,← insert_endpoints_openSegment]
  exact (insert_ae_eq_self _ _).trans (insert_ae_eq_self _ _)

end SpaceTimeOptimality.Optimality
