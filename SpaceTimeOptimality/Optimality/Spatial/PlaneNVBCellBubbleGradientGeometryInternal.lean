module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetOppositeNormalsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalShapeInternal

/-! Barycentric increments and the reconstruction of the physical
operator norm from its three radial derivatives on a triangle. -/

public section

open Set Metric MeasureTheory

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

private theorem vertex_diameter (t : TwoDimNVBTriangle) (i j : Fin 3) :
    dist (t.triangle.points i) (t.triangle.points j) ≤ diam t.triangle.closedInterior := by
  have vert (l : Fin 3) : t.triangle.points l ∈ t.triangle.closedInterior := by
    rw [← t.triangle.convexHull_eq_closedInterior]
    exact subset_convexHull ℝ _ (mem_range_self l)
  exact dist_le_diam_of_mem t.triangle.isCompact_closedInterior.isBounded (vert i) (vert j)

private theorem height_inverse (t : TwoDimNVBTriangle) (i : Fin 3) :
    (t.triangle.height i)⁻¹ ≤ diam t.triangle.closedInterior / (2 * volume.real t.triangle.closedInterior) := by
  have hh := t.triangle.height_pos i
  have ha := t.area_pos_internal
  obtain ⟨j,l,hij,hil,hjl⟩ : ∃ j l : Fin 3,i≠j ∧ i≠l ∧ j≠l := by
    fin_cases i <;> first | exact ⟨1,2,by decide,by decide,by decide⟩ | exact ⟨0,2,by decide,by decide,by decide⟩ | exact ⟨0,1,by decide,by decide,by decide⟩
  have hv := t.triangle.volume_eq_height_mul hij hil hjl
  rw [← t.area_eq_volume_internal] at hv
  apply (le_div_iff₀ (by positivity)).mpr
  rw [hv]
  convert t.vertex_diameter j l using 1
  field_simp [hh.ne']

private theorem coord_step (t : TwoDimNVBTriangle) (i : Fin 3) (x u : NVBPlane) :
    ‖t.facetBasisInternal.coord i (x+u)-t.facetBasisInternal.coord i x‖ ≤
      diam t.triangle.closedInterior / (2 * volume.real t.triangle.closedInterior) * ‖u‖ := by
  let N := t.facetOutwardNormalInternal i
  let H := t.triangle.height i
  let v := t.facetBasisInternal.coord i (x+u)-t.facetBasisInternal.coord i x
  have hh : 0<H := t.triangle.height_pos i
  have h₁ := t.facet_normal_signed_coord_internal i (x+u)
  have h₂ := t.facet_normal_signed_coord_internal i x
  have eqv : inner ℝ u N = -H*v := by
    change inner ℝ (x+u-t.triangle.altitudeFoot i) N = _ at h₁
    rw [show x+u-t.triangle.altitudeFoot i=(x-t.triangle.altitudeFoot i)+u by abel,inner_add_left,h₂] at h₁
    dsimp [H,v,N] at *
    linarith only [h₁]
  have hCS := abs_real_inner_le_norm u N
  rw [eqv,abs_mul,abs_neg,abs_of_pos hh, t.facetOutwardNormal_norm_internal,mul_one] at hCS
  calc
    ‖v‖ ≤ H⁻¹ * ‖u‖ := by
      rw [Real.norm_eq_abs,← div_eq_inv_mul]
      exact (le_div_iff₀ hh).mpr (by linarith only [hCS])
    _ ≤ _ := mul_le_mul_of_nonneg_right (t.height_inverse i) (norm_nonneg _)

theorem cellBubble_clm_radialNorm_internal (t : TwoDimNVBTriangle) (x : NVBPlane) (L : NVBPlane →L[ℝ] ℝ) :
    ‖L‖ ≤ (diam t.triangle.closedInterior / (2 * volume.real t.triangle.closedInterior)) *
      ∑ i, ‖L (x-t.triangle.points i)‖ := by
  let c := diam t.triangle.closedInterior / (2 * volume.real t.triangle.closedInterior)
  have hc : 0≤c := div_nonneg diam_nonneg (mul_nonneg (by norm_num) (measureReal_nonneg))
  apply L.opNorm_le_bound (mul_nonneg hc (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  intro u
  let v i := t.facetBasisInternal.coord i (x+u)-t.facetBasisInternal.coord i x
  have hs : ∑ i,v i=0 := by simp [v,Finset.sum_sub_distrib]
  have hv : ∑ i,v i • t.facetBasisInternal i=u := by
    simp only [v,sub_smul,Finset.sum_sub_distrib,AffineBasis.linear_combination_coord_eq_self]
    abel
  have hrepr : ∑ i,v i • (t.facetBasisInternal i-x)=u := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hs,zero_smul,sub_zero,hv]
  have h (i) : ‖L (v i • (t.facetBasisInternal i-x))‖ ≤ (c*‖u‖)*‖L (x-t.triangle.points i)‖ := by
    rw [map_smul,norm_smul]
    have he : L (t.facetBasisInternal i-x) = -L (x-t.triangle.points i) := by
      rw [← map_neg,neg_sub]; rfl
    rw [he,norm_neg]
    exact mul_le_mul_of_nonneg_right (t.coord_step i x u) (norm_nonneg _)
  calc
    ‖L u‖ = ‖∑ i,L (v i • (t.facetBasisInternal i-x))‖ := by rw [← map_sum,hrepr]
    _ ≤ ∑ i,‖L (v i • (t.facetBasisInternal i-x))‖ := norm_sum_le ..
    _ ≤ ∑ i,(c*‖u‖)*‖L (x-t.triangle.points i)‖ := Finset.sum_le_sum fun i _ => h i
    _ = _ := by rw [← Finset.mul_sum]; ring

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
