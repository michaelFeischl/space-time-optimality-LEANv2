module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetHalfPlaneInternal

/-! The physical cubic barycentric bubble on a planar triangle. It
vanishes on every face and is bounded below on its contracted interior. -/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

noncomputable def cellBubbleInternal (t : TwoDimNVBTriangle) (x : NVBPlane) : ℝ :=
  ∏ i,t.facetBasisInternal.coord i x

theorem cellBubble_continuous_internal (t : TwoDimNVBTriangle) : Continuous t.cellBubbleInternal :=
  continuous_finsetProd _ fun i _ => continuous_barycentric_coord t.facetBasisInternal i

private theorem coord_nonneg (t : TwoDimNVBTriangle) (x : NVBPlane) (hx : x∈t.triangle.closedInterior) :
    ∀ i,0≤t.facetBasisInternal.coord i x := by
  have hs : t.triangle.closedInterior={y | ∀ i,0≤t.facetBasisInternal.coord i y} :=
    t.triangle.convexHull_eq_closedInterior.symm.trans t.facetBasisInternal.convexHull_eq_nonneg_coord
  rw [hs] at hx
  exact hx

theorem cellBubble_bounds_internal (t : TwoDimNVBTriangle) (x : NVBPlane) (hx : x∈t.triangle.closedInterior) :
    0≤t.cellBubbleInternal x ∧ t.cellBubbleInternal x≤1 := by
  have hn := coord_nonneg t x hx
  have hle (i) : t.facetBasisInternal.coord i x≤1 :=
    (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans_eq (t.facetBasisInternal.sum_coord_apply_eq_one x)
  refine ⟨Finset.prod_nonneg (fun i _ => hn i),?_⟩
  exact (Finset.prod_le_prod₀ (fun i _ => hn i) (fun i _ => hle i)).trans_eq (by simp)

theorem cellBubble_zero_on_face_internal (t : TwoDimNVBTriangle) (i : Fin 3) (x : NVBPlane)
    (hx : x∈(t.triangle.faceOpposite i).closedInterior) : t.cellBubbleInternal x=0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (t.facetBasis_coord_face_internal i x hx)

theorem cellBubble_centroidContraction_internal (t : TwoDimNVBTriangle) (x : NVBPlane)
    (hx : x∈t.triangle.closedInterior) (s : ℝ) (hs : 0≤s) (hhalf : s≤1/2) :
    let y := AffineMap.lineMap t.triangle.centroid x s
    y∈t.triangle.closedInterior ∧ (1:ℝ)/216≤t.cellBubbleInternal y := by
  intro y
  have hn := coord_nonneg t x hx
  have hb (i : Fin 3) : (1:ℝ)/6≤t.facetBasisInternal.coord i y := by
    have hc : t.facetBasisInternal.coord i t.triangle.centroid=1/3 := by
      change t.facetBasisInternal.coord i (Finset.univ.centroid ℝ t.facetBasisInternal)=_
      rw [t.facetBasisInternal.coord_apply_centroid (Finset.mem_univ i)]
      norm_num
    rw [show t.facetBasisInternal.coord i y=_ from (t.facetBasisInternal.coord i).apply_lineMap t.triangle.centroid x s,
      AffineMap.lineMap_apply_ring,hc]
    linarith only [hhalf,mul_nonneg hs (hn i)]
  have hy : y∈t.triangle.closedInterior := by
    rw [← t.triangle.convexHull_eq_closedInterior]
    change y∈convexHull ℝ (range t.facetBasisInternal)
    rw [t.facetBasisInternal.convexHull_eq_nonneg_coord]
    exact fun i => (by norm_num : (0:ℝ)≤1/6).trans (hb i)
  have he : (∏ _ : Fin 3,(1:ℝ)/6)≤t.cellBubbleInternal y := Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => hb i)
  exact ⟨hy,(by norm_num : (1:ℝ)/216=∏ _ : Fin 3,(1:ℝ)/6).le.trans he⟩

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
