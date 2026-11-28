module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreFacetJumpZeroInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetOppositeNormalsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubbleCoordinateInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellRestrictionInternal

/-! Physical normal and flux transfer from a coarse NVB edge to a fine
interior edge contained in it. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace Affine
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

/-- A true fine facet lying in a coarse facet, with the whole fine
triangle inside the coarse triangle, has the same outward unit normal. -/
theorem TwoDimNVBTriangle.facetOutwardNormal_eq_of_nestedFacet_internal
    (fine coarse : TwoDimNVBTriangle) (i d : Fin 3)
    (hcell : fine.triangle.closedInterior ⊆ coarse.triangle.closedInterior)
    (hface : (fine.triangle.faceOpposite i).closedInterior ⊆
      (coarse.triangle.faceOpposite d).closedInterior) :
    fine.facetOutwardNormalInternal i = coarse.facetOutwardNormalInternal d := by
  let c := coarse.facetBasisInternal.coord d (fine.triangle.points i)
  have hc : 0≤c :=
    (coarse.facetBubble_coord_bounds_internal
      (hcell (fine.triangle.point_mem_closedInterior i)) d).1
  have hcoord : coarse.facetBasisInternal.coord d =
      c • fine.facetBasisInternal.coord i := by
    apply AffineMap.ext_on (fine.triangle.affineSpan_eq_top (by simp [NVBPlane]))
    rintro z ⟨j,rfl⟩
    change _=c*fine.facetBasisInternal.coord i (fine.facetBasisInternal j)
    rw [fine.facetBasisInternal.coord_apply]
    by_cases hj : i=j
    · subst j
      simp [c]
    · have hmem : fine.triangle.points j∈(fine.triangle.faceOpposite i).closedInterior := by
        rw [← Simplex.convexHull_eq_closedInterior]
        apply subset_convexHull ℝ _
        rw [Simplex.range_faceOpposite_points]
        exact ⟨j,Ne.symm hj,rfl⟩
      have hz := coarse.facetBasis_coord_face_internal d _ (hface hmem)
      rw [ite_eq_right hj,mul_zero]
      exact hz
  let K := coarse.triangle.height d*c/fine.triangle.height i
  have hK : 0≤K := div_nonneg (mul_nonneg (coarse.triangle.height_pos d).le hc)
    (fine.triangle.height_pos i).le
  have hoff (x : NVBPlane) :
      ⟪x-coarse.triangle.altitudeFoot d,coarse.facetOutwardNormalInternal d⟫_ℝ =
        K*⟪x-fine.triangle.altitudeFoot i,fine.facetOutwardNormalInternal i⟫_ℝ := by
    rw [coarse.facet_normal_signed_coord_internal,fine.facet_normal_signed_coord_internal]
    have h := congrArg (fun f : NVBPlane→ᵃ[ℝ]ℝ => f x) hcoord
    rw [h]
    simp only [smul_apply, smul_eq_mul]
    dsimp only [K,c]
    field_simp [(fine.triangle.height_pos i).ne']
  have he : coarse.facetOutwardNormalInternal d=K • fine.facetOutwardNormalInternal i := by
    apply ext_inner_left ℝ
    intro y
    have h₁ := hoff y
    have h₂ := hoff 0
    simp only [inner_sub_left,zero_sub,inner_neg_left] at h₁ h₂
    rw [real_inner_smul_right]
    linear_combination h₁-h₂
  have hn := congrArg norm he
  rw [coarse.facetOutwardNormal_norm_internal,norm_smul,
    fine.facetOutwardNormal_norm_internal,Real.norm_eq_abs,abs_of_nonneg hK,mul_one] at hn
  rw [he,show K=1 by linarith only [hn],one_smul]

/-- Restricting a polynomial trace from a complete coarse facet to a
contained fine facet leaves the same polynomial evaluation class. -/
theorem planeNVBFacetPolynomialTrace_restrict_internal
    (fine coarse : TwoDimNVBTriangle) (i d : Fin 3)
    (hface : (fine.triangle.faceOpposite i).closedInterior ⊆
      (coarse.triangle.faceOpposite d).closedInterior)
    (q : MvPolynomial (Fin 2) ℝ) :
    planeNVBFacetPolynomialTraceInternal fine i q =
      planeNVBSearchCellRestrictLpInternal
        (Measure.restrict_mono_set (μH[1]) hface) ℝ
        (planeNVBFacetPolynomialTraceInternal coarse d q) := by
  apply Lp.ext
  filter_upwards [planeNVBFacetPolynomialTrace_ae_internal fine i q,
    (planeNVBFacetPolynomialTrace_ae_internal coarse d q).filter_mono
      (ae_mono (Measure.restrict_mono_set (μH[1]) hface)),
    planeNVBSearchCellRestrictLp_ae_internal
      (Measure.restrict_mono_set (μH[1]) hface)
      (planeNVBFacetPolynomialTraceInternal coarse d q)] with x hf hc hr
  exact hf.trans (hc.symm.trans hr.symm)

variable {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

/-- Across distinct coarse parents the genuine fine directed flux jump is
the restriction of the genuine coarse directed flux jump to the contained
physical fine edge. The coarse neighbor is supplied by the proved facet
dichotomy, rather than by an assumed face partition. -/
theorem PlaneNVBMeshV2.coreFEFineFacetJump_restrict_of_coarseFacet_internal
    (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (p : {q : ℕ // 1≤q}) (u : planeNVBConformingFESubmoduleInternal p M)
    (n : Fin N.val.leafNodes.length) (i : Fin 3)
    (k : N.facetNeighborsInternal n i)
    (hmq : M.fineCell_coarseParentInternal N history n ≠
      M.fineCell_coarseParentInternal N history k.val.1) :
    let m := M.fineCell_coarseParentInternal N history n
    let q := M.fineCell_coarseParentInternal N history k.val.1
    ∃ d e : Fin 3, ∃ hk : M.facetNeighborsInternal m d,
      hk.val = (q,e) ∧
      ∃ hface : ((a.nodeTriangle (N.val.leafNodes.get n)).triangle.faceOpposite i).closedInterior ⊆
        ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite d).closedInterior,
        N.facetFluxJumpInternal p n i k (M.coreFEFineLiftInternal N p history u) =
          planeNVBSearchCellRestrictLpInternal
            (Measure.restrict_mono_set (μH[1]) hface) ℝ
            (M.facetFluxJumpInternal p m d hk u) := by
  intro m q
  obtain ⟨d,e,hk,hface,_⟩ :=
    ((M.fineFacet_sameParent_or_coarseFacet_internal N history n i k).resolve_left hmq).2
  let hk' : M.facetNeighborsInternal m d := ⟨(q,e),hk⟩
  refine ⟨d,e,hk',rfl,hface,?_⟩
  let v := M.coreFEFineLiftInternal N p history u
  have h₁ := N.cellPolynomial_eq_of_nestedCell_internal M p n m
    (M.fineCell_coarseParent_contains_internal N history n) v u rfl
  have h₂ := N.cellPolynomial_eq_of_nestedCell_internal M p k.val.1 q
    (M.fineCell_coarseParent_contains_internal N history k.val.1) v u rfl
  have hnormal :
      (a.nodeTriangle (N.val.leafNodes.get n)).facetOutwardNormalInternal i =
        (a.nodeTriangle (M.val.leafNodes.get m)).facetOutwardNormalInternal d :=
    TwoDimNVBTriangle.facetOutwardNormal_eq_of_nestedFacet_internal _ _ i d
      (M.fineCell_coarseParent_contains_internal N history n) hface
  change planeNVBFacetPolynomialTraceInternal (a.nodeTriangle (N.val.leafNodes.get n)) i
      (planeNVBNormalPolynomialLinearInternal
        ((a.nodeTriangle (N.val.leafNodes.get n)).facetOutwardNormalInternal i)
        ((N.cellPolynomialLinear_internal p _ (List.get_mem _ n) v).val -
          (N.cellPolynomialLinear_internal p _ (List.get_mem _ k.val.1) v).val)) =
    planeNVBSearchCellRestrictLpInternal
      (Measure.restrict_mono_set (μH[1]) hface) ℝ
      (planeNVBFacetPolynomialTraceInternal (a.nodeTriangle (M.val.leafNodes.get m)) d
        (planeNVBNormalPolynomialLinearInternal
          ((a.nodeTriangle (M.val.leafNodes.get m)).facetOutwardNormalInternal d)
          ((M.cellPolynomialLinear_internal p _ (List.get_mem _ m) u).val -
            (M.cellPolynomialLinear_internal p _ (List.get_mem _ q) u).val)))
  rw [h₁,h₂,hnormal]
  exact planeNVBFacetPolynomialTrace_restrict_internal _ _ i d hface _

end SpaceTimeOptimality.Optimality
