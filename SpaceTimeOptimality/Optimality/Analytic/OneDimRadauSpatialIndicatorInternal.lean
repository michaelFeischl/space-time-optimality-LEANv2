module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauPrismResidualInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauFaceJumpOnSlabInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReducedCellGeometryInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimCellInteriorFaceIffGlobal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFaceTimeL2IsometryInternal

/-! The complete local spatial indicator from the heat model on a physical
one-dimensional prism. The summation counts only interior endpoints of this cell. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
  (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
  (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
  (i : Fin Q.time.slabCount) (T : {c : SpatialInterval // c ∈ (Q.spatial i).cells})

/-- On each interior endpoint of the specified spatial cell, the jump is
lifted to the physical product of the slab and its unit point face. -/
noncomputable def oneDimRadauCellFaceTermInternal (h H : ℝ)
    (x : {y : ℝ // y ∈ (Q.spatial i).cellInteriorFaceCoordinates T}) : ℝ :=
  let hx := ((oneDimCellInteriorFaceCoordinates_iff_global_internal domain rootCount _ T x.val).mp x.property).1
  let j := oneDimRadauFaceJumpOnSlabInternal domain rootCount tEnd Q p k u i ⟨x.val, hx⟩
  let E := Q.time.endpointComplementProjection i k.val ℝ
  let lift := oneDimFaceTimeL2IsometryInternal Q.time i x.val
  h * ‖lift j‖^2 + (H - h) * ‖lift (E j)‖^2

/-- The source's four nonnegative contributions use the physical lengths of
the leaf and its unique reduced ancestor, the raw cell residual, and the
orthogonal complement of the degree-k polynomials vanishing at the right cut. -/
noncomputable def oneDimRadauSpatialIndicatorSqInternal
    (load : Lp (SpatialL2 ⟨1, by decide⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))) :
    NNReal := by
  classical
  let h := T.val.right - T.val.left
  let C := Q.reducedCellInternal i T
  let H := C.val.right - C.val.left
  let r := oneDimRadauPrismResidualInternal domain rootCount tEnd Q p k u i T load
  let E := Q.time.endpointComplementProjection i k.val (Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell))
  let J := oneDimRadauCellFaceTermInternal domain rootCount tEnd Q p k u i T h H
  have hh : 0 ≤ h := sub_nonneg.mpr T.val.left_lt_right.le
  have hle : h ≤ H := Q.length_le_reducedCellInternal i T
  have hsq : 0 ≤ H^2 - h^2 := sub_nonneg.mpr (pow_le_pow_left₀ hh hle 2)
  refine ⟨h^2 * ‖r‖^2 + (H^2 - h^2) * ‖E r‖^2 + ∑ x, J x, ?_⟩
  apply add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hsq (sq_nonneg _)))
  apply Finset.sum_nonneg
  intro x _
  exact add_nonneg (mul_nonneg hh (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _))

/-- Expanding both face lifts gives the equivalent unit-mass scalar formula
in the heat model. The cell and reduced scales are the actual physical volumes. -/
theorem oneDimRadauSpatialIndicatorSqInternal_eq
    (load : Lp (SpatialL2 ⟨1, by decide⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))) :
    let h := (volume T.val.oneDimClosedCell).toReal
    let H := (volume (Q.reducedCellInternal i T).val.oneDimClosedCell).toReal
    let r := oneDimRadauPrismResidualInternal domain rootCount tEnd Q p k u i T load
    let E := Q.time.endpointComplementProjection i k.val (Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell))
    let J := fun x : {y : ℝ // y ∈ (Q.spatial i).cellInteriorFaceCoordinates T} =>
      oneDimRadauFaceJumpOnSlabInternal domain rootCount tEnd Q p k u i
        ⟨x.val, ((oneDimCellInteriorFaceCoordinates_iff_global_internal domain rootCount _ T x.val).mp x.property).1⟩
    (oneDimRadauSpatialIndicatorSqInternal domain rootCount tEnd Q p k u i T load).val =
      h^2 * ‖r‖^2 + (H^2-h^2) * ‖E r‖^2 +
      ∑ x, (h * ‖J x‖^2 + (H-h) * ‖Q.time.endpointComplementProjection i k.val ℝ (J x)‖^2) := by
  simp only [oneDimRadauSpatialIndicatorSqInternal, oneDimRadauCellFaceTermInternal,
    SpatialInterval.oneDimClosedCell_volume_toReal, LinearIsometry.norm_map]

end SpaceTimeOptimality.Optimality
