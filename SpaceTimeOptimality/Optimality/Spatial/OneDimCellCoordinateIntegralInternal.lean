module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellVolume
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFERepresentativeAE
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Integration along the unique coordinate of a physical one-dimensional
Euclidean cell. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

private def oneDimCellCoordinateEquivInternal : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans
    (MeasurableEquiv.toLp 2 ((Fin 1) → ℝ))

private theorem oneDimCellCoordinateEquivInternal_apply (t : ℝ) :
    oneDimCellCoordinateEquivInternal t =
      (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1)) := by
  ext i
  fin_cases i
  rfl

private theorem oneDimCellCoordinateEquivInternal_preserving :
    MeasurePreserving oneDimCellCoordinateEquivInternal volume volume :=
  (PiLp.volume_preserving_toLp (ι := Fin 1)).comp
    (volume_preserving_funUnique (Fin 1) ℝ).symm

/-- Exact coordinate integration on a physical closed spatial cell, for any
integrand. -/
theorem SpatialInterval.integral_coordinate_closedCell_eq_interval
    (T : SpatialInterval) (f : ℝ → ℝ) :
    (∫ x in T.oneDimClosedCell, f (x 0) ∂volume) =
      ∫ t in T.left..T.right, f t := by
  have hpre : oneDimCellCoordinateEquivInternal ⁻¹' T.oneDimClosedCell =
      Icc T.left T.right := by
    ext t
    simp [SpatialInterval.oneDimClosedCell, oneDimCellCoordinateEquivInternal_apply,
      EuclideanSpace.single]
  have h := oneDimCellCoordinateEquivInternal_preserving.setIntegral_preimage_emb
    oneDimCellCoordinateEquivInternal.measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin 1) => f (x 0)) T.oneDimClosedCell
  rw [hpre] at h
  simp [oneDimCellCoordinateEquivInternal_apply, EuclideanSpace.single] at h
  rw [intervalIntegral.integral_of_le T.left_lt_right.le,
    ← integral_Icc_eq_integral_Ioc]
  exact h.symm

/-- Endpoint-null sets let one integrate the same coordinate function over
the strict cell interior. -/
theorem SpatialInterval.integral_coordinate_openCell_eq_interval
    (T : SpatialInterval) (f : ℝ → ℝ) :
    (∫ x in {x : EuclideanSpace ℝ (Fin 1) |
        T.left < x 0 ∧ x 0 < T.right}, f (x 0) ∂volume) =
      ∫ t in T.left..T.right, f t := by
  rw [Measure.restrict_congr_set (oneDimFE_openCell_ae_eq_closedCell T)]
  exact T.integral_coordinate_closedCell_eq_interval f

end SpaceTimeOptimality.Optimality
