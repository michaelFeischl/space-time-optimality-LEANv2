module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCell
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Isometry

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Euclidean volume of a closed one-dimensional physical cell is its length. -/
theorem SpatialInterval.oneDimClosedCell_volume (I : SpatialInterval) :
    volume I.oneDimClosedCell = ENNReal.ofReal (I.right - I.left) := by
  let a : Fin 1 → ℝ := fun _ => I.left
  let b : Fin 1 → ℝ := fun _ => I.right
  have hcell : I.oneDimClosedCell = WithLp.ofLp ⁻¹' Set.Icc a b := by
    ext x
    simp [SpatialInterval.oneDimClosedCell, Set.mem_Icc, Pi.le_def, a, b,
      Fin.forall_fin_one]
  rw [hcell, (PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage
    measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp [a, b]

/-- Real-valued volume of a closed one-dimensional cell equals interval length. -/
theorem SpatialInterval.oneDimClosedCell_volume_toReal (I : SpatialInterval) :
    (volume I.oneDimClosedCell).toReal = I.right - I.left := by
  rw [I.oneDimClosedCell_volume]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr I.left_lt_right.le)

/-- Diameter of a closed one-dimensional physical cell is its length. -/
theorem SpatialInterval.oneDimClosedCell_diam (I : SpatialInterval) :
    Metric.diam I.oneDimClosedCell = I.right - I.left := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ := {
    toEquiv := (PiLp.equivOfUnique 2 ℝ (fun (_ : Fin 1) => ℝ)).toEquiv
    isometry_toFun := by
      apply Isometry.of_dist_eq
      intro x y
      change dist (x 0) (y 0) = dist x y
      rw [EuclideanSpace.dist_eq]
      simp only [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
      exact (abs_of_nonneg (dist_nonneg)).symm
  }
  have hcell : I.oneDimClosedCell = e ⁻¹' Set.Icc I.left I.right := by
    ext x
    simp [SpatialInterval.oneDimClosedCell, e]
  rw [hcell, e.diam_preimage (Set.Icc I.left I.right), Real.diam_Icc I.left_lt_right.le]

/-- Volume and diameter give the same one-dimensional mesh size. -/
theorem SpatialInterval.oneDimClosedCell_size_eq (I : SpatialInterval) :
    (volume I.oneDimClosedCell).toReal = Metric.diam I.oneDimClosedCell := by
  rw [I.oneDimClosedCell_volume_toReal, I.oneDimClosedCell_diam]

end SpaceTimeOptimality.Optimality
