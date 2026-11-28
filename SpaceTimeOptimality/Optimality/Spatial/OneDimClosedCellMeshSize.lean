module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellVolume
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The source's volume-to-the-power-`1/n` size is exactly the Radau
diameter size on a one-dimensional physical cell. -/
theorem SpatialInterval.oneDimClosedCell_volume_rpow_eq_diam
    (I : SpatialInterval) :
    ((volume I.oneDimClosedCell).toReal) ^ (1 / (1 : ℝ)) =
      Metric.diam I.oneDimClosedCell := by
  simpa using I.oneDimClosedCell_size_eq

end SpaceTimeOptimality.Optimality
