module
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFaceMeasure
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
@[expose] public section
open MeasureTheory
namespace SpaceTimeOptimality.Optimality
theorem oneDimFaceMeasure_singleton_internal (x : ℝ) :
    oneDimFaceMeasure x {oneDimFacePoint x} = 1 := by
  simp [oneDimFaceMeasure]

end SpaceTimeOptimality.Optimality
