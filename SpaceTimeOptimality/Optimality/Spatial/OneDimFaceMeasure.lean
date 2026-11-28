module
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFacePoint
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
@[expose] public section
open MeasureTheory
namespace SpaceTimeOptimality.Optimality
noncomputable def oneDimFaceMeasure (x : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 1)) :=
  Measure.dirac (oneDimFacePoint x)
end SpaceTimeOptimality.Optimality
