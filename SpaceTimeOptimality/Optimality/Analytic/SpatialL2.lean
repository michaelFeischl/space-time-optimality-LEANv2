module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Real square-integrable functions on the open spatial domain. -/
@[expose] def SpatialL2 (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) : Type :=
  Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n.val))))

end SpaceTimeOptimality.Optimality
