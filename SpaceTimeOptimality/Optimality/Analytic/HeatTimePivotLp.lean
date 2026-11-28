module
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeL2V
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeL2VDual
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotCLM
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The canonical pointwise `V → H → V*` pivot applied to an `L²(0,T;V)`
class by Mathlib's representative-safe `compLp` construction. -/
noncomputable def heatTimePivotLpInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatTimeL2V n Ω tEnd) : HeatTimeL2VDual n Ω tEnd := by
  let h := (spatialH10ValueContinuousInternal n Ω).compLp u
  exact (spatialGelfandPivotCLMInternal n Ω).compLp h

end SpaceTimeOptimality.Optimality
