module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeTraceInternal
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Comp

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The pointwise Hilbert-triple energy identity for a differentiable
`V`-valued time function, using the actual `V → H → V*` pivot. -/
theorem heatSmoothValue_energy_hasDerivAt
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : ℝ → SpatialH10 n Ω) (du : SpatialH10 n Ω) (t : ℝ)
    (hu : HasDerivAt u du t) :
    HasDerivAt
      (fun s => ‖(spatialH10ValueContinuousInternal n Ω) (u s)‖ ^ 2)
      (2 * (show SpatialH10 n Ω →L[ℝ] ℝ from
        spatialGelfandPivotCLMInternal n Ω
          ((spatialH10ValueContinuousInternal n Ω) (u t))) du) t := by
  let L := spatialH10ValueContinuousInternal n Ω
  have hval : HasDerivAt (fun s => L (u s)) (L du) t := by
    simpa only [Function.comp_def] using
      (L.hasFDerivAt.comp_hasDerivAt t hu)
  have hnorm := hval.norm_sq
  have hpivot :
      (show SpatialH10 n Ω →L[ℝ] ℝ from
        spatialGelfandPivotCLMInternal n Ω (L (u t))) du =
      inner ℝ (L (u t)) (L du) := by
    rw [spatialGelfandPivotCLMInternal_apply_apply]
    exact congrArg (inner ℝ (L (u t)))
      (spatialH10ValueContinuousInternal_apply n Ω du).symm
  simpa only [L, hpivot] using hnorm

end SpaceTimeOptimality.Optimality
