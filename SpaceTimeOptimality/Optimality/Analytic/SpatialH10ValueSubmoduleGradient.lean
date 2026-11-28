module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmoduleExistsUniqueGradient

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The unique graph-gradient of a value in the exact closed-graph submodule. -/
noncomputable def spatialH10ValueSubmodule.gradient
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : spatialH10ValueSubmodule n Ω) : SpatialVectorL2 n Ω :=
  Classical.choose (spatialH10ValueSubmodule_existsUniqueGradient n Ω u)

end SpaceTimeOptimality.Optimality
