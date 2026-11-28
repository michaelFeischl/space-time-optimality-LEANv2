module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmoduleGradient

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- Exact graph membership characterization for the submodule gradient. -/
theorem spatialH10ValueSubmoduleMemGraphIffGradient
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {u : spatialH10ValueSubmodule n Ω}
    {g : SpatialVectorL2 n Ω} :
    (u.val, g) ∈ spatialSmoothGraphClosure n Ω ↔
      g = spatialH10ValueSubmodule.gradient n Ω u := by
  constructor
  · intro hg
    exact (Classical.choose_spec
      (spatialH10ValueSubmodule_existsUniqueGradient n Ω u)).2 g hg
  · intro hg
    subst g
    exact (Classical.choose_spec
      (spatialH10ValueSubmodule_existsUniqueGradient n Ω u)).1

end SpaceTimeOptimality.Optimality.Provider
