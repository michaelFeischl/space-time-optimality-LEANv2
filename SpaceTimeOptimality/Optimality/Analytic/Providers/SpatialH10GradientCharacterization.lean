module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Gradient

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- Provider for the unique nominal H₀¹ graph-gradient characterization. -/
theorem spatialH10MemGraphIffEqGradient
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {u : SpatialH10 n Ω} {g : SpatialVectorL2 n Ω} :
    (u.value.val, g) ∈ spatialSmoothGraphClosure n Ω ↔
      g = u.gradient n Ω := by
  constructor
  · intro hg
    exact (Classical.choose_spec (SpatialH10.existsUniqueGradient n Ω u)).2 g hg
  · intro hg
    subst g
    exact (Classical.choose_spec (SpatialH10.existsUniqueGradient n Ω u)).1

end SpaceTimeOptimality.Optimality.Provider
