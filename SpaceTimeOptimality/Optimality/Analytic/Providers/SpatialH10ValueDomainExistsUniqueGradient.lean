module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueDomain

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- Each value in the internal closed-graph domain has exactly one vector `L²`
gradient partner in the actual graph closure. -/
theorem spatialH10ValueDomainExistsUniqueGradient
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {u : SpatialH10ValueDomain n Ω} :
    ∃! g : SpatialVectorL2 n Ω,
      (u.val, g) ∈ spatialSmoothGraphClosure n Ω := by
  obtain ⟨g, hg⟩ := u.property
  refine ⟨g, hg, ?_⟩
  intro g' hg'
  exact (spatialSmoothGraphClosure_gradient_unique n Ω u.val g' g hg' hg)

end SpaceTimeOptimality.Optimality.Provider
