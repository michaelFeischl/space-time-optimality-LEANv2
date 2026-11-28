module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueSubmodule
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueGradient

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- Membership in the exact value submodule supplies a unique vector `L²`
partner in the smooth graph closure. -/
theorem spatialH10ValueSubmoduleExistsUniqueGradient
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {u : spatialH10ValueSubmodule n Ω} :
    ∃! g : SpatialVectorL2 n Ω,
      (u.val, g) ∈ spatialSmoothGraphClosure n Ω := by
  have hu : ∃ g : SpatialVectorL2 n Ω,
      (u.val, g) ∈ spatialSmoothGraphClosure n Ω := by
    have hu' := u.property
    change u.val ∈ (spatialH10ValueSubmodule n Ω : Set (SpatialL2 n Ω)) at hu'
    rw [spatialH10ValueSubmodule_coe] at hu'
    exact hu'
  obtain ⟨g, hg⟩ := hu
  refine ⟨g, hg, ?_⟩
  intro g' hg'
  exact spatialSmoothGraphClosure_gradient_unique n Ω u.val g' g hg' hg

end SpaceTimeOptimality.Optimality.Provider
