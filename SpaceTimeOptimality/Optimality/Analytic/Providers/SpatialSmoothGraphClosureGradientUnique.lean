module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialGraphClosability
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGraphClosedSubmodule

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- Two gradients above one scalar value in the actual closed smooth graph coincide. -/
theorem spatialSmoothGraphClosureGradientUnique
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {u : SpatialL2 n Ω}
    {g₁ g₂ : SpatialVectorL2 n Ω}
    (hg₁ : (u, g₁) ∈ spatialSmoothGraphClosure n Ω := by assumption)
    (hg₂ : (u, g₂) ∈ spatialSmoothGraphClosure n Ω := by assumption) :
    g₁ = g₂ := by
  have hg₁' : (u, g₁) ∈ spatialGraphClosedSubmodule n Ω := by
    change (u, g₁) ∈ (spatialGraphClosedSubmodule n Ω :
      Set (SpatialL2 n Ω × SpatialVectorL2 n Ω))
    rw [spatialGraphClosedSubmodule_coe]
    exact hg₁
  have hg₂' : (u, g₂) ∈ spatialGraphClosedSubmodule n Ω := by
    change (u, g₂) ∈ (spatialGraphClosedSubmodule n Ω :
      Set (SpatialL2 n Ω × SpatialVectorL2 n Ω))
    rw [spatialGraphClosedSubmodule_coe]
    exact hg₂
  have hsub := (spatialGraphClosedSubmodule n Ω).sub_mem hg₁' hg₂'
  have hzero : (0, g₁ - g₂) ∈ spatialSmoothGraphClosure n Ω := by
    rw [← spatialGraphClosedSubmodule_coe]
    change ((u - u), (g₁ - g₂)) ∈
      (spatialGraphClosedSubmodule n Ω :
        Set (SpatialL2 n Ω × SpatialVectorL2 n Ω)) at hsub
    simpa only [sub_self] using hsub
  exact sub_eq_zero.mp (spatialSmoothGraphClosure_gradient_eq_zero n Ω (g₁ - g₂) hzero)

end SpaceTimeOptimality.Optimality.Provider
