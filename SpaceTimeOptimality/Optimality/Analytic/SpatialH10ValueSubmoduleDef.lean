module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGraphClosedSubmodule
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The real scalar `L²` values admitting a vector `L²` partner in the
actual closure of the smooth value-gradient graph. -/
noncomputable def spatialH10ValueSubmodule
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    Submodule ℝ (SpatialL2 n Ω) where
  carrier := {u | ∃ g : SpatialVectorL2 n Ω,
    (u, g) ∈ spatialSmoothGraphClosure n Ω}
  zero_mem' := by
    refine ⟨0, ?_⟩
    rw [← spatialGraphClosedSubmodule_coe n Ω]
    exact (spatialGraphClosedSubmodule n Ω).zero_mem
  add_mem' := by
    rintro u v ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
    refine ⟨g₁ + g₂, ?_⟩
    rw [← spatialGraphClosedSubmodule_coe n Ω] at hg₁ hg₂ ⊢
    exact (spatialGraphClosedSubmodule n Ω).add_mem hg₁ hg₂
  smul_mem' := by
    rintro c u ⟨g, hg⟩
    refine ⟨c • g, ?_⟩
    rw [← spatialGraphClosedSubmodule_coe n Ω] at hg ⊢
    exact (spatialGraphClosedSubmodule n Ω).smul_mem c hg

end SpaceTimeOptimality.Optimality
