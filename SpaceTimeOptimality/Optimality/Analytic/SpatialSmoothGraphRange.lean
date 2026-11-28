module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphLinearProofsInternal

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The range of the smooth value-gradient graph is a real subspace. -/
noncomputable def spatialSmoothGraphRange (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    Submodule ℝ (SpatialL2 n Ω × SpatialVectorL2 n Ω) where
  carrier := Set.range (spatialSmoothGraph n Ω)
  zero_mem' := ⟨0, spatialSmoothGraph_zero n Ω⟩
  add_mem' := by
    rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    exact ⟨φ + ψ, spatialSmoothGraph_add n Ω φ ψ⟩
  smul_mem' := by
    rintro c _ ⟨φ, rfl⟩
    exact ⟨c • φ, spatialSmoothGraph_smul n Ω c φ⟩

end SpaceTimeOptimality.Optimality
