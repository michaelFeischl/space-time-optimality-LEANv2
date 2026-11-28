module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphLinearInternal

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The value-only weak-time graph is a submodule of the actual time `L²(V)`
carrier; its membership predicate is exactly existence of a weak derivative. -/
noncomputable def heatWeakTimeGraphValuesSubmoduleInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    Submodule ℝ (HeatTimeL2V n Ω tEnd) where
  carrier := {u | ∃ du : HeatTimeL2VDual n Ω tEnd,
    HasHeatWeakTimeDerivativeInternal n Ω tEnd u du}
  zero_mem' := ⟨0, hasHeatWeakTimeDerivativeInternal_zero n Ω tEnd⟩
  add_mem' := by
    intro u v hu hv
    obtain ⟨du, hdu⟩ := hu
    obtain ⟨dv, hdv⟩ := hv
    exact ⟨du + dv, hasHeatWeakTimeDerivativeInternal_add n Ω tEnd hdu hdv⟩
  smul_mem' := by
    intro a u hu
    obtain ⟨du, hdu⟩ := hu
    exact ⟨a • du, hasHeatWeakTimeDerivativeInternal_smul n Ω tEnd a hdu⟩

end SpaceTimeOptimality.Optimality
