module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphAddCommGroupInstance

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The scalar action is inherited from the same value submodule. -/
@[instance_reducible, instance] noncomputable def instModuleHeatWeakTimeGraphInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    Module ℝ (HeatWeakTimeGraphInternal n Ω tEnd) := by
  change Module ℝ (↥(heatWeakTimeGraphValuesSubmoduleInternal n Ω tEnd))
  infer_instance

end SpaceTimeOptimality.Optimality
