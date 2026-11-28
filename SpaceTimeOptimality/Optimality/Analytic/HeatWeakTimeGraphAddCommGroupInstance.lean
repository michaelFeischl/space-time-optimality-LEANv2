module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphValuesSubmodule
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphInternal

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The subtype inherits its additive structure from the exact value
submodule, without choosing a second derivative or changing its carrier. -/
@[instance_reducible, instance] noncomputable def instAddCommGroupHeatWeakTimeGraphInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    AddCommGroup (HeatWeakTimeGraphInternal n Ω tEnd) := by
  change AddCommGroup (↥(heatWeakTimeGraphValuesSubmoduleInternal n Ω tEnd))
  infer_instance

end SpaceTimeOptimality.Optimality
