module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeL2V
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeL2VNormedGroupInstance

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Canonical scalar multiplication on the time `L²(V)` alias. -/
@[instance_reducible, instance] noncomputable def instNormedSpaceHeatTimeL2VInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    NormedSpace ℝ (HeatTimeL2V n Ω tEnd) := by
  unfold HeatTimeL2V
  infer_instance

end SpaceTimeOptimality.Optimality
