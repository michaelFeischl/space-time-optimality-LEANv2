module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeL2V

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The canonical `L²(V)` normed group on the time alias. -/
@[instance_reducible, instance] noncomputable def instNormedAddCommGroupHeatTimeL2VInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    NormedAddCommGroup (HeatTimeL2V n Ω tEnd) := by
  unfold HeatTimeL2V
  infer_instance

end SpaceTimeOptimality.Optimality
