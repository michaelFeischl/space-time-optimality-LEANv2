module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeTraceInternal
import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatWeakTimeGraphHTraceExistsUnique

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Every genuine weak-time graph value has exactly one continuous H-valued
representative on the entire closed physical time interval. -/
theorem heatWeakTimeGraph_HTrace_existsUnique
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (g : HeatWeakTimeGraphInternal n Ω tEnd) :
    ∃! G : C(Icc (0 : ℝ) tEnd.val, SpatialL2 n Ω),
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) tEnd.val)),
        ∀ ht : t ∈ Ioo (0 : ℝ) tEnd.val,
          G ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ =
            (heatWeakTimeGraphValueHInternal n Ω tEnd g) t :=

by exact SpaceTimeOptimality.Optimality.Provider.heatWeakTimeGraphHTraceExistsUnique

end SpaceTimeOptimality.Optimality

