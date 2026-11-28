module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphHTraceActualInternal

/-! The continuous H-trace interface, using the established trace theorem. -/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality.Provider

/-- Reuse the existing continuous representative of the same weak graph value.
Implicit parameters allow the interface to assemble this exact result. -/
theorem heatWeakTimeGraphHTraceExistsUnique
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {tEnd : {T : ℝ // 0 < T}}
    {g : HeatWeakTimeGraphInternal n Ω tEnd} :
    ∃! G : C(Icc (0 : ℝ) tEnd.val, SpatialL2 n Ω),
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) tEnd.val)),
        ∀ ht : t ∈ Ioo (0 : ℝ) tEnd.val,
          G ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ =
            (heatWeakTimeGraphValueHInternal n Ω tEnd g) t := by
  exact heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd g

end SpaceTimeOptimality.Optimality.Provider
