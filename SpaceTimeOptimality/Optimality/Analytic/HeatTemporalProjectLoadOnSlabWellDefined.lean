module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRestrictLoadToSlab
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialProjectedRepresentativeInternal
import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatTemporalProjectLoadOnSlabWellDefined

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The actual-slab temporal L² projection of the actual load has exactly
one degree-`≤j` H-valued polynomial representative. -/
theorem heatTemporalProjectLoadOnSlab_existsUnique :
    ∀ (n : {d : ℕ // 0 < d})
      (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
      [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
      (tEnd : {T : ℝ // 0 < T}) (P : TimePartition tEnd)
      (j : ℕ)
      (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val)))
      (i : Fin P.slabCount),
      letI : InnerProductSpace ℝ (SpatialL2 n Ω) := by
        unfold SpatialL2
        infer_instance
      ∃! p : HeatTemporalPolynomialLe n Ω j,
        ∀ q : HeatTemporalPolynomialLe n Ω j,
          inner ℝ
            (heatRestrictLoadToSlab n Ω tEnd P f i -
              p.evalLp (P.cut i.castSucc) (P.cut i.succ))
            (q.evalLp (P.cut i.castSucc) (P.cut i.succ)) = 0 :=

by exact SpaceTimeOptimality.Optimality.Provider.heatTemporalProjectLoadOnSlab_existsUnique

end SpaceTimeOptimality.Optimality

