module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalProjectLoadOnSlabWellDefined

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The degree-`≤j` H-valued temporal L² projection of the actual load
on the actual time-partition slab, as its unique polynomial representative. -/
noncomputable def heatTemporalProjectLoadOnSlab
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (P : TimePartition tEnd)
    (j : ℕ)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (i : Fin P.slabCount) : HeatTemporalPolynomialLe n Ω j :=
  Classical.choose (heatTemporalProjectLoadOnSlab_existsUnique n Ω tEnd P j f i)

end SpaceTimeOptimality.Optimality
