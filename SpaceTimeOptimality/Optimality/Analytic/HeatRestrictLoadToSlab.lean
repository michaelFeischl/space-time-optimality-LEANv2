module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal

/-!
# Restriction of the global heat load to an actual time slab
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Restrict the actual global `L²(0,T;H)` load class to the open interior
of an actual partition slab. The source's half-open slab has the same
restricted Lebesgue measure. -/
noncomputable def heatRestrictLoadToSlab
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (P : TimePartition tEnd)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (i : Fin P.slabCount) :
    Lp (SpatialL2 n Ω) 2
      (volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ))) := by
  exact MemLp.toLp f
    ((Lp.memLp f).mono_measure
      (heatTimeSlabMeasure_le_global_internal tEnd P i))

end SpaceTimeOptimality.Optimality
