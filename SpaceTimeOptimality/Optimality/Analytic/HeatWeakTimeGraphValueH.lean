module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphInternal

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The spatial value of a weak-time-graph element as an actual `L²(0,T;H)` class. -/
noncomputable def heatWeakTimeGraphValueHInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatWeakTimeGraphInternal n Ω tEnd) :
    Lp (SpatialL2 n Ω) 2 (volume.restrict (Set.Ioo 0 tEnd.val)) :=
  (spatialH10ValueContinuousInternal n Ω).compLp u.val

end SpaceTimeOptimality.Optimality
