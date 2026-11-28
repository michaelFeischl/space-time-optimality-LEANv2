module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeDerivativeRelation

/-! The literal distributional weak-derivative graph on the actual physical carriers. -/

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The internal graph carrier of spatial `L²(V)` functions admitting a
distributional time derivative in the actual `L²(V*)` carrier. -/
@[reducible] def HeatWeakTimeGraphInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :=
  {u : HeatTimeL2V n Ω tEnd //
    ∃ du : HeatTimeL2VDual n Ω tEnd,
      HasHeatWeakTimeDerivativeInternal n Ω tEnd u du}

end SpaceTimeOptimality.Optimality
