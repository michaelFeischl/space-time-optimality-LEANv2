module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Complete
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The source Bochner space `L²(0,tEnd;V)`, using Lebesgue measure on the
open time interval and the gradient-normed spatial `H₀¹(Ω)`. -/
@[expose] def HeatTimeL2V
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded
      (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) : Type :=
  Lp (SpatialH10 n Ω) 2 (volume.restrict (Set.Ioo 0 tEnd.val))

end SpaceTimeOptimality.Optimality
