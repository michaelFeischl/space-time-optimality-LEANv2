module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Dual
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The source Bochner space `L²(0,tEnd;V*)`, using Lebesgue measure on the
open time interval and the real continuous dual of spatial `H₀¹(Ω)`. -/
@[expose] def HeatTimeL2VDual
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded
      (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) : Type := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  exact (Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Set.Ioo 0 tEnd.val)) : Type)

end SpaceTimeOptimality.Optimality
