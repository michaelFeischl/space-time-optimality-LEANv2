module
public import SpaceTimeOptimality.Optimality.Analytic.HeatBochnerH1VDualFTCPairs
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeDerivativeInternal
@[expose] public section
open TopologicalSpace MeasureTheory Set
namespace SpaceTimeOptimality.Optimality

/-- The source ambient X element: one L²(V) class and its same-value H¹(V*) FTC pair. -/
noncomputable def HeatAmbientXFTCIntersection
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) : Type :=
  {p : HeatTimeL2V n Ω tEnd × HeatBochnerH1VDualFTCPairs n Ω tEnd //
    p.2.val.1 = heatTimePivotLpInternal n Ω tEnd p.1}

end SpaceTimeOptimality.Optimality
