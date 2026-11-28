module
public import SpaceTimeOptimality.Optimality.Analytic.HeatBochnerH1VDualFTCPairs

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The explicit Bochner H¹ sum-of-squares norm formula on FTC value/derivative pairs. -/
noncomputable def heatBochnerH1VDualFTCPairsNorm
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (p : HeatBochnerH1VDualFTCPairs n Ω tEnd) : ℝ := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedAddCommGroup (HeatTimeL2VDual n Ω tEnd) := by
    unfold HeatTimeL2VDual
    infer_instance
  exact Real.sqrt ((‖p.val.1‖ : ℝ) ^ 2 + (‖p.val.2‖ : ℝ) ^ 2)

end SpaceTimeOptimality.Optimality
