module
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeL2VDual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open TopologicalSpace MeasureTheory Set
open scoped Interval

namespace SpaceTimeOptimality.Optimality

/-- Finite-interval Bochner H¹(V*) as L² value/derivative pairs with an exact FTC representative. -/
noncomputable def HeatBochnerH1VDualFTCPairs
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) : Type := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : CompleteSpace (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  exact {p : HeatTimeL2VDual n Ω tEnd × HeatTimeL2VDual n Ω tEnd //
    ∃ G : ℝ → SpatialH10Dual n Ω,
      ContinuousOn G (Icc (0 : ℝ) tEnd.val) ∧
      (G =ᵐ[volume.restrict (Ioo 0 tEnd.val)]
        (show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from p.1)) ∧
      ∀ s ∈ Icc (0 : ℝ) tEnd.val, ∀ t ∈ Icc (0 : ℝ) tEnd.val,
        G t - G s = ∫ x in s..t,
          ((show Lp (SpatialH10Dual n Ω) 2
            (volume.restrict (Ioo 0 tEnd.val)) from p.2) x)}

end SpaceTimeOptimality.Optimality
