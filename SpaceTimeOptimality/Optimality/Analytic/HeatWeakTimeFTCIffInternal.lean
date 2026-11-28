module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeVDualFTCInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeFTCReverseInternal

public section

open TopologicalSpace MeasureTheory Set
open scoped Interval

namespace SpaceTimeOptimality.Optimality

/-- The actual compact-test time derivative relation is equivalent to a
continuous `V*` representative of the same pivoted value with exact Bochner
integral increments of the same derivative class. -/
theorem heatWeakTimeDerivative_iff_VDualFTC_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatTimeL2V n Ω tEnd) (du : HeatTimeL2VDual n Ω tEnd) :
    HasHeatWeakTimeDerivativeInternal n Ω tEnd u du ↔
      ∃ G : ℝ → SpatialH10Dual n Ω,
        ContinuousOn G (Icc 0 tEnd.val) ∧
        (G =ᵐ[volume.restrict (Ioo 0 tEnd.val)]
          (show Lp (SpatialH10Dual n Ω) 2
            (volume.restrict (Ioo 0 tEnd.val)) from
              heatTimePivotLpInternal n Ω tEnd u)) ∧
        ∀ s ∈ Icc (0 : ℝ) tEnd.val, ∀ t ∈ Icc (0 : ℝ) tEnd.val,
          G t - G s = ∫ x in s..t,
            ((show Lp (SpatialH10Dual n Ω) 2
              (volume.restrict (Ioo 0 tEnd.val)) from du) x) := by
  constructor
  · exact heatWeakTimeVDualFTCInternal n Ω tEnd u du
  · exact heatWeakTimeFTCReverseInternal n Ω tEnd u du

end SpaceTimeOptimality.Optimality
