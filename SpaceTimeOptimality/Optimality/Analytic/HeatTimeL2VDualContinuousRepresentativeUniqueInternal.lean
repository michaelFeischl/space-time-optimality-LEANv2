module
public import SpaceTimeOptimality.Optimality.Analytic.HeatBochnerH1VDualFTCPairs
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotInternal
public import Mathlib.MeasureTheory.Measure.OpenPos
@[expose] public section
open TopologicalSpace MeasureTheory Set
namespace SpaceTimeOptimality.Optimality

theorem heatTimeL2VDual_continuousRepresentative_unique
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (v : HeatTimeL2VDual n Ω tEnd)
    (G H : ℝ → SpatialH10Dual n Ω)
    (hGc : ContinuousOn G (Icc (0 : ℝ) tEnd.val))
    (hHc : ContinuousOn H (Icc (0 : ℝ) tEnd.val))
    (hGae : G =ᵐ[volume.restrict (Ioo 0 tEnd.val)]
      (show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from v))
    (hHae : H =ᵐ[volume.restrict (Ioo 0 tEnd.val)]
      (show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from v)) :
    EqOn G H (Icc (0 : ℝ) tEnd.val) := by
  have hGH : G =ᵐ[volume.restrict (Ioo 0 tEnd.val)] H :=
    hGae.trans hHae.symm
  have hGHcc : G =ᵐ[volume.restrict (Icc 0 tEnd.val)] H := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hGH
  exact Measure.eqOn_Icc_of_ae_eq (μ := volume) tEnd.property.ne hGHcc hGc hHc

end SpaceTimeOptimality.Optimality
