module

public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBTriangleCarrier
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellGradientValue
public import SpaceTimeOptimality.Optimality.Analytic.HeatSimplexPolynomialMemLpInternal

public section

open MeasureTheory MvPolynomial

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

theorem searchCellGradientValue_memLp_internal (B : TwoDimNVBTriangle) (q : MvPolynomial (Fin 2) ℝ) :
    MemLp (searchCellGradientValueInternal q) 2 (volume.restrict B.triangle.closedInterior) := by
  have hc : Continuous (searchCellGradientValueInternal q) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i =>
      (pderiv i q).continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)))
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    ((hc.norm.pow 2).continuousOn.integrableOn_compact B.triangle.isCompact_closedInterior)

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
