module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Value and time-derivative energy of a real vector polynomial. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The oriented interval integral of value energy and derivative energy
after a continuous linear map. On a positive physical slab and its Gelfand
pivot, this is the squared local V/V* graph norm. -/
noncomputable def oneDimDirichletPolynomialEnergyInternal
    {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a b : ℝ) (J : V →L[ℝ] Y) (P : PolynomialModule ℝ V) : ℝ :=
  (∫ t in a..b,‖PolynomialModule.eval t P‖^2)+
    (∫ t in a..b,‖J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P))‖^2)

end SpaceTimeOptimality.Optimality
