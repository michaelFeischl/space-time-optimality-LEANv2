module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementProjection
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointZeroTemporalPolynomialOrthogonalIff
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality.Provider

/-- Full generator-and-residual characterization of the exact complement projector. -/
theorem heatEndpointComplementProjectionEqIff
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {a b : ℝ} {hab : a < b} {k : ℕ}
    {g e : Lp Z 2 (volume.restrict (Ioc a b))} :
    e = heatEndpointComplementProjection Z a b hab k g ↔
      (∀ P : PolynomialModule ℝ Z,
        (∀ m : ℕ, k < m → P.coeff m = 0) →
        PolynomialModule.eval b P = 0 →
        ⟪e, heatPolynomialModule_evalLp_Ioc_internal a b hab P⟫_ℝ = 0) ∧
      g - e ∈ ((heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k)ᗮ)ᗮ := by
  let K := (heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k)ᗮ
  constructor
  · intro he
    subst e
    exact ⟨(heatEndpointZeroTemporalPolynomialSubmodule_mem_orthogonal_iff
      Z a b hab k _).mp (K.starProjection_apply_mem g),
      K.sub_starProjection_mem_orthogonal g⟩
  · rintro ⟨he, hres⟩
    exact (K.eq_starProjection_of_mem_orthogonal
      ((heatEndpointZeroTemporalPolynomialSubmodule_mem_orthogonal_iff
        Z a b hab k e).mpr he) hres).symm

end SpaceTimeOptimality.Optimality.Provider
