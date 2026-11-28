module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointZeroTemporalPolynomialOrthogonalIff
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality.Provider

/-- Provider for the unique actual-slab projection onto the complement of
right-endpoint-zero degree-at-most-`k` temporal polynomials. -/
theorem heatEndpointComplementExistsUnique
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {a b : ℝ} {hab : a < b} {k : ℕ}
    {g : Lp Z 2 (volume.restrict (Ioc a b))} :
    ∃! e : Lp Z 2 (volume.restrict (Ioc a b)),
      (∀ P : PolynomialModule ℝ Z,
        (∀ m : ℕ, k < m → P.coeff m = 0) →
        PolynomialModule.eval b P = 0 →
        ⟪e, heatPolynomialModule_evalLp_Ioc_internal a b hab P⟫_ℝ = 0) ∧
      g - e ∈ ((heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k)ᗮ)ᗮ := by
  let K := (heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k)ᗮ
  refine ⟨K.starProjection g, ?_, ?_⟩
  · exact ⟨(heatEndpointZeroTemporalPolynomialSubmodule_mem_orthogonal_iff
      Z a b hab k _).mp (K.starProjection_apply_mem g),
      K.sub_starProjection_mem_orthogonal g⟩
  · intro e he
    exact (K.eq_starProjection_of_mem_orthogonal
      ((heatEndpointZeroTemporalPolynomialSubmodule_mem_orthogonal_iff
        Z a b hab k e).mpr he.1) he.2).symm

end SpaceTimeOptimality.Optimality.Provider
