module

public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialEvalLp
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialEvalLawsInternal

/-! Real-linear evaluation of finite coefficients in the physical slab Bochner space. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Real-linear coefficient evaluation into the actual Bochner slab class. -/
noncomputable def heatHilbertSlabPolynomialCoeffEvalLinear_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (j : ℕ) (a b : ℝ) :
    (Fin (j + 1) → E) →ₗ[ℝ] Lp E 2 (volume.restrict (Ioo a b)) where
  toFun := heatHilbertSlabPolynomialEvalLp_internal j a b
  map_add' := heatHilbertSlabPolynomial_evalLp_add_internal j a b
  map_smul' := heatHilbertSlabPolynomial_evalLp_smul_internal j a b

end SpaceTimeOptimality.Optimality
