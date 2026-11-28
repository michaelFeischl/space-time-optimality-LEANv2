module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointZeroTemporalPolynomialSubmodule
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality.Provider

/-- Orthogonality to every endpoint-zero polynomial generator characterizes
membership in the orthogonal complement of their actual-slab span. -/
theorem heatEndpointZeroTemporalPolynomialSubmoduleMemOrthogonalIff
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {a b : ℝ} {hab : a < b} {k : ℕ}
    {e : Lp Z 2 (volume.restrict (Ioc a b))} :
    e ∈ (heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k)ᗮ ↔
      ∀ P : PolynomialModule ℝ Z,
        (∀ m : ℕ, k < m → P.coeff m = 0) →
        PolynomialModule.eval b P = 0 →
        ⟪e, heatPolynomialModule_evalLp_Ioc_internal a b hab P⟫_ℝ = 0 := by
  let S : Set (Lp Z 2 (volume.restrict (Ioc a b))) :=
    {w | ∃ P : PolynomialModule ℝ Z,
      (∀ m : ℕ, k < m → P.coeff m = 0) ∧
      PolynomialModule.eval b P = 0 ∧
      w = heatPolynomialModule_evalLp_Ioc_internal a b hab P}
  change e ∈ (Submodule.span ℝ S)ᗮ ↔ _
  rw [Submodule.mem_orthogonal']
  constructor
  · intro he P hdeg hend
    exact he _ (Submodule.subset_span ⟨P, hdeg, hend, rfl⟩)
  · intro h u hu
    induction hu using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨P, hdeg, hend, rfl⟩ := hw
      exact h P hdeg hend
    | zero => simp
    | add x y hx hy ihx ihy =>
      rw [inner_add_right, ihx, ihy, add_zero]
    | smul c x hx ihx =>
      rw [inner_smul_right, ihx, mul_zero]

end SpaceTimeOptimality.Optimality.Provider
