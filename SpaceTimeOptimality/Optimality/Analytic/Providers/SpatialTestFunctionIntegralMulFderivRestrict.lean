module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunctionIntegralMulFderiv

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- The same integration-by-parts identity on the restricted spatial domain. -/
theorem spatialTestFunction_integral_mul_fderiv_restrict
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {φ ψ : TestFunction Ω ℝ ⊤}
    {v : EuclideanSpace ℝ (Fin n.val)} :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
      φ x * fderiv ℝ ψ x v ∂volume) =
      -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
        fderiv ℝ φ x v * ψ x ∂volume) := by
  have hleft :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
        φ x * fderiv ℝ ψ x v ∂volume) =
        ∫ x, φ x * fderiv ℝ ψ x v ∂volume := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n.val)))
    · simp [hx]
    · have hφx : φ x = 0 := φ.zero_on_compl hx
      simp [hx, hφx]
  have hright :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
        fderiv ℝ φ x v * ψ x ∂volume) =
        ∫ x, fderiv ℝ φ x v * ψ x ∂volume := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n.val)))
    · simp [hx]
    · have hψx : ψ x = 0 := ψ.zero_on_compl hx
      simp [hx, hψx]
  rw [hleft, hright]
  exact SpaceTimeOptimality.Optimality.spatialTestFunction_integral_mul_fderiv n Ω φ ψ v

end SpaceTimeOptimality.Optimality.Provider
