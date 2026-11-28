module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- Split ambient Euclidean volume into the first coordinate and its transverse
coordinates for the square of an actual compactly supported smooth test. -/
theorem spatialTestFunctionIntegralSqFiber
    (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))))
    (φ : TestFunction Ω ℝ ⊤) :
    (∫ x : EuclideanSpace ℝ (Fin (m + 1)), (φ x) ^ 2 ∂volume) =
      ∫ y : Fin m → ℝ, ∫ t : ℝ,
        (φ (WithLp.toLp 2 (Fin.cons t y))) ^ 2 ∂volume ∂volume := by
  let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  have hφ : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) => (φ x) ^ 2) := by
    apply (φ.continuous.pow 2).integrable_of_hasCompactSupport
    simpa only [pow_two] using (φ.hasCompactSupport.mul_right (f' :=
      (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)))
  have hto : MeasurePreserving
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm _
  have hsplit : MeasurePreserving e :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hprod : Integrable (fun z : ℝ × (Fin m → ℝ) =>
      (φ (WithLp.toLp 2 (e.symm z))) ^ 2) := by
    exact hsplit.symm.integrable_comp_of_integrable
      (hto.integrable_comp_of_integrable hφ)
  calc
    (∫ x : EuclideanSpace ℝ (Fin (m + 1)), (φ x) ^ 2 ∂volume) =
        ∫ f : Fin (m + 1) → ℝ, (φ (WithLp.toLp 2 f)) ^ 2 ∂volume := by
          exact (hto.integral_comp' _).symm
    _ = ∫ z : ℝ × (Fin m → ℝ),
          (φ (WithLp.toLp 2 (e.symm z))) ^ 2 ∂volume := by
          exact (hsplit.symm.integral_comp' _).symm
    _ = ∫ y : Fin m → ℝ, ∫ t : ℝ,
          (φ (WithLp.toLp 2 (Fin.cons t y))) ^ 2 ∂volume ∂volume := by
          rw [Measure.volume_eq_prod, integral_prod_symm _ hprod]
          simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv_apply, Fin.insertNth_zero']

end SpaceTimeOptimality.Optimality.Provider
