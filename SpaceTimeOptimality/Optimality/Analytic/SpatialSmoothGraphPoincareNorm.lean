module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothAmbientPoincare
public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestPairingIntegral

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- A spatial test value square has zero ambient contribution outside its domain. -/
theorem spatialTestFunction_integral_sq_eq_restrict
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (φ : TestFunction Ω ℝ ⊤) :
    (∫ x : EuclideanSpace ℝ (Fin n.val), (φ x) ^ 2 ∂volume) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))), (φ x) ^ 2 ∂volume := by
  apply (setIntegral_eq_integral_of_forall_compl_eq_zero (s :=
    (Ω : Set (EuclideanSpace ℝ (Fin n.val)))) (fun x hx => ?_)).symm
  have hzero : φ x = 0 := by simpa using φ.zero_on_compl hx
  simp [hzero]

/-- A spatial test gradient square has zero ambient contribution outside its domain. -/
theorem spatialTestFunction_gradient_integral_sq_eq_restrict
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (φ : TestFunction Ω ℝ ⊤) :
    (∫ x : EuclideanSpace ℝ (Fin n.val),
      ‖gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x‖ ^ 2 ∂volume) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
        ‖gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x‖ ^ 2 ∂volume := by
  apply (setIntegral_eq_integral_of_forall_compl_eq_zero (s :=
    (Ω : Set (EuclideanSpace ℝ (Fin n.val)))) (fun x hx => ?_)).symm
  have hnot : x ∉ tsupport (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n.val) → ℝ)) := by
    intro h
    exact hx (φ.tsupport_subset (tsupport_fderiv_subset ℝ h))
  have hzero : fderiv ℝ (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x = 0 :=
    image_eq_zero_of_notMem_tsupport hnot
  simp [gradient, hzero]

/-- Smooth graph values satisfy the exact radius-based Poincaré norm bound
in the actual restricted-volume `L²` components. -/
theorem spatialSmoothGraph_value_norm_le_two_mul_radius_mul_gradient_norm
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    {R : ℝ} (hR : 0 < R)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n.val))) ⊆ Metric.ball 0 R)
    (φ : TestFunction Ω ℝ ⊤) :
    ‖(spatialSmoothGraph n Ω φ).1‖ ≤
      (2 * R) * ‖(spatialSmoothGraph n Ω φ).2‖ := by
  have hvalue : ‖(spatialSmoothGraph n Ω φ).1‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin n.val), (φ x) ^ 2 ∂volume := by
    calc
      ‖(spatialSmoothGraph n Ω φ).1‖ ^ 2 =
          inner ℝ (spatialSmoothGraph n Ω φ).1
            (spatialSmoothGraph n Ω φ).1 :=
        (real_inner_self_eq_norm_sq _).symm
      _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
            inner ℝ (φ x) (φ x) ∂volume :=
        spatialSmoothGraph_value_inner_eq_integral n Ω φ φ
      _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
            (φ x) ^ 2 ∂volume := by
        simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      _ = ∫ x : EuclideanSpace ℝ (Fin n.val), (φ x) ^ 2 ∂volume :=
        (spatialTestFunction_integral_sq_eq_restrict n Ω φ).symm
  have hgradient : ‖(spatialSmoothGraph n Ω φ).2‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin n.val),
        ‖gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x‖ ^ 2 ∂volume := by
    calc
      ‖(spatialSmoothGraph n Ω φ).2‖ ^ 2 =
          inner ℝ (spatialSmoothGraph n Ω φ).2
            (spatialSmoothGraph n Ω φ).2 :=
        (real_inner_self_eq_norm_sq _).symm
      _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
            inner ℝ
              (gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x)
              (gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x) ∂volume :=
        spatialSmoothGraph_gradient_inner_eq_integral n Ω φ φ
      _ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
            ‖gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x‖ ^ 2 ∂volume := by
        simp only [real_inner_self_eq_norm_sq]
      _ = ∫ x : EuclideanSpace ℝ (Fin n.val),
            ‖gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x‖ ^ 2 ∂volume :=
        (spatialTestFunction_gradient_integral_sq_eq_restrict n Ω φ).symm
  have hsq : ‖(spatialSmoothGraph n Ω φ).1‖ ^ 2 ≤
      (2 * R) ^ 2 * ‖(spatialSmoothGraph n Ω φ).2‖ ^ 2 := by
    rw [hvalue, hgradient]
    exact spatialTestFunction_ambient_integral_sq_le_gradient_sq_posDim n Ω hR hΩ φ
  have hsq' : ‖(spatialSmoothGraph n Ω φ).1‖ ^ 2 ≤
      ((2 * R) * ‖(spatialSmoothGraph n Ω φ).2‖) ^ 2 := by
    calc
      _ ≤ (2 * R) ^ 2 * ‖(spatialSmoothGraph n Ω φ).2‖ ^ 2 := hsq
      _ = _ := by ring
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (by positivity) (norm_nonneg _))).mp hsq'

end SpaceTimeOptimality.Optimality
