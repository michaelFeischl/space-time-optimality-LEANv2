module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimCellTestPullbackInternal

/-! Local integration by parts for the classical derivative of a scalar
polynomial on one actual Euclidean spatial cell. -/

public section

open TopologicalSpace Set MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

private theorem oneDimCellCoordinateIntegral_open_eq_Ioo
    (T : SpatialInterval) (f : ℝ → ℝ) :
    (∫ x in {x : EuclideanSpace ℝ (Fin 1) |
        T.left < x 0 ∧ x 0 < T.right}, f (x 0) ∂volume) =
      ∫ t in Ioo T.left T.right, f t ∂volume := by
  rw [T.integral_coordinate_openCell_eq_interval,
    intervalIntegral.integral_of_le T.left_lt_right.le,
    integral_Ioc_eq_integral_Ioo]

/-- The polynomial derivative is the distributional derivative on the
physical cell interior, for every compact smooth spatial test supported
there. -/
theorem oneDimCellPolynomial_local_test_ibp_internal
    (T : SpatialInterval) (q : Polynomial ℝ)
    (g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hgdiff : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hgcomp : HasCompactSupport g)
    (hgsupp : tsupport g ⊆
      {x : EuclideanSpace ℝ (Fin 1) | T.left < x 0 ∧ x 0 < T.right}) :
    (∫ x in {x : EuclideanSpace ℝ (Fin 1) |
        T.left < x 0 ∧ x 0 < T.right},
      q.eval (x 0) * fderiv ℝ g x (EuclideanSpace.single 0 1) ∂volume) =
      -(∫ x in {x : EuclideanSpace ℝ (Fin 1) |
        T.left < x 0 ∧ x 0 < T.right},
      q.derivative.eval (x 0) * g x ∂volume) := by
  let φ := oneDimCellTestPullbackInternal T g hgdiff hgcomp hgsupp
  have hU : IsOpen {x : EuclideanSpace ℝ (Fin 1) |
      T.left < x 0 ∧ x 0 < T.right} := by
    rw [oneDimFE_openCell_eq_interior]
    exact isOpen_interior
  have hleft :
      (∫ x in {x : EuclideanSpace ℝ (Fin 1) |
          T.left < x 0 ∧ x 0 < T.right},
        q.eval (x 0) * fderiv ℝ g x (EuclideanSpace.single 0 1) ∂volume) =
        ∫ t in Ioo T.left T.right, q.eval t * deriv (φ : ℝ → ℝ) t ∂volume := by
    calc
      _ = ∫ x in {x : EuclideanSpace ℝ (Fin 1) |
          T.left < x 0 ∧ x 0 < T.right},
          q.eval (x 0) * deriv (φ : ℝ → ℝ) (x 0) ∂volume := by
        apply setIntegral_congr_fun hU.measurableSet
        intro x _
        have hx : EuclideanSpace.single 0 (x 0) = x := by
          ext i
          fin_cases i
          simp [EuclideanSpace.single]
        have hder := oneDimCellTestPullbackInternal_deriv T g hgdiff hgcomp hgsupp (x 0)
        rw [hx] at hder
        simpa only [φ] using
          congrArg (fun z : ℝ => q.eval (x 0) * z) hder.symm
      _ = _ := by
        simpa only using oneDimCellCoordinateIntegral_open_eq_Ioo T
          (fun t => q.eval t * deriv (φ : ℝ → ℝ) t)
  have hright :
      (∫ x in {x : EuclideanSpace ℝ (Fin 1) |
          T.left < x 0 ∧ x 0 < T.right},
        q.derivative.eval (x 0) * g x ∂volume) =
        ∫ t in Ioo T.left T.right, q.derivative.eval t * φ t ∂volume := by
    calc
      _ = ∫ x in {x : EuclideanSpace ℝ (Fin 1) |
          T.left < x 0 ∧ x 0 < T.right},
          q.derivative.eval (x 0) * φ (x 0) ∂volume := by
        apply setIntegral_congr_fun hU.measurableSet
        intro x _
        have hx : EuclideanSpace.single 0 (x 0) = x := by
          ext i
          fin_cases i
          simp [EuclideanSpace.single]
        have hφ := oneDimCellTestPullbackInternal_apply T g hgdiff hgcomp hgsupp (x 0)
        rw [hx] at hφ
        simpa only [φ] using
          congrArg (fun z : ℝ => q.derivative.eval (x 0) * z) hφ.symm
      _ = _ := by
        simpa only using oneDimCellCoordinateIntegral_open_eq_Ioo T
          (fun t => q.derivative.eval t * φ t)
  rw [hleft, hright]
  exact oneDimPolynomial_localTest_integral_mul_deriv T q φ

end SpaceTimeOptimality.Optimality
