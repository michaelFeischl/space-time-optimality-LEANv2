module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimFTCIntegralBound
public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestPairingIntegral
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pi

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The exact interval `L²` bound on each first-coordinate fiber of a smooth
test supported in a spatial domain inside a ball. -/
theorem spatialTestFunction_fiber_integral_sq_le
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    {R : ℝ} (hR : 0 < R)
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n.val))) ⊆ Metric.ball 0 R)
    (φ : TestFunction Ω ℝ ⊤)
    (y : Fin n.val → ℝ) :
    (∫ t in Set.Icc (-R) R,
      (φ (WithLp.toLp 2 (Function.update y ⟨0, n.property⟩ t))) ^ 2 ∂volume) ≤
      (2 * R) ^ 2 *
        (∫ t in Set.Icc (-R) R,
          (deriv (fun s : ℝ =>
            φ (WithLp.toLp 2 (Function.update y ⟨0, n.property⟩ s))) t) ^ 2 ∂volume) := by
  let i : Fin n.val := ⟨0, n.property⟩
  let e : (Fin n.val → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n.val) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n.val => ℝ)).symm
  let fiber : ℝ → ℝ := fun t => φ (e (Function.update y i t))
  have hfiber : ContDiff ℝ 1 fiber := by
    exact (φ.contDiff.of_le (by simp)).comp
      (e.contDiff.comp (contDiff_update 1 y i))
  have hleft : fiber (-R) = 0 := by
    let x : EuclideanSpace ℝ (Fin n.val) := e (Function.update y i (-R))
    have hxi : x i = -R := by
      change (WithLp.toLp 2 (Function.update y i (-R))) i = -R
      simp
    have hxnot : x ∉ (Ω : Set (EuclideanSpace ℝ (Fin n.val))) := by
      intro hx
      have hball := hΩ hx
      have hnorm : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
      have hball' : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hball
      have hxnorm : ‖x i‖ = R := by simp [hxi, Real.norm_eq_abs, abs_of_pos hR]
      linarith
    exact φ.zero_on_compl hxnot
  have hbound := interval_integral_sq_le_width_sq_integral_deriv_sq
    (a := -R) (b := R) (by linarith : -R < R) fiber hfiber hleft
  have hwidth : R - -R = 2 * R := by ring
  simpa only [fiber, e, PiLp.coe_symm_continuousLinearEquiv, hwidth] using hbound

end SpaceTimeOptimality.Optimality
