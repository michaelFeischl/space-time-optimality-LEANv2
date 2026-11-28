module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunction
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Gradient.Basic

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality.Provider

/-- The first-coordinate derivative of a smooth spatial test function is bounded
pointwise by the norm of its full Euclidean gradient. -/
theorem spatialTestFunctionFiberDerivNormLeGradient
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {φ : TestFunction Ω ℝ ⊤}
    {y : Fin n.val → ℝ} {t : ℝ} :
    ‖deriv (fun s : ℝ =>
      φ (WithLp.toLp 2 (Function.update y ⟨0, n.property⟩ s))) t‖ ≤
      ‖gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ)
        (WithLp.toLp 2 (Function.update y ⟨0, n.property⟩ t))‖ := by
  let i : Fin n.val := ⟨0, n.property⟩
  let e : (Fin n.val → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n.val) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n.val => ℝ)).symm
  let x : EuclideanSpace ℝ (Fin n.val) := e (Function.update y i t)
  let w : EuclideanSpace ℝ (Fin n.val) := e (Pi.single i 1)
  have hcurve : HasDerivAt (fun s : ℝ => e (Function.update y i s)) w t := by
    exact e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update y i t)
  have hφ : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  have hderiv : deriv (fun s : ℝ => φ (e (Function.update y i s))) t =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x w := by
    exact (hφ.hasFDerivAt.comp_hasDerivAt t hcurve).deriv
  have hw : ‖w‖ = 1 := by
    change ‖(PiLp.single 2 (β := fun _ : Fin n.val => ℝ) i (1 : ℝ))‖ = 1
    simp [PiLp.norm_single]
  change ‖deriv (fun s : ℝ => φ (e (Function.update y i s))) t‖ ≤
      ‖gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x‖
  rw [hderiv, ← inner_gradient_left]
  exact (norm_inner_le_norm _ _).trans (by simp [hw])

end SpaceTimeOptimality.Optimality.Provider
