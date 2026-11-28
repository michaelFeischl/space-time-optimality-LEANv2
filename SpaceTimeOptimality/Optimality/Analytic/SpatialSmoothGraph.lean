module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialVectorL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The value and classical gradient of a smooth compactly supported function,
as almost-everywhere classes on the spatial domain. -/
@[expose] noncomputable def spatialSmoothGraph (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (φ : SpatialTestFunction n Ω) : SpatialL2 n Ω × SpatialVectorL2 n Ω := by
  let ψ : TestFunction Ω ℝ ⊤ := φ
  let μ : Measure (EuclideanSpace ℝ (Fin n.val)) := volume.restrict Ω
  have hvalue : MemLp (ψ : EuclideanSpace ℝ (Fin n.val) → ℝ) 2 μ :=
    ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
  have hgradient_continuous :
      Continuous (fun x => gradient (ψ : EuclideanSpace ℝ (Fin n.val) → ℝ) x) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n.val))).symm.continuous.comp
      (ψ.contDiff.continuous_fderiv (by simp))
  have hgradient_compact :
      HasCompactSupport (fun x => gradient (ψ : EuclideanSpace ℝ (Fin n.val) → ℝ) x) := by
    unfold gradient
    exact (ψ.hasCompactSupport.fderiv ℝ).comp_left (by simp)
  have hgradient :
      MemLp (fun x => gradient (ψ : EuclideanSpace ℝ (Fin n.val) → ℝ) x) 2 μ :=
    hgradient_continuous.memLp_of_hasCompactSupport hgradient_compact
  exact (hvalue.toLp _, hgradient.toLp _)

end SpaceTimeOptimality.Optimality
