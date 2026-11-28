module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Dual
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10DualNormedGroupInstance
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10DualNormedSpaceInstance
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotCLM
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueContinuous
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Bilinear

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The value embedding returns the stored scalar `L²` class. -/
theorem spatialH10ValueContinuousInternal_apply
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : SpatialH10 n Ω) :
    spatialH10ValueContinuousInternal n Ω u = u.value.val := by
  change (spatialH10ValueLinear n Ω) u = _
  exact spatialH10ValueLinear_apply n Ω u

/-- Distinct nominal `H₀¹` values have distinct scalar `L²` values. -/
theorem spatialH10ValueContinuousInternal_injective
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    Function.Injective (spatialH10ValueContinuousInternal n Ω) := by
  intro u v huv
  rw [spatialH10ValueContinuousInternal_apply,
    spatialH10ValueContinuousInternal_apply] at huv
  cases u with
  | mk u =>
    cases v with
    | mk v =>
      congr 1
      apply Subtype.ext
      exact huv

/-- The pivot acts by the source `L²(Ω)` inner product on each spatial value. -/
theorem spatialGelfandPivotCLMInternal_apply_apply
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (h : SpatialL2 n Ω) (v : SpatialH10 n Ω) :
    (show SpatialH10 n Ω →L[ℝ] ℝ from spatialGelfandPivotCLMInternal n Ω h) v =
      inner ℝ h v.value.val := by
  change inner ℝ h (spatialH10ValueContinuousInternal n Ω v) = _
  rw [spatialH10ValueContinuousInternal_apply]

end SpaceTimeOptimality.Optimality
