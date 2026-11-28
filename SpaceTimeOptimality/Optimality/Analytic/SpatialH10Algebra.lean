module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientLinear
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientLinearMap
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientLinearApply
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueDomainEquivSubmoduleDef
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueEquiv
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10SubmoduleEquiv
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10AddCommGroupInstance
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10SubmoduleAddEquiv
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ModuleInstance
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10SubmoduleLinearEquiv
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueLinear
public import Mathlib.Algebra.Module.TransferInstance

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The linear value map really returns the stored scalar `L²` class. -/
theorem spatialH10ValueLinear_apply
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u : SpatialH10 n Ω) :
    (spatialH10ValueLinear n Ω) u = u.value.val := by
  rfl

/-- The nominal wrapper value respects addition in actual scalar `L²`. -/
theorem spatialH10_value_add
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u v : SpatialH10 n Ω) :
    (u + v).value.val = u.value.val + v.value.val := by
  simpa only [spatialH10ValueLinear_apply] using
    (spatialH10ValueLinear n Ω).map_add u v

/-- The nominal wrapper value respects real scalar multiplication. -/
theorem spatialH10_value_smul
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (c : ℝ) (u : SpatialH10 n Ω) :
    (c • u).value.val = c • u.value.val := by
  simpa only [spatialH10ValueLinear_apply] using
    (spatialH10ValueLinear n Ω).map_smul c u

/-- The selected nominal gradient respects addition. -/
theorem spatialH10_gradient_add
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (u v : SpatialH10 n Ω) :
    (u + v).gradient n Ω = u.gradient n Ω + v.gradient n Ω := by
  simpa only [spatialH10GradientLinear_apply] using
    (spatialH10GradientLinear n Ω).map_add u v

/-- The selected nominal gradient respects real scalar multiplication. -/
theorem spatialH10_gradient_smul
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (c : ℝ) (u : SpatialH10 n Ω) :
    (c • u).gradient n Ω = c • u.gradient n Ω := by
  simpa only [spatialH10GradientLinear_apply] using
    (spatialH10GradientLinear n Ω).map_smul c u

end SpaceTimeOptimality.Optimality
