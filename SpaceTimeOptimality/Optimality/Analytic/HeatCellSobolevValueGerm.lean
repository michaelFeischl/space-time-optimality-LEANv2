module

public import SpaceTimeOptimality.Optimality.Analytic.HeatCellwiseDegreeLE
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Algebra
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Physical cell values modulo almost-everywhere equality for restricted volume. -/

@[expose] public section

open Set MeasureTheory Filter TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (p : {q : ℕ // 1 ≤ q})

local notation "X" => EuclideanSpace ℝ (Fin n.val)
local notation "μ" => volume.restrict (Ω : Set X)

/-- The restriction of the stored Sobolev value to the same cell measure. -/
noncomputable def heatCellSobolevValueGermInternal (T : Set X) :
    SpatialH10 n Ω →ₗ[ℝ] Germ (ae ((μ).restrict T)) ℝ where
  toFun u := Germ.ofFun (let f : Lp ℝ 2 μ := u.value.val; fun x => f x)
  map_add' u v := by
    apply Germ.coe_eq.mpr
    rw [spatialH10_value_add]
    exact ae_mono Measure.restrict_le_self (Lp.coeFn_add u.value.val v.value.val)
  map_smul' c u := by
    apply Germ.coe_eq.mpr
    rw [spatialH10_value_smul]
    exact ae_mono Measure.restrict_le_self (Lp.coeFn_smul c u.value.val)

end SpaceTimeOptimality.Optimality
