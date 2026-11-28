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

/-- Polynomial values on a physical cell modulo almost-everywhere equality. -/
noncomputable def heatCellPolynomialValueGermInternal (T : Set X) :
    MvPolynomial.restrictTotalDegree (Fin n.val) ℝ p.val →ₗ[ℝ] Germ (ae ((μ).restrict T)) ℝ where
  toFun q := Germ.ofFun (fun x : X => MvPolynomial.eval (fun i => x i) q.val)
  map_add' q r := Germ.coe_eq.mpr (Eventually.of_forall fun _ => MvPolynomial.eval_add)
  map_smul' c q := Germ.coe_eq.mpr (Eventually.of_forall fun x => MvPolynomial.smul_eval (fun i => x i) q.val c)

end SpaceTimeOptimality.Optimality
