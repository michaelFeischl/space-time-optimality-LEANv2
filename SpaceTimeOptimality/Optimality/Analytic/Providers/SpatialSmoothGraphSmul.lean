module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraph
public import SpaceTimeOptimality.Optimality.Analytic.SpatialLpInstances
public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunctionModuleInstance
public import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- The smooth value-gradient graph preserves real scalar multiplication. -/
theorem spatialSmoothGraphSmul {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {c : ℝ} {φ : SpatialTestFunction n Ω} :
    spatialSmoothGraph n Ω (c • φ) = c • spatialSmoothGraph n Ω φ := by
  let μ : Measure (EuclideanSpace ℝ (Fin n.val)) := volume.restrict Ω
  let φ' : TestFunction Ω ℝ ⊤ := φ
  have hvalue_memLp (ξ : TestFunction Ω ℝ ⊤) :
      MemLp (ξ : EuclideanSpace ℝ (Fin n.val) → ℝ) 2 μ :=
    ξ.continuous.memLp_of_hasCompactSupport ξ.hasCompactSupport
  have hgradient_memLp (ξ : TestFunction Ω ℝ ⊤) :
      MemLp (fun x => gradient (ξ : EuclideanSpace ℝ (Fin n.val) → ℝ) x) 2 μ := by
    apply Continuous.memLp_of_hasCompactSupport
    · unfold gradient
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n.val))).symm.continuous.comp
        (ξ.contDiff.continuous_fderiv (by simp))
    · unfold gradient
      exact (ξ.hasCompactSupport.fderiv ℝ).comp_left (by simp)
  have hvalue_eq :
      ((c • φ' : TestFunction Ω ℝ ⊤) : EuclideanSpace ℝ (Fin n.val) → ℝ) =
        c • (φ' : EuclideanSpace ℝ (Fin n.val) → ℝ) := rfl
  have hgradient_eq :
      (fun x => gradient ((c • φ' : TestFunction Ω ℝ ⊤) :
        EuclideanSpace ℝ (Fin n.val) → ℝ) x) =
        c • (fun x => gradient (φ' : EuclideanSpace ℝ (Fin n.val) → ℝ) x) := by
    funext x
    unfold gradient
    rw [hvalue_eq, fderiv_const_smul_field]
    simp
  unfold spatialSmoothGraph
  change
    ((hvalue_memLp (c • φ')).toLp _, (hgradient_memLp (c • φ')).toLp _) =
      c • ((hvalue_memLp φ').toLp _, (hgradient_memLp φ').toLp _)
  simp only [Prod.smul_mk, Prod.mk.injEq]
  constructor
  · exact (MemLp.toLp_congr (hvalue_memLp (c • φ'))
        ((hvalue_memLp φ').const_smul c) hvalue_eq.eventuallyEq).trans
      (MemLp.toLp_const_smul c (hvalue_memLp φ'))
  · exact (MemLp.toLp_congr (hgradient_memLp (c • φ'))
        ((hgradient_memLp φ').const_smul c) hgradient_eq.eventuallyEq).trans
      (MemLp.toLp_const_smul c (hgradient_memLp φ'))

end SpaceTimeOptimality.Optimality.Provider
