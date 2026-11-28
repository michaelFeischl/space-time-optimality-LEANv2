module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraph
public import SpaceTimeOptimality.Optimality.Analytic.SpatialLpInstances
public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestFunctionAddCommGroupInstance

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- The smooth value-gradient graph preserves addition. -/
theorem spatialSmoothGraphAdd {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {φ ψ : SpatialTestFunction n Ω} :
    spatialSmoothGraph n Ω (φ + ψ) =
      spatialSmoothGraph n Ω φ + spatialSmoothGraph n Ω ψ := by
  let μ : Measure (EuclideanSpace ℝ (Fin n.val)) := volume.restrict Ω
  let φ' : TestFunction Ω ℝ ⊤ := φ
  let ψ' : TestFunction Ω ℝ ⊤ := ψ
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
      ((φ' + ψ' : TestFunction Ω ℝ ⊤) : EuclideanSpace ℝ (Fin n.val) → ℝ) =
        (φ' : EuclideanSpace ℝ (Fin n.val) → ℝ) + ψ' := rfl
  have hgradient_eq :
      (fun x => gradient ((φ' + ψ' : TestFunction Ω ℝ ⊤) :
        EuclideanSpace ℝ (Fin n.val) → ℝ) x) =
        (fun x => gradient (φ' : EuclideanSpace ℝ (Fin n.val) → ℝ) x) +
          (fun x => gradient (ψ' : EuclideanSpace ℝ (Fin n.val) → ℝ) x) := by
    funext x
    unfold gradient
    rw [hvalue_eq, fderiv_add (φ'.contDiff.differentiable (by simp) x)
      (ψ'.contDiff.differentiable (by simp) x)]
    simp only [map_add, Pi.add_apply]
  unfold spatialSmoothGraph
  change
    ((hvalue_memLp (φ' + ψ')).toLp _, (hgradient_memLp (φ' + ψ')).toLp _) =
      ((hvalue_memLp φ').toLp _, (hgradient_memLp φ').toLp _) +
      ((hvalue_memLp ψ').toLp _, (hgradient_memLp ψ').toLp _)
  simp only [Prod.add_def, Prod.mk.injEq]
  constructor
  · exact (MemLp.toLp_congr (hvalue_memLp (φ' + ψ'))
        ((hvalue_memLp φ').add (hvalue_memLp ψ')) hvalue_eq.eventuallyEq).trans
      (MemLp.toLp_add (hvalue_memLp φ') (hvalue_memLp ψ'))
  · exact (MemLp.toLp_congr (hgradient_memLp (φ' + ψ'))
        ((hgradient_memLp φ').add (hgradient_memLp ψ')) hgradient_eq.eventuallyEq).trans
      (MemLp.toLp_add (hgradient_memLp φ') (hgradient_memLp ψ'))

end SpaceTimeOptimality.Optimality.Provider
