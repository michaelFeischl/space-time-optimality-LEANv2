module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialScaledTestVectorL2

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- The graph gradient paired with `ψ • v` is the second restricted integral of
spatial integration by parts. -/
theorem spatialSmoothGraph_gradient_scaled_inner_eq_integral
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {φ ψ : TestFunction Ω ℝ ⊤}
    {v : EuclideanSpace ℝ (Fin n.val)} :
    inner ℝ (spatialSmoothGraph n Ω φ).2 (spatialScaledTestVectorL2 n Ω ψ v) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
        fderiv ℝ φ x v * ψ x ∂volume := by
  let μ : Measure (EuclideanSpace ℝ (Fin n.val)) := volume.restrict Ω
  have hφ_continuous :
      Continuous (fun x => gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n.val))).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  have hφ_compact :
      HasCompactSupport (fun x => gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x) := by
    unfold gradient
    exact (φ.hasCompactSupport.fderiv ℝ).comp_left (by simp)
  have hφ : MemLp (fun x => gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x) 2 μ :=
    hφ_continuous.memLp_of_hasCompactSupport hφ_compact
  have hψ_continuous : Continuous (fun x => ψ x • v) :=
    ψ.continuous.smul continuous_const
  have hψ_compact : HasCompactSupport (fun x => ψ x • v) :=
    ψ.hasCompactSupport.smul_right
  have hψ : MemLp (fun x => ψ x • v) 2 μ :=
    hψ_continuous.memLp_of_hasCompactSupport hψ_compact
  have hgraph : (spatialSmoothGraph n Ω φ).2 = hφ.toLp _ := by
    unfold spatialSmoothGraph
    rfl
  have htest : spatialScaledTestVectorL2 n Ω ψ v = hψ.toLp _ := by
    unfold spatialScaledTestVectorL2
    rfl
  rw [hgraph, htest]
  change (∫ x, inner ℝ ((hφ.toLp _) x) ((hψ.toLp _) x) ∂μ) = _
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x hx hy
  simp only [hx, hy, inner_smul_right, inner_gradient_left]
  ring

end SpaceTimeOptimality.Optimality.Provider
