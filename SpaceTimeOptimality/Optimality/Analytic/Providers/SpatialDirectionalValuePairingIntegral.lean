module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialDirectionalTestL2

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- The graph value paired with a test derivative is the first restricted integral of
spatial integration by parts. -/
theorem spatialSmoothGraph_value_directional_inner_eq_integral
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {φ ψ : TestFunction Ω ℝ ⊤}
    {v : EuclideanSpace ℝ (Fin n.val)} :
    inner ℝ (spatialSmoothGraph n Ω φ).1 (spatialDirectionalTestL2 n Ω ψ v) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
        φ x * fderiv ℝ ψ x v ∂volume := by
  let μ : Measure (EuclideanSpace ℝ (Fin n.val)) := volume.restrict Ω
  have hφ : MemLp (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) 2 μ :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hc : Continuous
      (fun x => fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n.val) → ℝ) x v) :=
    (ψ.contDiff.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hs : HasCompactSupport
      (fun x => fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n.val) → ℝ) x v) := by
    exact (ψ.hasCompactSupport.fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin n.val) →L[ℝ] ℝ => L v) (by simp)
  have hψ : MemLp (fun x => fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n.val) → ℝ) x v)
      2 μ := hc.memLp_of_hasCompactSupport hs
  have hgraph : (spatialSmoothGraph n Ω φ).1 = hφ.toLp _ := by
    unfold spatialSmoothGraph
    rfl
  have htest : spatialDirectionalTestL2 n Ω ψ v = hψ.toLp _ := by
    unfold spatialDirectionalTestL2
    rfl
  rw [hgraph, htest]
  change (∫ x, inner ℝ ((hφ.toLp _) x) ((hψ.toLp _) x) ∂μ) = _
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x hx hy
  simp only [hx, hy, Real.inner_apply]

end SpaceTimeOptimality.Optimality.Provider
