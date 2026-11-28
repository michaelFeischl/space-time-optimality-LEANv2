module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialDirectionalTestPairing
public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphClosure

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- The spatial integration-by-parts identity persists at every point of the actual
`L² × L²` closure of the smooth value-gradient graph. -/
theorem spatialSmoothGraphClosureDirectionalInnerIBP
    {n : {d : ℕ // 0 < d}}
    {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    {u : SpatialL2 n Ω} {g : SpatialVectorL2 n Ω}
    (hug : (u, g) ∈ spatialSmoothGraphClosure n Ω := by assumption)
    {ψ : TestFunction Ω ℝ ⊤}
    {v : EuclideanSpace ℝ (Fin n.val)} :
    inner ℝ u (spatialDirectionalTestL2 n Ω ψ v) =
      -inner ℝ g (spatialScaledTestVectorL2 n Ω ψ v) := by
  let s : Set (SpatialL2 n Ω × SpatialVectorL2 n Ω) :=
    {p | inner ℝ p.1 (spatialDirectionalTestL2 n Ω ψ v) =
      -inner ℝ p.2 (spatialScaledTestVectorL2 n Ω ψ v)}
  have hs : IsClosed s := by
    exact isClosed_eq (continuous_fst.inner continuous_const)
      ((continuous_snd.inner continuous_const).neg)
  have hrange : Set.range (spatialSmoothGraph n Ω) ⊆ s := by
    rintro p ⟨φ, rfl⟩
    exact spatialSmoothGraph_directional_inner_ibp n Ω φ ψ v
  have hclosure : closure (Set.range (spatialSmoothGraph n Ω)) ⊆ s :=
    closure_minimal hrange hs
  change (u, g) ∈ closure (Set.range (spatialSmoothGraph n Ω)) at hug
  exact hclosure hug

end SpaceTimeOptimality.Optimality.Provider
