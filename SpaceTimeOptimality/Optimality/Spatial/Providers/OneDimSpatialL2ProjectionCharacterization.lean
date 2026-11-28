module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialL2Projection

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- Complete membership and pairing characterization of the chosen
one-dimensional conforming FE L² projection. -/
theorem oneDimSpatialL2Projection_iff
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {p : {q : ℕ // 1 ≤ q}}
    {M : OneDimForestMesh domain rootCount}
    {f w : SpatialL2 ⟨1, by decide⟩ domain.openDomain} :
    (w ∈ oneDimConformingFESpaceL2 domain rootCount p M ∧
      ∀ z : SpatialL2 ⟨1, by decide⟩ domain.openDomain,
        z ∈ oneDimConformingFESpaceL2 domain rootCount p M →
          inner ℝ w z = inner ℝ f z) ↔
      w = oneDimSpatialL2Projection domain rootCount p M f := by
  let h := oneDimSpatialL2Projection_existsUnique domain rootCount p M f
  have hc := Classical.choose_spec h
  constructor
  · intro hw
    exact hc.2 w hw
  · intro hw
    subst w
    exact hc.1

end SpaceTimeOptimality.Optimality.Provider
