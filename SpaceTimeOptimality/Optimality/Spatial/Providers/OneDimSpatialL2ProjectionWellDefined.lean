module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFEProjectorExistence

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

theorem oneDimSpatialL2Projection_existsUnique
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {p : {q : ℕ // 1 ≤ q}}
    {M : OneDimForestMesh domain rootCount}
    {f : SpatialL2 ⟨1, by decide⟩ domain.openDomain} :
    ∃! w : SpatialL2 ⟨1, by decide⟩ domain.openDomain,
      w ∈ oneDimConformingFESpaceL2 domain rootCount p M ∧
      ∀ z : SpatialL2 ⟨1, by decide⟩ domain.openDomain,
        z ∈ oneDimConformingFESpaceL2 domain rootCount p M →
          inner ℝ w z = inner ℝ f z := by
  exact oneDimFEProjector_existsUnique_internal domain rootCount p M f

end SpaceTimeOptimality.Optimality.Provider
