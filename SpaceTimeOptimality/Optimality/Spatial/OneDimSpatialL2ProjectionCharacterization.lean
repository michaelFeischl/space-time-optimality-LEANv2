module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialL2Projection
import SpaceTimeOptimality.Optimality.Spatial.Providers.OneDimSpatialL2ProjectionCharacterization

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The chosen FE projector is exactly the unique FE member whose real L²
pairings agree with the input against every conforming FE test. -/
theorem oneDimSpatialL2Projection_iff
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q})
    (M : OneDimForestMesh domain rootCount)
    (f w : SpatialL2 ⟨1, by decide⟩ domain.openDomain) :
    (w ∈ oneDimConformingFESpaceL2 domain rootCount p M ∧
      ∀ z : SpatialL2 ⟨1, by decide⟩ domain.openDomain,
        z ∈ oneDimConformingFESpaceL2 domain rootCount p M →
          inner ℝ w z = inner ℝ f z) ↔
      w = oneDimSpatialL2Projection domain rootCount p M f :=

by exact SpaceTimeOptimality.Optimality.Provider.oneDimSpatialL2Projection_iff

end SpaceTimeOptimality.Optimality

