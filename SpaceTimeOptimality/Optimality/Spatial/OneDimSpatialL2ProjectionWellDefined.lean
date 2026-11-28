module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFEProjectorExistence
import SpaceTimeOptimality.Optimality.Spatial.Providers.OneDimSpatialL2ProjectionWellDefined

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The unique spatial L² orthogonal projection onto the conforming
degree-p FE space of an actual one-dimensional forest mesh. -/
theorem oneDimSpatialL2Projection_existsUnique
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q})
    (M : OneDimForestMesh domain rootCount)
    (f : SpatialL2 ⟨1, by decide⟩ domain.openDomain) :
    ∃! w : SpatialL2 ⟨1, by decide⟩ domain.openDomain,
      w ∈ oneDimConformingFESpaceL2 domain rootCount p M ∧
      ∀ z : SpatialL2 ⟨1, by decide⟩ domain.openDomain,
        z ∈ oneDimConformingFESpaceL2 domain rootCount p M →
          inner ℝ w z = inner ℝ f z :=

by exact SpaceTimeOptimality.Optimality.Provider.oneDimSpatialL2Projection_existsUnique

end SpaceTimeOptimality.Optimality

