module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialH10ProjectionLiftExistsUnique
import SpaceTimeOptimality.Optimality.Spatial.Providers.OneDimSpatialH10ProjectionWellDefined

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The actual conforming H₀¹ space contains a unique lift of the exact
spatial L² projection of every H₀¹ input. -/
theorem oneDimSpatialH10Projection_wellDefined
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q})
    (M : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, by decide⟩ domain.openDomain) :
    ∃! w : SpatialH10 ⟨1, by decide⟩ domain.openDomain,
      w ∈ oneDimConformingFESpace domain rootCount p M ∧
        w.value.val =
          oneDimSpatialL2Projection domain rootCount p M u.value.val :=

by exact SpaceTimeOptimality.Optimality.Provider.oneDimSpatialH10Projection_wellDefined

end SpaceTimeOptimality.Optimality

